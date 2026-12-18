/**
 * The stream of one term (docs/export-format.md §2): pre-order records with
 * back-references, decoded into RAW NODES that keep exactly what the stream
 * says, and encoded again. A raw node met twice is one object, so a decoded
 * tree shares as the stream does.
 *
 * Re-encoding a decoded root gives its bytes back exactly when the stream
 * was canonical (every repeated tree written as a back-reference), so a
 * reader can hold a message's digest to the TREE it decoded.
 */

import type { Level } from "../kernel/level.ts";
import { Cursor, refuse, type Writer } from "./bytes.ts";
import { toHex } from "./sha256.ts";

export const TAG = {
  Back: 0, Var: 1, Def: 2, Let: 3, The: 4, Type: 5, Pi: 6, Lam: 7, App: 8, RecTy: 9, Rec: 10, Proj: 11, Meta: 12,
  DataTy: 13, Elim: 14, Con: 15, RecordTy: 16, PathCon: 17,
  IType: 20, I0: 21, I1: 22, CofType: 23, CofEq: 24, CofAnd: 25, CofOr: 26, CofTop: 27, CofBot: 28, PrfType: 29,
  Prf: 30, Bind: 31, ILam: 32, CLam: 33, LamP: 34, Ext: 35, ExtLam: 36, ExtApp: 37, SubTy: 38, InS: 39, OutS: 40,
  Sys: 41, Coe: 42, HCom: 43, V: 44, VIn: 45, VProj: 46, Box: 47, Cap: 48, FCoe: 49, TCoe: 50, ExtBody: 51,
  Lit: 52, CofSym: 53, Spec: 54,
} as const;

/** The end of a root inside a message. */
export const END = 255;

export interface RawNode {
  readonly tag: number;
  /** Var's index, Meta's number. */
  readonly index: number;
  /** The name a Def, DataTy, Elim, RecordTy or CofSym names; a Con's or PathCon's sort; a Lit's extension. */
  readonly name: string;
  /** A Con's or PathCon's constructor. */
  readonly con: string;
  /** Def, DataTy, Elim, RecordTy, PathCon: the level arguments; Type: its one level. */
  readonly levels: readonly Level[];
  /** RecTy, Rec: the field names; Proj: the one field. */
  readonly fields: readonly string[];
  readonly payload: Uint8Array | null;
  readonly kids: readonly RawNode[];
  /** How many variables must be bound around the node: one more than its largest free index, or 0. */
  readonly needs: number;
}

/** What a reader must know to decode a root: how many levels each named item takes. */
export interface StreamScope {
  /** Level parameters may be below this number. */
  readonly levelParams: number;
  /** The level arity of a definition, a sort's declaration or a record; refuses an unknown name. */
  arity(kind: "def" | "sort" | "record", name: string): number;
}

/** How many more variables a child at `place` stands under than its parent (the "↑" marks). */
export function bound(tag: number, place: number): number {
  switch (tag) {
    case TAG.Let:
      return place === 2 ? 1 : 0;
    case TAG.Pi:
    case TAG.LamP:
      return place === 1 ? 1 : 0;
    case TAG.Lam:
    case TAG.Bind:
    case TAG.ILam:
    case TAG.CLam:
    case TAG.Ext:
    case TAG.ExtLam:
      return place === 0 ? 1 : 0;
    case TAG.RecTy:
      return place;
    default:
      return 0;
  }
}

export interface Own {
  readonly index?: number;
  readonly name?: string;
  readonly con?: string;
  readonly levels?: readonly Level[];
  readonly fields?: readonly string[];
  readonly payload?: Uint8Array | null;
}

export function mk(tag: number, own: Own, kids: readonly RawNode[]): RawNode {
  let needs = tag === TAG.Var ? (own.index ?? 0) + 1 : 0;
  kids.forEach((k, place) => {
    needs = Math.max(needs, k.needs - bound(tag, place));
  });
  return {
    tag,
    index: own.index ?? 0,
    name: own.name ?? "",
    con: own.con ?? "",
    levels: own.levels ?? [],
    fields: own.fields ?? [],
    payload: own.payload ?? null,
    kids,
    needs,
  };
}

/** Fixed child counts of the cubical forms; `null` where the count varies. */
function cubicalCount(tag: number, n: number): string | null {
  const exactly = (k: number): string | null => (n === k ? null : `${k} children`);
  switch (tag) {
    case TAG.IType: case TAG.I0: case TAG.I1: case TAG.CofType: case TAG.CofTop: case TAG.CofBot: case TAG.Prf:
      return exactly(0);
    case TAG.CofEq: case TAG.CofAnd: case TAG.CofOr: case TAG.LamP: case TAG.ExtBody:
      return exactly(2);
    case TAG.PrfType: case TAG.Bind: case TAG.ILam: case TAG.CLam: case TAG.Ext: case TAG.ExtLam: case TAG.InS: case TAG.OutS:
      return exactly(1);
    case TAG.SubTy:
      return exactly(3);
    case TAG.Coe: case TAG.FCoe: case TAG.V:
      return exactly(4);
    case TAG.VIn:
      return exactly(6);
    case TAG.VProj:
      return exactly(5);
    case TAG.ExtApp:
      return n >= 2 ? null : "at least 2 children";
    case TAG.TCoe:
      return n >= 4 ? null : "at least 4 children";
    case TAG.Spec:
      return n >= 1 ? null : "at least 1 child";
    case TAG.Sys:
      return n % 2 === 0 ? null : "an even number of children";
    case TAG.HCom: case TAG.Cap:
      return n >= 4 && n % 2 === 0 ? null : "an even number of children, at least 4";
    case TAG.Box:
      return n >= 4 && (n - 4) % 3 === 0 ? null : "4 + 3k children";
    default:
      return "a known tag";
  }
}

const isCubical = (tag: number): boolean => (tag >= 20 && tag <= 51) || tag === TAG.Spec;

/** Reads one root and its END byte. */
export function readRoot(c: Cursor, scope: StreamScope, what: string): RawNode {
  const seen: (RawNode | null)[] = [];
  /** `levels` of §1: a u32 count, which must be the arity, then the levels. */
  const levels = (n: number, of: string): Level[] => {
    const count = c.u32(`the level count of ${of}`);
    if (count !== n) refuse(`${what}: \`${of}\` is given ${count} levels, not its ${n}`);
    const out: Level[] = [];
    for (let k = 0; k < n; k++) out.push(c.level(scope.levelParams, `a level of ${of}`));
    return out;
  };
  const node = (): RawNode => {
    const at = c.offset;
    const tag = c.u8("a tag");
    if (tag === TAG.Back) {
      const k = c.u32("a back-reference");
      const n = seen[k];
      if (n === undefined) refuse(`${what}: the back-reference at byte ${at} names ordinal ${k}, which is not yet written`);
      if (n === null) refuse(`${what}: the back-reference at byte ${at} names an ancestor`);
      return n;
    }
    const ordinal = seen.length;
    seen.push(null);
    const kids = (n: number): RawNode[] => {
      const out: RawNode[] = [];
      for (let k = 0; k < n; k++) out.push(node());
      return out;
    };
    let n: RawNode;
    switch (tag) {
      case TAG.Var:
        n = mk(tag, { index: c.u32("a variable") }, []);
        break;
      case TAG.Meta:
        n = mk(tag, { index: c.u32("a metavariable") }, []);
        break;
      case TAG.Def: {
        const name = c.str("a definition's name");
        n = mk(tag, { name, levels: levels(scope.arity("def", name), name) }, []);
        break;
      }
      case TAG.DataTy:
      case TAG.Elim: {
        const name = c.str("a sort's name");
        const k = scope.arity("sort", name) + (tag === TAG.Elim ? 1 : 0);
        n = mk(tag, { name, levels: levels(k, name) }, []);
        break;
      }
      case TAG.RecordTy: {
        const name = c.str("a record's name");
        n = mk(tag, { name, levels: levels(scope.arity("record", name), name) }, []);
        break;
      }
      case TAG.Con: {
        const name = c.str("a sort's name");
        const con = c.str("a constructor's name");
        n = mk(tag, { name, con }, kids(c.u32("a constructor's field count")));
        break;
      }
      case TAG.PathCon: {
        const name = c.str("a sort's name");
        const con = c.str("a constructor's name");
        n = mk(tag, { name, con, levels: levels(scope.arity("sort", name), name) }, []);
        break;
      }
      case TAG.Type:
        n = mk(tag, { levels: [c.level(scope.levelParams, "a universe")] }, []);
        break;
      case TAG.Let:
        n = mk(tag, {}, kids(3));
        break;
      case TAG.The:
      case TAG.Pi:
      case TAG.App:
        n = mk(tag, {}, kids(2));
        break;
      case TAG.Lam:
        n = mk(tag, {}, kids(1));
        break;
      case TAG.RecTy:
      case TAG.Rec: {
        const count = c.u32("a field count");
        const fields: string[] = [];
        const ks: RawNode[] = [];
        for (let k = 0; k < count; k++) {
          fields.push(c.str("a field name"));
          ks.push(node());
        }
        n = mk(tag, { fields }, ks);
        break;
      }
      case TAG.Proj: {
        const t = node();
        n = mk(tag, { fields: [c.str("a projected field")] }, [t]);
        break;
      }
      case TAG.Lit: {
        const name = c.str("a literal's extension");
        n = mk(tag, { name, payload: c.bytesField("a literal's payload") }, []);
        break;
      }
      case TAG.CofSym:
        n = mk(tag, { name: c.str("a proposition symbol") }, []);
        break;
      default: {
        if (!isCubical(tag)) refuse(`${what}: byte ${at} holds ${tag}, which is no tag`);
        const count = c.u32("a child count");
        const bad = cubicalCount(tag, count);
        if (bad !== null) refuse(`${what}: the form with tag ${tag} at byte ${at} has ${count} children, not ${bad}`);
        n = mk(tag, {}, kids(count));
      }
    }
    seen[ordinal] = n;
    return n;
  };
  const root = node();
  if (c.u8("the end of a root") !== END) refuse(`${what}: a root does not end with byte 255 at byte ${c.offset - 1}`);
  return root;
}

/** Gives each tree one number: two raw nodes get the same number exactly when they are the same tree. */
export class Interner {
  private readonly ids = new WeakMap<RawNode, number>();
  private readonly table = new Map<string, number>();

  id(n: RawNode): number {
    const known = this.ids.get(n);
    if (known !== undefined) return known;
    const levels = n.levels.map((l) => `${l.base}:${l.terms.map((t) => `${t.param}+${t.offset}`).join(",")}`).join(";");
    const key = [
      n.tag,
      n.index,
      JSON.stringify(n.name),
      JSON.stringify(n.con),
      levels,
      JSON.stringify(n.fields),
      n.payload === null ? "" : toHex(n.payload),
      n.kids.map((k) => this.id(k)).join(","),
    ].join("|");
    let id = this.table.get(key);
    if (id === undefined) {
      id = this.table.size;
      this.table.set(key, id);
    }
    this.ids.set(n, id);
    return id;
  }

  same(a: RawNode, b: RawNode): boolean {
    return this.id(a) === this.id(b);
  }
}

/** Writes one root and its END byte, with a back-reference for every tree met again. */
export function writeRoot(w: Writer, root: RawNode, interner = new Interner()): void {
  const seen = new Map<number, number>();
  const node = (n: RawNode): void => {
    const id = interner.id(n);
    const ordinal = seen.get(id);
    if (ordinal !== undefined) {
      w.u8(TAG.Back);
      w.u32(ordinal);
      return;
    }
    seen.set(id, seen.size);
    w.u8(n.tag);
    switch (n.tag) {
      case TAG.Var:
      case TAG.Meta:
        w.u32(n.index);
        return;
      case TAG.Def:
      case TAG.DataTy:
      case TAG.Elim:
      case TAG.RecordTy:
        w.str(n.name);
        w.u32(n.levels.length);
        n.levels.forEach((l) => w.level(l));
        return;
      case TAG.Con:
        w.str(n.name);
        w.str(n.con);
        w.u32(n.kids.length);
        n.kids.forEach(node);
        return;
      case TAG.PathCon:
        w.str(n.name);
        w.str(n.con);
        w.u32(n.levels.length);
        n.levels.forEach((l) => w.level(l));
        return;
      case TAG.Type:
        w.level(n.levels[0]!);
        return;
      case TAG.Let:
      case TAG.The:
      case TAG.Pi:
      case TAG.App:
      case TAG.Lam:
        n.kids.forEach(node);
        return;
      case TAG.RecTy:
      case TAG.Rec:
        w.u32(n.kids.length);
        n.kids.forEach((k, i) => {
          w.str(n.fields[i]!);
          node(k);
        });
        return;
      case TAG.Proj:
        node(n.kids[0]!);
        w.str(n.fields[0]!);
        return;
      case TAG.Lit:
        w.str(n.name);
        w.bytesField(n.payload ?? new Uint8Array());
        return;
      case TAG.CofSym:
        w.str(n.name);
        return;
      default:
        w.u32(n.kids.length);
        n.kids.forEach(node);
    }
  };
  node(root);
  w.u8(END);
}
