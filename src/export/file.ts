/**
 * The file of a session (docs/export-format.md §3 to §5): the header, then
 * each item with its digests, its messages and the fields beside them.
 *
 * Every message is hashed as it stands and held to its digest, decoded, and
 * encoded again: the bytes must come back, so the digest is the digest of
 * the decoded TREES. Beyond the digests this reader holds what it can of
 * the rest (the document's "what is believed"):
 *
 * - an item's number is its place, and an item names only items before it;
 * - an item's kind agrees with its messages' first strings, and its
 *   admission with its body's message (2 exactly for "antt def assumed");
 * - a record's and a data declaration's name is the one in its message;
 * - an item's mentions are the other items its hashed streams name;
 * - every root's variables are bound in the scope §3 gives it;
 * - the first seven items are the kernel's prelude.
 *
 * It does NOT believe the admissions: the loader (load.ts) has the kernel
 * check every item again. Untrusted: nothing here decides what is admitted.
 */

import type { Level } from "../kernel/level.ts";
import { Cursor, refuse, Writer } from "./bytes.ts";
import { sha256, toHex } from "./sha256.ts";
import { Interner, mk, readRoot, TAG, writeRoot, type RawNode, type StreamScope } from "./stream.ts";

export const MAGIC = "antt stored items 2";
export const PART_MAGIC = "antt stored items 2, a part";

/** The kernel's seven built-in definitions, which begin every session (§4 "The prelude"). */
export const KERNEL_PRELUDE = ["Prim.Fiber", "Prim.IsContr", "Prim.Equiv", "hcom:V", "coe:V/along", "coe:V/across", "hcom:composite"];

export interface Header {
  readonly build: string;
  readonly how: string;
  /** The header's byte: the trust report was clean. Believed, not checked. */
  readonly clean: boolean;
  readonly count: number;
}

export interface Entry {
  readonly name: string;
  readonly type: RawNode;
}

export interface SortMsg {
  readonly name: string;
  readonly indices: number;
  readonly formation: RawNode;
  /** May use level parameter κ, numbered the level arity. */
  readonly elim: RawNode;
}

/** A face of a path constructor: `i = ε` (dim, end) or `i = j` (lo, hi), by positions among the dimensions. */
export type FaceEq = { readonly tag: "end"; readonly dim: number; readonly end: 0 | 1 } | { readonly tag: "diag"; readonly lo: number; readonly hi: number };

export interface ConMsg {
  readonly name: string;
  readonly sort: number;
  readonly dims: number;
  readonly ctorTy: RawNode;
  readonly ctorTm: RawNode;
  readonly faces: readonly { readonly eq: FaceEq; readonly term: RawNode }[];
  readonly iotaLhs: RawNode;
  readonly iotaRhs: RawNode;
}

/** A message of §3, decoded. */
export type Message =
  | { readonly kind: "def iface"; readonly sealed: boolean; readonly arity: number; readonly type: RawNode }
  | { readonly kind: "symbol iface"; readonly bound: RawNode }
  | { readonly kind: "def body"; readonly body: RawNode }
  | { readonly kind: "assumed" }
  | { readonly kind: "sealed" }
  | { readonly kind: "symbol" }
  | {
      readonly kind: "record";
      readonly name: string;
      readonly arity: number;
      readonly universe: Level;
      readonly formation: RawNode;
      readonly params: readonly Entry[];
      readonly fields: readonly Entry[];
    }
  | {
      readonly kind: "data";
      readonly arity: number;
      readonly universe: Level;
      readonly sorts: readonly SortMsg[];
      readonly cons: readonly ConMsg[];
    };

/** A field's kind in §5: external, or recursive at a sort with an arity and the instance's indices. */
export type FieldKind = { readonly tag: "ext" } | { readonly tag: "rec"; readonly sort: number; readonly arity: number; readonly indices: readonly RawNode[] };

export interface ConBeside {
  readonly fields: readonly Entry[];
  readonly kinds: readonly FieldKind[];
  readonly target: readonly RawNode[];
  /** Only for a constructor with dimensions. */
  readonly path: { readonly dims: readonly string[]; readonly sortTm: RawNode; readonly fnTy: RawNode } | null;
}

/** §5: what stands beside the messages, under no digest. */
export interface Beside {
  readonly levelNames: readonly string[];
  readonly mentions: readonly number[];
  /** A data declaration's signature. */
  readonly data: { readonly params: readonly Entry[]; readonly cons: readonly ConBeside[] } | null;
}

export type ItemKind = "def" | "data" | "record";

export interface ExportItem {
  readonly kind: ItemKind;
  readonly name: string;
  readonly number: number;
  /** 1 checked, 2 assumed, 3 on trust. Believed by nothing here: the loader checks each item. */
  readonly admission: 1 | 2 | 3;
  readonly digests: readonly string[];
  readonly messages: readonly Message[];
  readonly beside: Beside;
}

export interface ExportFile {
  readonly header: Header;
  readonly items: readonly ExportItem[];
  /** How many back-references the messages hold (a node met again). */
  readonly backReferences: number;
}

interface Known {
  readonly kind: ItemKind;
  readonly number: number;
  readonly arity: number;
}

/** What the items read so far name: definitions, sorts and records share one name space. */
export class NameTable {
  private readonly defs = new Map<string, Known>();
  private readonly sorts = new Map<string, Known>();
  private readonly records = new Map<string, Known>();

  private table(kind: "def" | "sort" | "record"): Map<string, Known> {
    return kind === "def" ? this.defs : kind === "sort" ? this.sorts : this.records;
  }

  add(kind: "def" | "sort" | "record", name: string, known: Known): void {
    if (this.defs.has(name) || this.sorts.has(name) || this.records.has(name)) refuse(`the name \`${name}\` is given twice`);
    this.table(kind).set(name, known);
  }

  get(kind: "def" | "sort" | "record", name: string): Known | undefined {
    return this.table(kind).get(name);
  }

  /** A scope for decoding streams. In a data declaration's own message, `own` answers for its sorts, which are not yet in the table. */
  scope(levelParams: number, own: { arity: number; names: Set<string> } | null = null): StreamScope {
    return {
      levelParams,
      arity: (kind, name) => {
        const k = this.get(kind, name);
        if (k !== undefined) return k.arity;
        if (own !== null && kind === "sort") {
          own.names.add(name);
          return own.arity;
        }
        return refuse(`a stream names the ${kind} \`${name}\`, which no earlier item declares`);
      },
    };
  }
}

/** Reads one root and holds it to canonical form: re-encoded, it gives the same bytes. */
function root(c: Cursor, scope: StreamScope, what: string, interner: Interner): RawNode {
  const start = c.offset;
  const node = readRoot(c, scope, what);
  const read = c.bytes.subarray(start, c.offset);
  const w = new Writer();
  writeRoot(w, node, interner);
  const again = w.result();
  if (again.length !== read.length || !again.every((b, k) => b === read[k])) {
    refuse(`${what}: the stream at byte ${start} is not canonical (a tree met again is not written as a back-reference, or the reverse)`);
  }
  return node;
}

/** Counts the back-references in a canonical root by encoding it once more: cheap, and only for reports. */
function backRefs(n: RawNode, interner: Interner): number {
  const seen = new Set<number>();
  let back = 0;
  const go = (x: RawNode): void => {
    const id = interner.id(x);
    if (seen.has(id)) {
      back++;
      return;
    }
    seen.add(id);
    x.kids.forEach(go);
  };
  go(n);
  return back;
}

function closed(n: RawNode, scope: number, what: string): void {
  if (n.needs > scope) refuse(`${what}: a variable is free beyond the ${scope} that its scope binds`);
}

/**
 * Decodes one message of §3. A body's message has no level arity of its
 * own: `bodyArity` is the one its interface gave.
 */
export function readMessage(
  bytes: Uint8Array,
  names: NameTable,
  what: string,
  bodyArity = 0,
  interner = new Interner(),
): { message: Message; backReferences: number } {
  const c = new Cursor(bytes, what);
  const roots: RawNode[] = [];
  const r = (scope: StreamScope, whatRoot: string): RawNode => {
    const n = root(c, scope, `${what}, ${whatRoot}`, interner);
    roots.push(n);
    return n;
  };
  const first = c.str("the message's first string");
  let message: Message;
  switch (first) {
    case "antt def iface":
    case "antt sealed iface": {
      const arity = c.u32("the level arity");
      const type = r(names.scope(arity), "the type");
      closed(type, 0, `${what}, the type`);
      message = { kind: "def iface", sealed: first === "antt sealed iface", arity, type };
      break;
    }
    case "antt symbol iface": {
      if (c.u32("the level arity") !== 0) refuse(`${what}: a proposition symbol has level parameters`);
      const f = r(names.scope(0), "its sort");
      if (f.tag !== TAG.CofType) refuse(`${what}: a proposition symbol's type is not 𝔽`);
      const b = r(names.scope(0), "its bound");
      closed(b, 0, `${what}, the bound`);
      message = { kind: "symbol iface", bound: b };
      break;
    }
    case "antt def body": {
      const body = r(names.scope(bodyArity), "the body");
      closed(body, 0, `${what}, the body`);
      message = { kind: "def body", body };
      break;
    }
    case "antt def assumed":
      message = { kind: "assumed" };
      break;
    case "antt def sealed":
      message = { kind: "sealed" };
      break;
    case "antt def symbol":
      message = { kind: "symbol" };
      break;
    case "antt record decl": {
      const name = c.str("the record's name");
      const arity = c.u32("the level arity");
      const universe = c.level(arity, "the record's universe");
      const scope = names.scope(arity);
      const formation = r(scope, "the formation type");
      closed(formation, 0, `${what}, the formation type`);
      const tele = (of: string, base: number): Entry[] => {
        const out: Entry[] = [];
        const count = c.u32(`the count of ${of}`);
        for (let k = 0; k < count; k++) {
          const entry = c.str(`a name among ${of}`);
          const type = r(scope, `${of} \`${entry}\``);
          closed(type, base + k, `${what}, ${of} \`${entry}\``);
          out.push({ name: entry, type });
        }
        return out;
      };
      const params = tele("the parameters", 0);
      const fields = tele("the fields", params.length);
      message = { kind: "record", name, arity, universe, formation, params, fields };
      break;
    }
    case "antt data decl": {
      const arity = c.u32("the level arity");
      const universe = c.level(arity, "the declaration's universe");
      const own = { arity, names: new Set<string>() };
      const scope = names.scope(arity, own);
      const elimScope = names.scope(arity + 1, own);
      const sorts: SortMsg[] = [];
      const ns = c.u32("the number of sorts");
      for (let k = 0; k < ns; k++) {
        const name = c.str("a sort's name");
        const indices = c.u32("a sort's index count");
        const formation = r(scope, `the formation type of \`${name}\``);
        const elim = r(elimScope, `the eliminator type of \`${name}\``);
        closed(formation, 0, `${what}, the formation type of \`${name}\``);
        closed(elim, 0, `${what}, the eliminator type of \`${name}\``);
        sorts.push({ name, indices, formation, elim });
      }
      const cons: ConMsg[] = [];
      const nc = c.u32("the number of constructors");
      for (let k = 0; k < nc; k++) {
        const name = c.str("a constructor's name");
        const sort = c.u32("a constructor's sort");
        if (sort >= ns) refuse(`${what}: constructor \`${name}\` has sort ${sort} of ${ns}`);
        const dims = c.u32("a constructor's dimension count");
        const ctorTy = r(scope, `the type of \`${name}\``);
        const ctorTm = r(scope, `the term of \`${name}\``);
        closed(ctorTy, 0, `${what}, the type of \`${name}\``);
        closed(ctorTm, 0, `${what}, the term of \`${name}\``);
        const faces: { eq: FaceEq; term: RawNode }[] = [];
        if (dims > 0) {
          const nf = c.u32("a face count");
          for (let f = 0; f < nf; f++) {
            const shape = c.u32("a face's shape");
            let eq: FaceEq;
            if (shape === 0) {
              const dim = c.u32("a face's dimension");
              const end = c.u32("a face's end");
              if (dim >= dims || (end !== 0 && end !== 1)) refuse(`${what}: a face of \`${name}\` is not i = 0 or i = 1 of its dimensions`);
              eq = { tag: "end", dim, end };
            } else if (shape === 1) {
              const lo = c.u32("a face's first dimension");
              const hi = c.u32("a face's second dimension");
              if (!(lo < hi && hi < dims)) refuse(`${what}: a face of \`${name}\` is not i = j with i before j`);
              eq = { tag: "diag", lo, hi };
            } else {
              return refuse(`${what}: a face of \`${name}\` has shape ${shape}`);
            }
            faces.push({ eq, term: r(scope, `a face of \`${name}\``) });
          }
        }
        const iotaLhs = r(elimScope, `the computation rule of \`${name}\``);
        const iotaRhs = r(elimScope, `the computation rule of \`${name}\``);
        cons.push({ name, sort, dims, ctorTy, ctorTm, faces, iotaLhs, iotaRhs });
      }
      for (const n of own.names) {
        if (!sorts.some((s) => s.name === n)) refuse(`${what}: a stream names the sort \`${n}\`, which neither this declaration nor an earlier item declares`);
      }
      message = { kind: "data", arity, universe, sorts, cons };
      break;
    }
    default:
      return refuse(`${what}: the message begins with ${JSON.stringify(first)}, which is no message's first string`);
  }
  c.end();
  return { message, backReferences: roots.reduce((s, n) => s + backRefs(n, interner), 0) };
}

/**
 * Encodes a message of §3, the reverse of `readMessage`. `root` may replace
 * each root first (a round trip through other terms); with the identity a
 * message read from a file comes back byte for byte, as `readMessage` holds.
 */
export function writeMessage(m: Message, root: (n: RawNode) => RawNode = (n) => n, interner = new Interner()): Uint8Array {
  const w = new Writer();
  const r = (n: RawNode): void => writeRoot(w, root(n), interner);
  const tele = (es: readonly Entry[]): void => {
    w.u32(es.length);
    for (const e of es) {
      w.str(e.name);
      r(e.type);
    }
  };
  switch (m.kind) {
    case "def iface":
      w.str(m.sealed ? "antt sealed iface" : "antt def iface");
      w.u32(m.arity);
      r(m.type);
      break;
    case "symbol iface":
      w.str("antt symbol iface");
      w.u32(0);
      writeRoot(w, mk(TAG.CofType, {}, []), interner);
      r(m.bound);
      break;
    case "def body":
      w.str("antt def body");
      r(m.body);
      break;
    case "assumed":
      w.str("antt def assumed");
      break;
    case "sealed":
      w.str("antt def sealed");
      break;
    case "symbol":
      w.str("antt def symbol");
      break;
    case "record":
      w.str("antt record decl");
      w.str(m.name);
      w.u32(m.arity);
      w.level(m.universe);
      r(m.formation);
      tele(m.params);
      tele(m.fields);
      break;
    case "data":
      w.str("antt data decl");
      w.u32(m.arity);
      w.level(m.universe);
      w.u32(m.sorts.length);
      for (const s of m.sorts) {
        w.str(s.name);
        w.u32(s.indices);
        r(s.formation);
        r(s.elim);
      }
      w.u32(m.cons.length);
      for (const c of m.cons) {
        w.str(c.name);
        w.u32(c.sort);
        w.u32(c.dims);
        r(c.ctorTy);
        r(c.ctorTm);
        if (c.dims > 0) {
          w.u32(c.faces.length);
          for (const f of c.faces) {
            if (f.eq.tag === "end") {
              w.u32(0);
              w.u32(f.eq.dim);
              w.u32(f.eq.end);
            } else {
              w.u32(1);
              w.u32(f.eq.lo);
              w.u32(f.eq.hi);
            }
            r(f.term);
          }
        }
        r(c.iotaLhs);
        r(c.iotaRhs);
      }
      break;
  }
  return w.result();
}

/** The digest of a message, as `antt_text::digest` makes it: the SHA-256 of its bytes, in hexadecimal. */
export function messageDigest(m: Message, root?: (n: RawNode) => RawNode, interner?: Interner): string {
  return toHex(sha256(writeMessage(m, root, interner)));
}

/** Reads a whole file of a session. Throws FormatError at the first thing that is not as the format says. */
export function readExport(bytes: Uint8Array): ExportFile {
  const c = new Cursor(bytes, "the file");
  const magic = c.str("the header");
  if (magic === PART_MAGIC) refuse("the file is a part (§4 \"A part\"), not a whole session; this reader reads whole sessions");
  if (magic !== MAGIC) refuse(`the file begins with ${JSON.stringify(magic.slice(0, 40))}, not "${MAGIC}"`);
  const build = c.str("the build's string");
  const how = c.str("the words on how the session was made");
  const cleanByte = c.u8("the trust report's byte");
  if (cleanByte > 1) refuse(`the trust report's byte is ${cleanByte}`);
  const count = c.u32("the number of items");
  const header: Header = { build, how, clean: cleanByte === 1, count };

  const names = new NameTable();
  const interner = new Interner();
  const items: ExportItem[] = [];
  let backReferences = 0;
  for (let k = 0; k < count; k++) {
    const kindByte = c.u8("an item's kind");
    const kind: ItemKind | undefined = (["def", "data", "record"] as const)[kindByte - 1];
    if (kind === undefined) refuse(`item ${k}: kind ${kindByte} is none of 1, 2, 3`);
    const name = c.str("an item's name");
    const what = `item ${k} \`${name}\``;
    const number = c.u32("an item's number");
    if (number !== k) refuse(`${what}: its number is ${number}, not its place ${k}`);
    const admission = c.u8("an item's admission");
    if (admission !== 1 && admission !== 2 && admission !== 3) refuse(`${what}: admission ${admission} is none of 1, 2, 3`);

    const digests: string[] = [];
    const messages: Message[] = [];
    for (let m = 0; m < (kind === "def" ? 2 : 1); m++) {
      const digest = c.take(32, `${what}: a digest`);
      const raw = c.bytesField(`${what}: a message`);
      const actual = sha256(raw);
      if (toHex(actual) !== toHex(digest)) refuse(`${what}: message ${m} does not hash to its digest`);
      const m0 = messages[0];
      const bodyArity = m0?.kind === "def iface" ? m0.arity : 0;
      const read = readMessage(raw, names, `${what}, message ${m}`, bodyArity, interner);
      digests.push(toHex(digest));
      messages.push(read.message);
      backReferences += read.backReferences;
    }
    const [m0, m1] = messages;
    let arity: number;
    if (kind === "def") {
      if (m0?.kind === "def iface") {
        arity = m0.arity;
        const ok = m0.sealed ? m1?.kind === "sealed" : m1?.kind === "def body" || m1?.kind === "assumed";
        if (!ok) refuse(`${what}: its interface and its body's message do not agree (${m1?.kind})`);
      } else if (m0?.kind === "symbol iface") {
        arity = 0;
        if (m1?.kind !== "symbol") refuse(`${what}: a proposition symbol's body's message is not "antt def symbol"`);
      } else {
        return refuse(`${what}: a definition's first message is no interface`);
      }
      if ((admission === 2) !== (m1?.kind === "assumed")) refuse(`${what}: admission ${admission} with a body's message of kind ${m1?.kind}`);
    } else if (kind === "record") {
      if (m0?.kind !== "record") return refuse(`${what}: a record's message is no record declaration`);
      if (m0.name !== name) refuse(`${what}: the message names the record \`${m0.name}\``);
      if (admission === 2) refuse(`${what}: a declaration with admission 2`);
      arity = m0.arity;
    } else {
      if (m0?.kind !== "data") return refuse(`${what}: a data declaration's message is no data declaration`);
      if (m0.sorts[0]?.name !== name) refuse(`${what}: the message's first sort is \`${m0.sorts[0]?.name}\``);
      if (admission === 2) refuse(`${what}: a declaration with admission 2`);
      arity = m0.arity;
    }

    const beside = readBeside(c.bytesField(`${what}: the fields beside the messages`), kind, messages, names, arity, `${what}, the fields beside`);
    if (beside.levelNames.length !== arity) refuse(`${what}: ${beside.levelNames.length} level parameter names for level arity ${arity}`);

    if (kind === "data" && m0?.kind === "data") {
      for (const s of m0.sorts) names.add("sort", s.name, { kind, number: k, arity });
    } else {
      names.add(kind === "def" ? "def" : "record", name, { kind, number: k, arity });
    }
    checkMentions(messages, beside, names, k, what);
    items.push({ kind, name, number: k, admission, digests, messages, beside });
  }
  c.end();

  for (let k = 0; k < KERNEL_PRELUDE.length; k++) {
    if (items[k]?.name !== KERNEL_PRELUDE[k] || items[k]?.kind !== "def") refuse(`item ${k} is not the kernel's built-in \`${KERNEL_PRELUDE[k]}\``);
  }
  return { header, items, backReferences };
}

function readBeside(bytes: Uint8Array, kind: ItemKind, messages: readonly Message[], names: NameTable, arity: number, what: string): Beside {
  const c = new Cursor(bytes, what);
  const levelNames: string[] = [];
  const nl = c.u32("the count of level parameter names");
  for (let k = 0; k < nl; k++) levelNames.push(c.str("a level parameter's name"));
  const mentions: number[] = [];
  const nm = c.u32("the count of mentions");
  for (let k = 0; k < nm; k++) mentions.push(c.u32("a mention"));
  let data: Beside["data"] = null;
  const m0 = messages[0];
  if (kind === "data" && m0?.kind === "data") {
    const own = { arity, names: new Set<string>() };
    const scope = names.scope(arity, own);
    // The streams here are under no digest; the interner is fresh so that their sharing is their own.
    const interner = new Interner();
    const rt = (whatRoot: string): RawNode => root(c, scope, `${what}, ${whatRoot}`, interner);
    const tele = (of: string): Entry[] => {
      const out: Entry[] = [];
      const n = c.u32(`the count of ${of}`);
      for (let k = 0; k < n; k++) {
        const name = c.str(`a name among ${of}`);
        out.push({ name, type: rt(`${of} \`${name}\``) });
      }
      return out;
    };
    const terms = (of: string): RawNode[] => {
      const out: RawNode[] = [];
      const n = c.u32(`the count of ${of}`);
      for (let k = 0; k < n; k++) out.push(rt(of));
      return out;
    };
    const params = tele("the parameters");
    const nc = c.u32("the number of constructors");
    if (nc !== m0.cons.length) refuse(`${what}: ${nc} constructors beside a message with ${m0.cons.length}`);
    const cons: ConBeside[] = [];
    for (const con of m0.cons) {
      const fields = tele(`the fields of \`${con.name}\``);
      const kinds: FieldKind[] = fields.map(() => {
        const tag = c.u8("a field's kind");
        if (tag === 0) return { tag: "ext" };
        if (tag !== 1) return refuse(`${what}: a field of \`${con.name}\` has kind ${tag}`);
        const sort = c.u32("a recursive field's sort");
        const fieldArity = c.u32("a recursive field's arity");
        return { tag: "rec", sort, arity: fieldArity, indices: terms("a recursive field's indices") };
      });
      const target = terms(`the target indices of \`${con.name}\``);
      let path: ConBeside["path"] = null;
      if (con.dims > 0) {
        const nd = c.u32("the count of dimension names");
        if (nd !== con.dims) refuse(`${what}: ${nd} dimension names for ${con.dims} dimensions of \`${con.name}\``);
        const dims: string[] = [];
        for (let k = 0; k < nd; k++) dims.push(c.str("a dimension's name"));
        path = { dims, sortTm: rt(`the target of \`${con.name}\``), fnTy: rt(`the constant's type of \`${con.name}\``) };
      }
      cons.push({ fields, kinds, target, path });
    }
    for (const n of own.names) {
      if (!m0.sorts.some((s) => s.name === n)) refuse(`${what}: a stream names the sort \`${n}\`, which nothing before declares`);
    }
    data = { params, cons };
  }
  c.end();
  return { levelNames, mentions, data };
}

const NAMING: ReadonlySet<number> = new Set([TAG.Def, TAG.CofSym, TAG.DataTy, TAG.Elim, TAG.Con, TAG.PathCon, TAG.RecordTy]);

/** The item numbers that the item's hashed streams name, other than itself. Refuses a name that nothing before declares. */
function named(messages: readonly Message[], names: NameTable, self: number, what: string): Set<number> {
  const m0 = messages[0];
  const ownSorts = new Set(m0?.kind === "data" ? m0.sorts.map((x) => x.name) : []);
  const out = new Set<number>();
  const seen = new Set<RawNode>();
  const go = (n: RawNode): void => {
    if (seen.has(n)) return;
    seen.add(n);
    let known: Known | undefined;
    if (n.tag === TAG.Def || n.tag === TAG.CofSym) known = names.get("def", n.name);
    else if (n.tag === TAG.DataTy || n.tag === TAG.Elim || n.tag === TAG.Con || n.tag === TAG.PathCon) known = names.get("sort", n.name);
    else if (n.tag === TAG.RecordTy) known = names.get("record", n.name);
    const naming = NAMING.has(n.tag);
    if (naming && known === undefined && !ownSorts.has(n.name)) refuse(`${what}: a stream names \`${n.name}\`, which no earlier item of that kind declares`);
    if (n.tag === TAG.CofSym && known !== undefined && known.arity !== 0) refuse(`${what}: \`${n.name}\` is no proposition symbol`);
    if (known !== undefined && known.number !== self) out.add(known.number);
    n.kids.forEach(go);
  };
  for (const m of messages) {
    switch (m.kind) {
      case "def iface":
        go(m.type);
        break;
      case "symbol iface":
        go(m.bound);
        break;
      case "def body":
        go(m.body);
        break;
      case "record":
        go(m.formation);
        m.params.forEach((e) => go(e.type));
        m.fields.forEach((e) => go(e.type));
        break;
      case "data":
        m.sorts.forEach((s) => {
          go(s.formation);
          go(s.elim);
        });
        m.cons.forEach((con) => {
          [con.ctorTy, con.ctorTm, con.iotaLhs, con.iotaRhs].forEach(go);
          con.faces.forEach((f) => go(f.term));
        });
        break;
      default:
        break;
    }
  }
  return out;
}

function checkMentions(messages: readonly Message[], beside: Beside, names: NameTable, self: number, what: string): void {
  const want = named(messages, names, self, what);
  const have = new Set(beside.mentions);
  if (have.size !== beside.mentions.length) refuse(`${what}: an item is mentioned twice`);
  for (const k of have) if (k >= self) refuse(`${what}: it mentions item ${k}, which is not before it`);
  const missing = [...want].filter((k) => !have.has(k));
  const extra = [...have].filter((k) => !want.has(k));
  if (missing.length > 0 || extra.length > 0) {
    refuse(`${what}: its mentions disagree with its streams (not mentioned: ${missing.join(", ") || "none"}; mentioned but not named: ${extra.join(", ") || "none"})`);
  }
}
