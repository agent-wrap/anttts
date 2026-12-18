/**
 * From the stream's raw nodes to the kernel's terms, and back. The two
 * differ only in layout, never in meaning:
 *
 * - the stream writes one `Ext` per dimension over an `ExtBody` of the
 *   family and a `Sys`; the kernel has one `Ext` with all the dimensions;
 * - the stream writes the bound position of a Kan form as a `Bind` record,
 *   and a TCoe's line as a `Spec` of the sort and its parameters;
 * - the stream writes no binder names; the kernel's terms carry names for
 *   people only, so they are made up here.
 *
 * `termToRaw(rawToTerm(n))` is the same tree as `n` (test/export.test.ts).
 */

import type { Face, Term } from "../kernel/term.ts";
import { refuse } from "./bytes.ts";
import { mk, TAG, type RawNode } from "./stream.ts";

/** Thrown for a node the kernel has no term for: a native literal. */
export class Unsupported extends Error {
  constructor(message: string) {
    super(message);
    this.name = "Unsupported";
  }
}

/** Converts raw nodes to terms; a node met twice gives the same term object. */
export class ToTerm {
  private readonly memo = new Map<RawNode, Term>();

  term(n: RawNode): Term {
    const known = this.memo.get(n);
    if (known !== undefined) return known;
    const t = this.make(n);
    this.memo.set(n, t);
    return t;
  }

  private kid(n: RawNode, k: number): Term {
    return this.term(n.kids[k]!);
  }

  /** The body of a `Bind` at a bound position. */
  private bind(n: RawNode, k: number): Term {
    const b = n.kids[k]!;
    if (b.tag !== TAG.Bind) refuse(`a bound position of the form with tag ${n.tag} holds tag ${b.tag}, not a Bind`);
    return this.term(b.kids[0]!);
  }

  private make(n: RawNode): Term {
    const k = (i: number): Term => this.kid(n, i);
    switch (n.tag) {
      case TAG.Var:
        return { tag: "Var", index: n.index };
      case TAG.Def:
        return { tag: "Def", name: n.name, levels: n.levels };
      case TAG.Let:
        return { tag: "Let", name: "x", type: k(0), value: k(1), body: k(2) };
      case TAG.The:
        return { tag: "The", type: k(0), term: k(1) };
      case TAG.Type:
        return { tag: "Type", level: n.levels[0]! };
      case TAG.Pi: {
        const d = n.kids[0]!.tag;
        const name = d === TAG.IType ? "i" : d === TAG.CofType ? "α" : d === TAG.PrfType ? "p" : "x";
        return { tag: "Pi", name, dom: k(0), cod: k(1) };
      }
      case TAG.Lam:
        return { tag: "Lam", name: "x", body: k(0) };
      case TAG.App:
        return { tag: "App", fn: k(0), arg: k(1) };
      case TAG.RecTy:
        return { tag: "RecTy", fields: n.fields.map((name, i) => ({ name, type: k(i) })) };
      case TAG.Rec:
        return { tag: "Rec", fields: n.fields.map((name, i) => ({ name, value: k(i) })) };
      case TAG.Proj:
        return { tag: "Proj", term: k(0), field: n.fields[0]! };
      case TAG.Meta:
        return { tag: "Meta", id: n.index };
      case TAG.DataTy:
        return { tag: "DataTy", sort: n.name, levels: n.levels };
      case TAG.Elim:
        return { tag: "Elim", sort: n.name, levels: n.levels };
      case TAG.Con:
        return { tag: "Con", sort: n.name, con: n.con, args: n.kids.map((x) => this.term(x)) };
      case TAG.RecordTy:
        return { tag: "RecordTy", name: n.name, levels: n.levels };
      case TAG.PathCon:
        return { tag: "PCon", sort: n.name, con: n.con, levels: n.levels };
      case TAG.Lit:
        throw new Unsupported(`a literal of the native extension \`${n.name}\`: this kernel has no native literals`);
      case TAG.CofSym:
        return { tag: "CofSym", name: n.name };
      case TAG.IType:
        return { tag: "I" };
      case TAG.I0:
        return { tag: "I0" };
      case TAG.I1:
        return { tag: "I1" };
      case TAG.CofType:
        return { tag: "F" };
      case TAG.CofEq:
        return { tag: "CofEq", left: k(0), right: k(1) };
      case TAG.CofAnd:
        return { tag: "CofAnd", left: k(0), right: k(1) };
      case TAG.CofOr:
        return { tag: "CofOr", left: k(0), right: k(1) };
      case TAG.CofTop:
        return { tag: "CofTop" };
      case TAG.CofBot:
        return { tag: "CofBot" };
      case TAG.PrfType:
        return { tag: "PrfTy", cof: k(0) };
      case TAG.Prf:
        return { tag: "Prf" };
      case TAG.ILam:
        return { tag: "ILam", name: "i", body: k(0) };
      case TAG.CLam:
        return { tag: "CLam", name: "α", body: k(0) };
      case TAG.LamP:
        return { tag: "LamP", cof: k(0), body: k(1) };
      case TAG.Ext:
      case TAG.ExtBody: {
        let cur = n;
        let dims = 0;
        while (cur.tag === TAG.Ext) {
          dims++;
          cur = cur.kids[0]!;
        }
        if (cur.tag !== TAG.ExtBody) refuse(`an Ext holds tag ${cur.tag}, not another Ext or an ExtBody`);
        const boundary = cur.kids[1]!;
        if (boundary.tag !== TAG.Sys) refuse(`an ExtBody's boundary has tag ${boundary.tag}, not a Sys`);
        const names = Array.from({ length: dims }, (_, i) => (dims === 1 ? "i" : `i${i}`));
        return { tag: "Ext", names, family: this.term(cur.kids[0]!), faces: this.faces(boundary.kids) };
      }
      case TAG.ExtLam:
        return { tag: "ExtLam", name: "i", body: k(0) };
      case TAG.ExtApp:
        return { tag: "ExtApp", term: k(0), dims: n.kids.slice(1).map((x) => this.term(x)) };
      case TAG.SubTy:
        return { tag: "SubTy", type: k(0), cof: k(1), term: k(2) };
      case TAG.InS:
        return { tag: "InS", term: k(0) };
      case TAG.OutS:
        return { tag: "OutS", term: k(0) };
      case TAG.Sys:
        return { tag: "Sys", faces: this.faces(n.kids) };
      case TAG.Coe:
      case TAG.FCoe:
        return { tag: n.tag === TAG.Coe ? "Coe" : "FCoe", r: k(0), s: k(1), name: "z", line: this.bind(n, 2), arg: k(3) };
      case TAG.HCom: {
        const tubes = [];
        for (let i = 4; i < n.kids.length; i += 2) tubes.push({ cof: k(i), name: "z", body: this.bind(n, i + 1) });
        return { tag: "HCom", r: k(0), s: k(1), type: k(2), tubes, cap: k(3) };
      }
      case TAG.V:
        return { tag: "V", r: k(0), a: k(1), b: k(2), e: k(3) };
      case TAG.VIn:
        return { tag: "VIn", r: k(0), a: k(1), b: k(2), e: k(3), u: k(4), v: k(5) };
      case TAG.VProj:
        return { tag: "VProj", r: k(0), a: k(1), b: k(2), e: k(3), arg: k(4) };
      case TAG.Box: {
        const sides = [];
        for (let i = 4; i < n.kids.length; i += 3) sides.push({ cof: k(i), name: "z", tube: this.bind(n, i + 1), side: k(i + 2) });
        return { tag: "Box", r: k(0), s: k(1), type: k(2), sides, cap: k(3) };
      }
      case TAG.Cap: {
        const tubes = [];
        for (let i = 4; i < n.kids.length; i += 2) tubes.push({ cof: k(i), name: "z", body: this.bind(n, i + 1) });
        return { tag: "Cap", r: k(0), s: k(1), type: k(2), tubes, arg: k(3) };
      }
      case TAG.TCoe: {
        const b = n.kids[2]!;
        if (b.tag !== TAG.Bind) refuse("a TCoe's line is not a Bind");
        const spec = b.kids[0]!;
        if (spec.tag !== TAG.Spec || spec.kids[0]!.tag !== TAG.DataTy) refuse("a TCoe's line is not a Spec of a sort");
        const line = spec.kids.reduce<Term | null>((f, x) => (f === null ? this.term(x) : { tag: "App", fn: f, arg: this.term(x) }), null)!;
        return { tag: "TCoe", r: k(0), s: k(1), name: "z", line, indices: n.kids.slice(4).map((x) => this.term(x)), arg: k(3) };
      }
      case TAG.Bind:
        return refuse("a Bind stands where no bound position is");
      case TAG.Spec:
        return refuse("a Spec stands outside a TCoe's line");
      default:
        return refuse(`no term has tag ${n.tag}`);
    }
  }

  private faces(kids: readonly RawNode[]): Face[] {
    const out: Face[] = [];
    for (let i = 0; i < kids.length; i += 2) out.push({ cof: this.term(kids[i]!), body: this.term(kids[i + 1]!) });
    return out;
  }
}

const rawOf = new WeakMap<Term, RawNode>();

/** The raw tree of a term, as AnTT's encoder writes it. A term object met twice is converted once. */
export function termToRaw(t: Term): RawNode {
  const known = rawOf.get(t);
  if (known !== undefined) return known;
  const n = toRaw(t);
  rawOf.set(t, n);
  return n;
}

function toRaw(t: Term): RawNode {
  const r = termToRaw;
  const bind = (body: Term): RawNode => mk(TAG.Bind, {}, [r(body)]);
  const sys = (faces: readonly Face[]): RawNode => mk(TAG.Sys, {}, faces.flatMap((f) => [r(f.cof), r(f.body)]));
  switch (t.tag) {
    case "Var":
      return mk(TAG.Var, { index: t.index }, []);
    case "Def":
      return mk(TAG.Def, { name: t.name, levels: t.levels }, []);
    case "Let":
      return mk(TAG.Let, {}, [r(t.type), r(t.value), r(t.body)]);
    case "The":
      return mk(TAG.The, {}, [r(t.type), r(t.term)]);
    case "Type":
      return mk(TAG.Type, { levels: [t.level] }, []);
    case "Pi":
      return mk(TAG.Pi, {}, [r(t.dom), r(t.cod)]);
    case "Lam":
      return mk(TAG.Lam, {}, [r(t.body)]);
    case "App":
      return mk(TAG.App, {}, [r(t.fn), r(t.arg)]);
    case "RecTy":
      return mk(TAG.RecTy, { fields: t.fields.map((f) => f.name) }, t.fields.map((f) => r(f.type)));
    case "Rec":
      return mk(TAG.Rec, { fields: t.fields.map((f) => f.name) }, t.fields.map((f) => r(f.value)));
    case "Proj":
      return mk(TAG.Proj, { fields: [t.field] }, [r(t.term)]);
    case "Meta":
      return mk(TAG.Meta, { index: t.id }, []);
    case "DataTy":
      return mk(TAG.DataTy, { name: t.sort, levels: t.levels }, []);
    case "Elim":
      return mk(TAG.Elim, { name: t.sort, levels: t.levels }, []);
    case "Con":
      return mk(TAG.Con, { name: t.sort, con: t.con }, t.args.map(r));
    case "RecordTy":
      return mk(TAG.RecordTy, { name: t.name, levels: t.levels }, []);
    case "PCon":
      return mk(TAG.PathCon, { name: t.sort, con: t.con, levels: t.levels }, []);
    case "CofSym":
      return mk(TAG.CofSym, { name: t.name }, []);
    case "I":
      return mk(TAG.IType, {}, []);
    case "I0":
      return mk(TAG.I0, {}, []);
    case "I1":
      return mk(TAG.I1, {}, []);
    case "F":
      return mk(TAG.CofType, {}, []);
    case "CofEq":
      return mk(TAG.CofEq, {}, [r(t.left), r(t.right)]);
    case "CofAnd":
      return mk(TAG.CofAnd, {}, [r(t.left), r(t.right)]);
    case "CofOr":
      return mk(TAG.CofOr, {}, [r(t.left), r(t.right)]);
    case "CofTop":
      return mk(TAG.CofTop, {}, []);
    case "CofBot":
      return mk(TAG.CofBot, {}, []);
    case "PrfTy":
      return mk(TAG.PrfType, {}, [r(t.cof)]);
    case "Prf":
      return mk(TAG.Prf, {}, []);
    case "ILam":
      return mk(TAG.ILam, {}, [r(t.body)]);
    case "CLam":
      return mk(TAG.CLam, {}, [r(t.body)]);
    case "LamP":
      return mk(TAG.LamP, {}, [r(t.cof), r(t.body)]);
    case "Ext": {
      let out = mk(TAG.ExtBody, {}, [r(t.family), sys(t.faces)]);
      for (let i = 0; i < t.names.length; i++) out = mk(TAG.Ext, {}, [out]);
      return out;
    }
    case "ExtLam":
      return mk(TAG.ExtLam, {}, [r(t.body)]);
    case "ExtApp":
      return mk(TAG.ExtApp, {}, [r(t.term), ...t.dims.map(r)]);
    case "SubTy":
      return mk(TAG.SubTy, {}, [r(t.type), r(t.cof), r(t.term)]);
    case "InS":
      return mk(TAG.InS, {}, [r(t.term)]);
    case "OutS":
      return mk(TAG.OutS, {}, [r(t.term)]);
    case "Sys":
      return sys(t.faces);
    case "Coe":
    case "FCoe":
      return mk(t.tag === "Coe" ? TAG.Coe : TAG.FCoe, {}, [r(t.r), r(t.s), bind(t.line), r(t.arg)]);
    case "HCom":
      return mk(TAG.HCom, {}, [r(t.r), r(t.s), r(t.type), r(t.cap), ...t.tubes.flatMap((u) => [r(u.cof), bind(u.body)])]);
    case "V":
      return mk(TAG.V, {}, [r(t.r), r(t.a), r(t.b), r(t.e)]);
    case "VIn":
      return mk(TAG.VIn, {}, [r(t.r), r(t.a), r(t.b), r(t.e), r(t.u), r(t.v)]);
    case "VProj":
      return mk(TAG.VProj, {}, [r(t.r), r(t.a), r(t.b), r(t.e), r(t.arg)]);
    case "Box":
      return mk(TAG.Box, {}, [r(t.r), r(t.s), r(t.type), r(t.cap), ...t.sides.flatMap((x) => [r(x.cof), bind(x.tube), r(x.side)])]);
    case "Cap":
      return mk(TAG.Cap, {}, [r(t.r), r(t.s), r(t.type), r(t.arg), ...t.tubes.flatMap((u) => [r(u.cof), bind(u.body)])]);
    case "TCoe": {
      const args: Term[] = [];
      let head = t.line;
      while (head.tag === "App") {
        args.unshift(head.arg);
        head = head.fn;
      }
      const spec = mk(TAG.Spec, {}, [r(head), ...args.map(r)]);
      return mk(TAG.TCoe, {}, [r(t.r), r(t.s), mk(TAG.Bind, {}, [spec]), r(t.arg), ...t.indices.map(r)]);
    }
  }
}
