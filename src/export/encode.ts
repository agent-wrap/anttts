/**
 * The kernel's own declarations as AnTT's messages (docs/export-format.md
 * §3): what AnTT would hash for the same item. With these, a term that a
 * reader made can be held to AnTT's digest of the same text.
 *
 * A data declaration's message also holds what AnTT DERIVES from the
 * signature: each sort's eliminator type and each constructor's computation
 * rule. This kernel derives its own as values, not as terms, so the caller
 * gives those roots (from AnTT's message). The rest is made here from the
 * signature: formation types, constructor types and terms, faces. Since
 * those determine the signature (§5, "A reader holds the signature to the
 * digest"), equal digests mean equal signatures.
 *
 * Untrusted: nothing here decides what is admitted.
 */

import type { AxiomDecl, DataDecl, DefinitionDecl, RecordDecl, SealedDecl, SymbolDecl } from "../kernel/kernel.ts";
import { levelParam, type Level } from "../kernel/level.ts";
import { mapSubterms, shift, type Term } from "../kernel/term.ts";
import { termToRaw } from "./convert.ts";
import type { FaceEq, Message } from "./file.ts";
import type { RawNode } from "./stream.ts";

/** A definition's two messages: interface, then body. */
export function definitionMessages(d: DefinitionDecl): [Message, Message] {
  return [
    { kind: "def iface", sealed: false, arity: d.levelParams.length, type: termToRaw(d.type) },
    { kind: "def body", body: termToRaw(d.body) },
  ];
}

export function axiomMessages(d: AxiomDecl): [Message, Message] {
  return [{ kind: "def iface", sealed: false, arity: d.levelParams.length, type: termToRaw(d.type) }, { kind: "assumed" }];
}

/** A sealed constant's interface is its declared type `A [ψ ↦ u]`, written whole. */
export function sealedMessages(d: SealedDecl): [Message, Message] {
  return [{ kind: "def iface", sealed: true, arity: d.levelParams.length, type: termToRaw(d.type) }, { kind: "sealed" }];
}

export function symbolMessages(d: SymbolDecl): [Message, Message] {
  return [{ kind: "symbol iface", bound: termToRaw(d.bound) }, { kind: "symbol" }];
}

const v = (index: number): Term => ({ tag: "Var", index });
const app = (fn: Term, args: readonly Term[]): Term => args.reduce<Term>((f, arg) => ({ tag: "App", fn: f, arg }), fn);
const pis = (doms: readonly Term[], cod: Term): Term => doms.reduceRight<Term>((acc, dom) => ({ tag: "Pi", name: "x", dom, cod: acc }), cod);
const lams = (n: number, body: Term): Term => {
  let t = body;
  for (let k = 0; k < n; k++) t = { tag: "Lam", name: "x", body: t };
  return t;
};

export function recordMessage(r: RecordDecl): Message {
  const entries = (es: RecordDecl["params"]) => es.map((e) => ({ name: e.name, type: termToRaw(e.type) }));
  return {
    kind: "record",
    name: r.name,
    arity: r.levelParams.length,
    universe: r.universe,
    formation: termToRaw(pis(r.params.map((p) => p.type), { tag: "Type", level: r.universe })),
    params: entries(r.params),
    fields: entries(r.fields),
  };
}

/**
 * `t` moved from a context that has only the variables `keep` marks true to
 * the whole context (index 0 of `keep` is the innermost): the inverse of
 * load.ts `strengthen`.
 */
function widen(t: Term, keep: readonly boolean[]): Term {
  const to: number[] = [];
  keep.forEach((k, i) => {
    if (k) to.push(i);
  });
  const go = (u: Term, under: number): Term => {
    if (u.tag === "Var") {
      if (u.index < under) return u;
      const j = to[u.index - under];
      return j === undefined ? u : { tag: "Var", index: j + under };
    }
    return mapSubterms(u, (x, k) => go(x, under + k));
  };
  return go(t, 0);
}

/** The equation of a face `i = ε` or `i = j` over `nd` dimensions, by positions; `null` for any other text. */
function faceEq(cof: Term, nd: number): FaceEq | null {
  if (cof.tag !== "CofEq") return null;
  const atom = (t: Term): { dim: number } | { end: 0 | 1 } | null =>
    t.tag === "I0" ? { end: 0 } : t.tag === "I1" ? { end: 1 } : t.tag === "Var" && t.index < nd ? { dim: nd - 1 - t.index } : null;
  const a = atom(cof.left);
  const b = atom(cof.right);
  if (a === null || b === null) return null;
  if ("dim" in a && "dim" in b) return a.dim === b.dim ? null : { tag: "diag", lo: Math.min(a.dim, b.dim), hi: Math.max(a.dim, b.dim) };
  if ("dim" in a && "end" in b) return { tag: "end", dim: a.dim, end: b.end };
  if ("end" in a && "dim" in b) return { tag: "end", dim: b.dim, end: a.end };
  return null;
}

/** What AnTT derived and this kernel does not write as terms: per sort its eliminator type, per constructor its computation rule. */
export interface Derived {
  elim(sort: number): RawNode;
  iota(con: number): { lhs: RawNode; rhs: RawNode };
}

/**
 * A data declaration's message from the kernel's layout (globals.ts
 * FieldDecl: a field sees the parameters and the earlier EXTERNAL fields)
 * in AnTT's, where a field sees all earlier fields. `null` for a face that
 * is no equation of §3, which AnTT's message cannot hold.
 */
export function dataMessage(d: DataDecl, derived: Derived): Message | null {
  const np = d.params.length;
  const own: Level[] = d.levelParams.map((_, k) => levelParam(k));
  const paramTypes = d.params.map((p) => p.type);
  const sorts = d.sorts.map((s, k) => ({
    name: s.name,
    indices: s.indices.length,
    formation: termToRaw(pis([...paramTypes, ...s.indices.map((i) => i.type)], { tag: "Type", level: d.universe })),
    elim: derived.elim(k),
  }));
  const cons = [];
  for (const [ci, c] of d.cons.entries()) {
    const nf = c.fields.length;
    const nd = c.dims.length;
    const sortName = d.sorts[c.sort]!.name;
    const isExt = c.fields.map((f) => f.tag === "ext");
    const outer = (j: number): boolean[] => [...isExt.slice(0, j).reverse(), ...Array.from({ length: np }, () => true)];
    const fieldTypes = c.fields.map((f, j): Term => {
      if (f.tag === "ext") return widen(f.type, outer(j));
      const under = (k: number): boolean[] => [...Array.from({ length: k }, () => true), ...outer(j)];
      const arity = f.doms.length;
      const inst = app({ tag: "DataTy", sort: d.sorts[f.sort]!.name, levels: own }, [
        ...Array.from({ length: np }, (_, k) => v(j + arity + np - 1 - k)),
        ...f.indices.map((e) => widen(e, under(arity))),
      ]);
      return pis(f.doms.map((dom, k) => widen(dom.type, under(k))), inst);
    });
    const target = app({ tag: "DataTy", sort: sortName, levels: own }, [
      ...Array.from({ length: np }, (_, k) => v(nf + np - 1 - k)),
      ...c.indices.map((e) => widen(e, outer(nf))),
    ]);
    const faces: { eq: FaceEq; cof: Term; body: Term }[] = [];
    for (const f of c.faces) {
      const eq = faceEq(f.cof, nd);
      if (eq === null) return null;
      const cof: Term =
        eq.tag === "end"
          ? { tag: "CofEq", left: v(nd - 1 - eq.dim), right: { tag: eq.end === 0 ? "I0" : "I1" } }
          : { tag: "CofEq", left: v(nd - 1 - eq.lo), right: v(nd - 1 - eq.hi) };
      faces.push({ eq, cof, body: f.body });
    }
    const end: Term = nd === 0 ? target : { tag: "Ext", names: [...c.dims], family: shift(target, nd), faces: faces.map((f) => ({ cof: f.cof, body: f.body })) };
    const tm: Term =
      nd === 0
        ? { tag: "Con", sort: sortName, con: c.name, args: Array.from({ length: nf }, (_, j) => v(nf - 1 - j)) }
        : c.dims.reduceRight<Term>(
            (body) => ({ tag: "ExtLam", name: "i", body }),
            app({ tag: "PCon", sort: sortName, con: c.name, levels: own }, Array.from({ length: np + nf + nd }, (_, k) => v(np + nf + nd - 1 - k))),
          );
    const iota = derived.iota(ci);
    cons.push({
      name: c.name,
      sort: c.sort,
      dims: nd,
      ctorTy: termToRaw(pis([...paramTypes, ...fieldTypes], end)),
      ctorTm: termToRaw(lams(np + nf, tm)),
      faces: faces.map((f) => ({ eq: f.eq, term: termToRaw(f.body) })),
      iotaLhs: iota.lhs,
      iotaRhs: iota.rhs,
    });
  }
  return { kind: "data", arity: d.levelParams.length, universe: d.universe, sorts, cons };
}
