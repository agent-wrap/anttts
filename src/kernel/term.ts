/**
 * The kernel's terms (core.md "Raw syntax"; raw-terms.md).
 *
 * All variables share ONE de Bruijn index space: index 0 is the nearest
 * binder. Names on binders are for people only; the kernel never reads them.
 * Items (definitions, data sorts, records) are referenced by their unique
 * names, and a constructor by the sort it builds and its name, as the export
 * format writes them.
 *
 * A variable has one of four classes, which its binder fixes (raw-terms.md
 * §2): a term, a dimension (bound by `λ𝕀`, `⟨i⟩`, `Ext`, a Π over 𝕀), a
 * cofibration (`λ𝔽`, a Π over 𝔽) or a proof (`λ[φ]`, a Π over `[φ]`).
 */

import type { Level } from "./level.ts";

export interface TypedName {
  readonly name: string;
  readonly type: Term;
}

export interface FieldValue {
  readonly name: string;
  readonly value: Term;
}

/** `φ ↦ t`: a component of a system or a face of an extension type. */
export interface Face {
  readonly cof: Term;
  readonly body: Term;
}

export type Term =
  /** x: a variable, by de Bruijn index. */
  | { readonly tag: "Var"; readonly index: number }
  /** Type ℓ. */
  | { readonly tag: "Type"; readonly level: Level }
  /** c{ℓ̄}: a definition (also an axiom, or a sealed constant read as `out_s` of it) at level arguments. */
  | { readonly tag: "Def"; readonly name: string; readonly levels: readonly Level[] }
  /** (x : A) → B. The domain may be 𝕀, 𝔽 or [φ]; then x is a dimension, a cofibration or a proof. */
  | { readonly tag: "Pi"; readonly name: string; readonly dom: Term; readonly cod: Term }
  /** λx. t, over a term variable. */
  | { readonly tag: "Lam"; readonly name: string; readonly body: Term }
  /** t u. The argument may be a term, a dimension, a cofibration or `*`. */
  | { readonly tag: "App"; readonly fn: Term; readonly arg: Term }
  /** let x : A = t in u. */
  | {
      readonly tag: "Let";
      readonly name: string;
      readonly type: Term;
      readonly value: Term;
      readonly body: Term;
    }
  /** the A t: ascription. */
  | { readonly tag: "The"; readonly type: Term; readonly term: Term }
  /** {f₁ : A₁; …}: a structural record type; field k stands under the k earlier ones. */
  | { readonly tag: "RecTy"; readonly fields: readonly TypedName[] }
  /** record {f₁ = t₁; …}. */
  | { readonly tag: "Rec"; readonly fields: readonly FieldValue[] }
  /** t.f. */
  | { readonly tag: "Proj"; readonly term: Term; readonly field: string }
  /** R{ℓ̄}: a declared record's type former, applied to its parameters by App. */
  | { readonly tag: "RecordTy"; readonly name: string; readonly levels: readonly Level[] }
  /** X{ℓ̄}: a data sort's type former, applied to parameters and indices by App. */
  | { readonly tag: "DataTy"; readonly sort: string; readonly levels: readonly Level[] }
  /** c x̄: a point constructor at exactly its fields (no parameters). */
  | {
      readonly tag: "Con";
      readonly sort: string;
      readonly con: string;
      readonly args: readonly Term[];
    }
  /**
   * c{ℓ̄}: a path constructor (a constructor with dimensions, hits.md) as a
   * constant, applied by App to the parameters, the fields and the dimensions.
   */
  | { readonly tag: "PCon"; readonly sort: string; readonly con: string; readonly levels: readonly Level[] }
  /** elim_X{ℓ̄, κ}: applied to parameters, motives, methods, indices, scrutinee. */
  | { readonly tag: "Elim"; readonly sort: string; readonly levels: readonly Level[] }
  /** ?n: a metavariable. The kernel refuses it (MetaInKernel). */
  | { readonly tag: "Meta"; readonly id: number }
  // ---- the interval, cofibrations and proofs (cubical.md) ----
  /** 𝕀: the interval, a binder sort (only a Π's domain). */
  | { readonly tag: "I" }
  /** The dimension 0. */
  | { readonly tag: "I0" }
  /** The dimension 1. */
  | { readonly tag: "I1" }
  /** 𝔽: the sort of cofibrations, a binder sort. */
  | { readonly tag: "F" }
  /** r = s. */
  | { readonly tag: "CofEq"; readonly left: Term; readonly right: Term }
  /** φ ∧ ψ. */
  | { readonly tag: "CofAnd"; readonly left: Term; readonly right: Term }
  /** φ ∨ ψ. */
  | { readonly tag: "CofOr"; readonly left: Term; readonly right: Term }
  /** ⊤. */
  | { readonly tag: "CofTop" }
  /** ⊥. */
  | { readonly tag: "CofBot" }
  /** Υ p: a proposition symbol (sealed.md). */
  | { readonly tag: "CofSym"; readonly name: string }
  /** [φ]: the sort of proofs of φ, a binder sort. */
  | { readonly tag: "PrfTy"; readonly cof: Term }
  /** *: the proof. */
  | { readonly tag: "Prf" }
  /** λ (i : 𝕀). t. */
  | { readonly tag: "ILam"; readonly name: string; readonly body: Term }
  /** λ (α : 𝔽). t. */
  | { readonly tag: "CLam"; readonly name: string; readonly body: Term }
  /** λ [φ]. t: the body stands under one proof variable. */
  | { readonly tag: "LamP"; readonly cof: Term; readonly body: Term }
  /** [φ₁ ↦ t₁ | …]: a system (a split), as a term or as a type. */
  | { readonly tag: "Sys"; readonly faces: readonly Face[] }
  /** Ext (ī). A [φ ↦ u | …]: family and faces under the n dimensions. */
  | { readonly tag: "Ext"; readonly names: readonly string[]; readonly family: Term; readonly faces: readonly Face[] }
  /** ⟨i⟩ t: one layer of an extension abstraction. */
  | { readonly tag: "ExtLam"; readonly name: string; readonly body: Term }
  /** e @ r̄. */
  | { readonly tag: "ExtApp"; readonly term: Term; readonly dims: readonly Term[] }
  /** A [φ ↦ u]: the cubical subtype. */
  | { readonly tag: "SubTy"; readonly type: Term; readonly cof: Term; readonly term: Term }
  /** in_s t. */
  | { readonly tag: "InS"; readonly term: Term }
  /** out_s t. */
  | { readonly tag: "OutS"; readonly term: Term }
  // ---- the Kan operations (cubical.md; kan-data.md) ----
  /** coe r s (z. A) t: the line A stands under one dimension. */
  | { readonly tag: "Coe"; readonly r: Term; readonly s: Term; readonly name: string; readonly line: Term; readonly arg: Term }
  /** fcoe r s (z. X p̄ ē) t: the coercion of a data type's fibre along a line of indices, kept formal. */
  | { readonly tag: "FCoe"; readonly r: Term; readonly s: Term; readonly name: string; readonly line: Term; readonly arg: Term }
  /** tcoe r s (z. X p̄) ⟨ē⟩ t: the coercion through the total space of an indexed family. */
  | {
      readonly tag: "TCoe";
      readonly r: Term;
      readonly s: Term;
      readonly name: string;
      readonly line: Term;
      readonly indices: readonly Term[];
      readonly arg: Term;
    }
  /** hcom r s A [φ ↦ z. u | …] a: each tube's body stands under one dimension. */
  | { readonly tag: "HCom"; readonly r: Term; readonly s: Term; readonly type: Term; readonly tubes: readonly TubeTerm[]; readonly cap: Term }
  // ---- the universe (theory-universe.md; P6, P7) ----
  /** V r A B e: A and e are read only where r = 0. */
  | { readonly tag: "V"; readonly r: Term; readonly a: Term; readonly b: Term; readonly e: Term }
  /** vin r A B e u v: u is read only where r = 0. */
  | { readonly tag: "VIn"; readonly r: Term; readonly a: Term; readonly b: Term; readonly e: Term; readonly u: Term; readonly v: Term }
  /** vproj r A B e t. */
  | { readonly tag: "VProj"; readonly r: Term; readonly a: Term; readonly b: Term; readonly e: Term; readonly arg: Term }
  /** box r s A [φ ↦ (z. B) u | …] a: the tubes of the composite with a side each, and the cap. */
  | { readonly tag: "Box"; readonly r: Term; readonly s: Term; readonly type: Term; readonly sides: readonly BoxSide[]; readonly cap: Term }
  /** cap r s A [φ ↦ z. B | …] t. */
  | { readonly tag: "Cap"; readonly r: Term; readonly s: Term; readonly type: Term; readonly tubes: readonly TubeTerm[]; readonly arg: Term };

/** `φ ↦ (z. B) u`: a side of a box: the composite's tube, and the element under φ. */
export interface BoxSide {
  readonly cof: Term;
  readonly name: string;
  readonly tube: Term;
  readonly side: Term;
}

/** `φ ↦ z. u`: a tube of a composition. */
export interface TubeTerm {
  readonly cof: Term;
  readonly name: string;
  readonly body: Term;
}

export type Tag = Term["tag"];

// Small builders, for tests and for the book.

export const v = (index: number): Term => ({ tag: "Var", index });
export const type = (level: Level): Term => ({ tag: "Type", level });
export const pi = (name: string, dom: Term, cod: Term): Term => ({ tag: "Pi", name, dom, cod });
export const arrow = (dom: Term, cod: Term): Term => pi("_", dom, shift(cod, 1));
export const lam = (name: string, body: Term): Term => ({ tag: "Lam", name, body });
export const app = (fn: Term, ...args: readonly Term[]): Term =>
  args.reduce<Term>((f, arg) => ({ tag: "App", fn: f, arg }), fn);
export const def = (name: string, levels: readonly Level[] = []): Term => ({
  tag: "Def",
  name,
  levels,
});

/** The application spine of a term: its head and its arguments. */
export function spine(t: Term): { head: Term; args: Term[] } {
  const args: Term[] = [];
  let head = t;
  while (head.tag === "App") {
    args.unshift(head.arg);
    head = head.fn;
  }
  return { head, args };
}

/**
 * The same node with each direct subterm `u` replaced by `f(u, k)`, where k
 * is how many binders of the node `u` stands under.
 */
export function mapSubterms(t: Term, f: (u: Term, under: number) => Term): Term {
  const faces = (fs: readonly Face[], k: number): Face[] => fs.map((x) => ({ cof: f(x.cof, k), body: f(x.body, k) }));
  switch (t.tag) {
    case "Pi":
      return { ...t, dom: f(t.dom, 0), cod: f(t.cod, 1) };
    case "Lam":
    case "ILam":
    case "CLam":
    case "ExtLam":
      return { ...t, body: f(t.body, 1) };
    case "LamP":
      return { ...t, cof: f(t.cof, 0), body: f(t.body, 1) };
    case "App":
      return { ...t, fn: f(t.fn, 0), arg: f(t.arg, 0) };
    case "Let":
      return { ...t, type: f(t.type, 0), value: f(t.value, 0), body: f(t.body, 1) };
    case "The":
      return { ...t, type: f(t.type, 0), term: f(t.term, 0) };
    case "RecTy":
      return { ...t, fields: t.fields.map((x, k) => ({ name: x.name, type: f(x.type, k) })) };
    case "Rec":
      return { ...t, fields: t.fields.map((x) => ({ name: x.name, value: f(x.value, 0) })) };
    case "Proj":
    case "InS":
    case "OutS":
      return { ...t, term: f(t.term, 0) };
    case "Con":
      return { ...t, args: t.args.map((a) => f(a, 0)) };
    case "CofEq":
    case "CofAnd":
    case "CofOr":
      return { ...t, left: f(t.left, 0), right: f(t.right, 0) };
    case "PrfTy":
      return { ...t, cof: f(t.cof, 0) };
    case "Sys":
      return { ...t, faces: faces(t.faces, 0) };
    case "Ext":
      return { ...t, family: f(t.family, t.names.length), faces: faces(t.faces, t.names.length) };
    case "ExtApp":
      return { ...t, term: f(t.term, 0), dims: t.dims.map((d) => f(d, 0)) };
    case "SubTy":
      return { ...t, type: f(t.type, 0), cof: f(t.cof, 0), term: f(t.term, 0) };
    case "Coe":
    case "FCoe":
      return { ...t, r: f(t.r, 0), s: f(t.s, 0), line: f(t.line, 1), arg: f(t.arg, 0) };
    case "TCoe":
      return { ...t, r: f(t.r, 0), s: f(t.s, 0), line: f(t.line, 1), indices: t.indices.map((e) => f(e, 0)), arg: f(t.arg, 0) };
    case "HCom":
      return {
        ...t,
        r: f(t.r, 0),
        s: f(t.s, 0),
        type: f(t.type, 0),
        tubes: t.tubes.map((u) => ({ cof: f(u.cof, 0), name: u.name, body: f(u.body, 1) })),
        cap: f(t.cap, 0),
      };
    case "V":
      return { ...t, r: f(t.r, 0), a: f(t.a, 0), b: f(t.b, 0), e: f(t.e, 0) };
    case "VIn":
      return { ...t, r: f(t.r, 0), a: f(t.a, 0), b: f(t.b, 0), e: f(t.e, 0), u: f(t.u, 0), v: f(t.v, 0) };
    case "VProj":
      return { ...t, r: f(t.r, 0), a: f(t.a, 0), b: f(t.b, 0), e: f(t.e, 0), arg: f(t.arg, 0) };
    case "Box":
      return {
        ...t,
        r: f(t.r, 0),
        s: f(t.s, 0),
        type: f(t.type, 0),
        sides: t.sides.map((x) => ({ cof: f(x.cof, 0), name: x.name, tube: f(x.tube, 1), side: f(x.side, 0) })),
        cap: f(t.cap, 0),
      };
    case "Cap":
      return {
        ...t,
        r: f(t.r, 0),
        s: f(t.s, 0),
        type: f(t.type, 0),
        tubes: t.tubes.map((u) => ({ cof: f(u.cof, 0), name: u.name, body: f(u.body, 1) })),
        arg: f(t.arg, 0),
      };
    case "Var":
    case "Type":
    case "Def":
    case "RecordTy":
    case "DataTy":
    case "Elim":
    case "PCon":
    case "Meta":
    case "I":
    case "I0":
    case "I1":
    case "F":
    case "CofTop":
    case "CofBot":
    case "CofSym":
    case "Prf":
      return t;
  }
}

/** The direct subterms of `t`, each with how many of the node's binders it stands under. */
export function subterms(t: Term): (readonly [Term, number])[] {
  const out: (readonly [Term, number])[] = [];
  mapSubterms(t, (u, k) => {
    out.push([u, k]);
    return u;
  });
  return out;
}

/**
 * Adds `by` to every variable at or above `cutoff` (weakening). Used only by
 * the builders above and by readers; the kernel itself never shifts terms,
 * because it evaluates them into values instead.
 */
export function shift(t: Term, by: number, cutoff = 0): Term {
  if (t.tag === "Var") return t.index >= cutoff ? { tag: "Var", index: t.index + by } : t;
  return mapSubterms(t, (u, k) => shift(u, by, cutoff + k));
}
