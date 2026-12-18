/**
 * Values for normalization by evaluation (judge.md: "NbE with closures").
 *
 * A value is a term evaluated in an environment. Under a binder there is a
 * closure, not a substituted term. Variables in values are de Bruijn LEVELS
 * and carry their types, so that conversion can be typed.
 *
 * Values are computed relative to the current BRANCH (cof.ts): the
 * conjunction of cofibrations that the judgment stands under. A value that
 * cannot compute in a branch is kept stuck (a split, or a neutral with an
 * `@` or `out_s` frame), and `whnf` tries it again in the branch where it
 * is used, which may be stronger.
 */

import type { Branch } from "./cof.ts";
import type { Level } from "./level.ts";
import type { Term } from "./term.ts";

/** What a term is evaluated under: the values of its variables, and its level arguments. */
export interface Scope {
  /** env[env.length - 1 - i] is the value of index i. */
  readonly env: readonly Val[];
  /** The level arguments; `null` when the level parameters stand for themselves. */
  readonly levels: readonly Level[] | null;
}

/** A function from values to values: a term under one more variable, or a function of the kernel's own. */
export type Clo =
  | { readonly tag: "Term"; readonly scope: Scope; readonly body: Term }
  | { readonly tag: "Fn"; readonly fn: (x: Val) => Val };

/**
 * A value that is computed only where it is used: in the branch of the use,
 * which entails the face it was checked under. Not kept, because another use
 * may stand in another branch.
 */
export type Later = () => Val;

/** Where the current branch is kept (the table of items keeps it). */
export interface BranchHolder {
  branch: Branch;
}

/**
 * A value that is computed when it is first needed, and then kept. It is
 * computed in the branch in which it was made, so that what is kept holds in
 * every branch that uses it (each of them entails that one).
 */
export class Lazy {
  private state: { done: true; value: Val } | { done: false; thunk: () => Val };
  private readonly holder: BranchHolder;
  private readonly branch: Branch;
  constructor(holder: BranchHolder, thunk: () => Val) {
    this.state = { done: false, thunk };
    this.holder = holder;
    this.branch = holder.branch;
  }
  get(): Val {
    if (!this.state.done) {
      const saved = this.holder.branch;
      this.holder.branch = this.branch;
      try {
        this.state = { done: true, value: this.state.thunk() };
      } finally {
        this.holder.branch = saved;
      }
    }
    return this.state.value;
  }
}

/** The constants that take arguments one at a time and compute when they have all of them. */
export type FormerKind = "data" | "record" | "elim";

/** A function of one dimension (a line), with the name its binder is written with. */
export interface Line {
  readonly name: string;
  readonly at: (z: Val) => Val;
}

/** `φ ↦ y. u`: a tube of a composition. The body is computed only in a branch that entails φ. */
export interface Tube {
  readonly cof: Val;
  readonly name: string;
  readonly body: (y: Val) => Val;
}

/**
 * The branch in which a Kan operation was last found not to compute. It is
 * tried again only in another branch (cubical.md: the operations are
 * unstable, so a stronger branch may let them compute).
 */
export interface KanMemo {
  /** `null` when the operation was made with the Kan types kept open, so it was not really tried. */
  branch: Branch | null;
}

export type Head =
  /** A variable, by de Bruijn level, with its type. */
  | { readonly tag: "Var"; readonly level: number; readonly type: Val }
  /** A definition with no body: an axiom, or a sealed constant 𝐟 (sealed.md). */
  | { readonly tag: "Const"; readonly name: string; readonly levels: readonly Level[] }
  // The Kan operations that do not compute (kan.ts). An `hcom` at a data
  // type that is not plain, and an `fcoe`, are values of their own (kan-data.md
  // G2): eliminators and `tcoe` compute on them.
  /** coe r s (z. A) t, with A neutral at z, or a data type that t does not let compute. */
  | { readonly tag: "Coe"; readonly r: Val; readonly s: Val; readonly line: Line; readonly arg: Val; readonly memo: KanMemo }
  /** hcom r s A [tubes] a. */
  | {
      readonly tag: "HCom";
      readonly r: Val;
      readonly s: Val;
      readonly type: Val;
      readonly tubes: readonly Tube[];
      readonly cap: Val;
      readonly memo: KanMemo;
    }
  /** fcoe r s (z. X p̄ ē) t. */
  | { readonly tag: "FCoe"; readonly r: Val; readonly s: Val; readonly line: Line; readonly arg: Val; readonly memo: KanMemo }
  /** tcoe r s (z. X p̄) ⟨ē⟩ t, with t neutral. */
  | {
      readonly tag: "TCoe";
      readonly r: Val;
      readonly s: Val;
      readonly line: Line;
      readonly indices: readonly Val[];
      readonly arg: Val;
      readonly memo: KanMemo;
    };

export type KanHead = Head & { readonly tag: "Coe" | "HCom" | "FCoe" | "TCoe" };

export const isKanHead = (h: Head): h is KanHead => h.tag !== "Var" && h.tag !== "Const";

/** The extension type value, for an `@` frame. */
export type ExtVal = Val & { readonly tag: "ExtTy" };
/** The subtype value, for an `out_s` frame. */
export type SubVal = Val & { readonly tag: "SubTy" };

export type Frame =
  | { readonly tag: "App"; readonly arg: Val }
  | { readonly tag: "Proj"; readonly field: string }
  /** An eliminator stuck on this value: its arguments before the scrutinee. */
  | {
      readonly tag: "Elim";
      readonly sort: string;
      readonly levels: readonly Level[];
      readonly args: readonly Val[];
    }
  /**
   * `@ r̄`, with the type of what it is applied to when that was found:
   * where one of its faces holds at r̄, the frame computes to that face.
   */
  | { readonly tag: "ExtApp"; readonly dims: readonly Val[]; readonly ext: ExtVal | null }
  /** `out_s`, with the subtype of what it is applied to when that was found. */
  | { readonly tag: "OutS"; readonly sub: SubVal | null }
  /** vproj r A B e on what is stuck: it computes where r is an end. */
  | { readonly tag: "VProj"; readonly r: Val; readonly a: Later; readonly b: Val; readonly e: Later }
  /** cap r s A [φ ↦ z. B] on what is stuck: it computes where r = s or a face holds. */
  | { readonly tag: "Cap"; readonly r: Val; readonly s: Val; readonly type: Val; readonly tubes: readonly Tube[] };

/** What sort of variable a λ binds. */
export type LamSort =
  | { readonly tag: "Term" }
  | { readonly tag: "I" }
  | { readonly tag: "F" }
  | { readonly tag: "Prf"; readonly cof: Val };

export const TERM: LamSort = { tag: "Term" };

/** A component of a split value: its cofibration and the component, computed where it is chosen. */
export interface SplitFace {
  readonly cof: Val;
  readonly body: Later;
}

export type Val =
  | { readonly tag: "Type"; readonly level: Level }
  | { readonly tag: "Pi"; readonly name: string; readonly dom: Val; readonly cod: Clo }
  | { readonly tag: "Lam"; readonly name: string; readonly sort: LamSort; readonly body: Clo }
  /** A structural record type: field k is `types[k]` under `scope` and the k earlier fields. */
  | {
      readonly tag: "RecTy";
      readonly names: readonly string[];
      readonly scope: Scope;
      readonly types: readonly Term[];
    }
  | { readonly tag: "Rec"; readonly fields: readonly (readonly [string, Val])[] }
  /**
   * A data sort, a declared record or an eliminator, applied to some of its
   * arguments. A data or record former with all of them is a type; an
   * eliminator with all of them computes.
   */
  | {
      readonly tag: "Former";
      readonly kind: FormerKind;
      readonly name: string;
      readonly levels: readonly Level[];
      readonly args: readonly Val[];
    }
  /**
   * A constructor at its fields. A point constructor stores no parameters. A
   * path constructor at dimensions where no face holds also keeps `path`.
   */
  | {
      readonly tag: "Con";
      readonly sort: string;
      readonly con: string;
      readonly args: readonly Val[];
      readonly path?: PathPoint;
    }
  /** A neutral value: a head that cannot compute, with eliminations on it. */
  | { readonly tag: "Neu"; readonly head: Head; readonly spine: readonly Frame[] }
  /**
   * A definition applied to a spine, not yet unfolded (controlled δ, Δ1.2).
   * Conversion first compares the name and the spine, and unfolds only if
   * that fails.
   */
  | {
      readonly tag: "Glued";
      readonly name: string;
      readonly levels: readonly Level[];
      readonly spine: readonly Frame[];
      readonly unfolded: Lazy;
    }
  /** A value that is not computed yet. */
  | { readonly tag: "Thunk"; readonly lazy: Lazy }
  // ---- the cubical values ----
  /** The sorts 𝕀 and 𝔽. */
  | { readonly tag: "I" }
  | { readonly tag: "F" }
  /** The dimensions 0 and 1 (a dimension variable is a neutral variable of type 𝕀). */
  | { readonly tag: "I0" }
  | { readonly tag: "I1" }
  /** Cofibrations, kept as written (a cofibration variable is a neutral variable of type 𝔽). */
  | { readonly tag: "CofEq"; readonly left: Val; readonly right: Val }
  | { readonly tag: "CofAnd"; readonly left: Val; readonly right: Val }
  | { readonly tag: "CofOr"; readonly left: Val; readonly right: Val }
  | { readonly tag: "CofTop" }
  | { readonly tag: "CofBot" }
  | { readonly tag: "CofSym"; readonly name: string }
  /** [φ] and its one proof. */
  | { readonly tag: "PrfTy"; readonly cof: Val }
  | { readonly tag: "Prf" }
  /** A split that no face of which holds in the branch where it was made. */
  | { readonly tag: "Split"; readonly faces: readonly SplitFace[] }
  /** Ext (ī). A [faces]: the family and the faces at n dimensions. */
  | {
      readonly tag: "ExtTy";
      readonly names: readonly string[];
      readonly family: (dims: readonly Val[]) => Val;
      readonly faces: (dims: readonly Val[]) => SplitFace[];
    }
  /** ⟨i⟩ t. */
  | { readonly tag: "ELam"; readonly name: string; readonly body: Clo }
  /** A [φ ↦ u]: u is computed only where φ holds. */
  | { readonly tag: "SubTy"; readonly type: Val; readonly cof: Val; readonly bdry: Later }
  /** in_s t. */
  | { readonly tag: "InS"; readonly term: Val }
  // ---- the universe (theory-universe.md) ----
  /** V r A B e at a dimension r that is no end in the branch where it was made: A and e are computed only where r = 0. */
  | { readonly tag: "VTy"; readonly r: Val; readonly a: Later; readonly b: Val; readonly e: Later }
  /** vin r u v at the V type it carries (A, B, e); u is computed only where r = 0. */
  | {
      readonly tag: "VIn";
      readonly r: Val;
      readonly a: Later;
      readonly b: Val;
      readonly e: Later;
      readonly u: Later;
      readonly v: Val;
    }
  /** box r s A [φ ↦ (z. B) u] a, an element of the composite hcom r s (Type) [φ ↦ z. B] A. */
  | {
      readonly tag: "Box";
      readonly r: Val;
      readonly s: Val;
      readonly type: Val;
      readonly sides: readonly BoxSideVal[];
      readonly cap: Val;
    };

/** A side of a box: the composite's tube, and the element under its face. */
export interface BoxSideVal {
  readonly cof: Val;
  readonly name: string;
  readonly tube: (z: Val) => Val;
  readonly side: Later;
}

/**
 * What a path constructor's value keeps besides its fields: its level
 * arguments, parameters and dimensions, and its faces there, which are tried
 * again in each branch where the value is used.
 */
export interface PathPoint {
  readonly levels: readonly Level[];
  readonly params: readonly Val[];
  readonly dims: readonly Val[];
  readonly faces: readonly SplitFace[];
}

export const fn = (f: (x: Val) => Val): Clo => ({ tag: "Fn", fn: f });

export const PRF: Val = { tag: "Prf" };
export const INTERVAL: Val = { tag: "I" };

export function variable(level: number, type: Val): Val {
  return { tag: "Neu", head: { tag: "Var", level, type }, spine: [] };
}
