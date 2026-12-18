/** The parsed, still named, syntax of a core text (antt-text ast.rs). Offsets are into the source. */

import type { Span } from "./lexer.ts";

export type RawLevel =
  | { readonly r: "Num"; readonly n: number; readonly span: Span }
  | { readonly r: "Var"; readonly name: string; readonly span: Span }
  | { readonly r: "Plus"; readonly level: RawLevel; readonly n: number; readonly span: Span }
  | { readonly r: "Max"; readonly left: RawLevel; readonly right: RawLevel; readonly span: Span };

export type BinderSort = "Term" | "Interval" | "Cof";

export interface Face<T> {
  readonly cof: Raw;
  readonly body: T;
}

export type Raw = { readonly span: Span } & (
  | { readonly r: "Var"; readonly name: string; readonly past: number }
  | { readonly r: "Inst"; readonly name: string; readonly past: number; readonly levels: readonly RawLevel[] }
  | { readonly r: "Type"; readonly level: RawLevel }
  | { readonly r: "Pi"; readonly name: string; readonly dom: Raw; readonly cod: Raw }
  /** `(x y : A) → B`: one domain for several binders, read again (weakened) for each. */
  | { readonly r: "Pis"; readonly names: readonly string[]; readonly dom: Raw; readonly cod: Raw }
  | { readonly r: "Lam"; readonly sort: BinderSort; readonly name: string; readonly body: Raw }
  | { readonly r: "App"; readonly fn: Raw; readonly arg: Raw }
  | { readonly r: "Let"; readonly name: string; readonly type: Raw; readonly value: Raw; readonly body: Raw }
  | { readonly r: "The"; readonly type: Raw; readonly term: Raw }
  | { readonly r: "RecTy"; readonly fields: readonly (readonly [string, Raw])[] }
  /** `(a : A) × B`: fields 0, 1, …; the names are the binders later components may use. */
  | { readonly r: "Sigma"; readonly comps: readonly (readonly [string, Raw])[] }
  | { readonly r: "Rec"; readonly fields: readonly (readonly [string, Raw])[] }
  | { readonly r: "Proj"; readonly term: Raw; readonly field: string; readonly levels: readonly RawLevel[] }
  | { readonly r: "Paren"; readonly term: Raw }
  | { readonly r: "Hole" }
  | { readonly r: "Lit"; readonly text: string }
  | { readonly r: "Elim"; readonly sort: string; readonly levels: readonly RawLevel[] }
  // the cubical forms
  | { readonly r: "I" }
  | { readonly r: "I0" }
  | { readonly r: "I1" }
  | { readonly r: "CofTy" }
  | { readonly r: "CofEq"; readonly left: Raw; readonly right: Raw }
  | { readonly r: "CofAnd"; readonly left: Raw; readonly right: Raw }
  | { readonly r: "CofOr"; readonly left: Raw; readonly right: Raw }
  | { readonly r: "CofTop" }
  | { readonly r: "CofBot" }
  | { readonly r: "CofSym"; readonly name: string; readonly nameSpan: Span }
  | { readonly r: "PrfTy"; readonly cof: Raw }
  | { readonly r: "Star" }
  | { readonly r: "LamP"; readonly cof: Raw; readonly body: Raw }
  | { readonly r: "Ext"; readonly names: readonly string[]; readonly family: Raw; readonly faces: readonly Face<Raw>[] }
  | { readonly r: "PathP"; readonly name: string; readonly family: Raw; readonly left: Raw; readonly right: Raw }
  | { readonly r: "PLam"; readonly name: string; readonly body: Raw }
  | { readonly r: "ExtApp"; readonly term: Raw; readonly dims: readonly Raw[] }
  | { readonly r: "SubTy"; readonly type: Raw; readonly cof: Raw; readonly term: Raw }
  | { readonly r: "InS"; readonly term: Raw }
  | { readonly r: "OutS"; readonly term: Raw }
  | { readonly r: "Sys"; readonly faces: readonly Face<Raw>[] }
  | { readonly r: "Coe"; readonly from: Raw; readonly to: Raw; readonly name: string; readonly line: Raw; readonly term: Raw }
  | { readonly r: "FCoe"; readonly from: Raw; readonly to: Raw; readonly name: string; readonly line: Raw; readonly term: Raw }
  | {
      readonly r: "TCoe";
      readonly from: Raw;
      readonly to: Raw;
      readonly name: string;
      readonly line: Raw;
      readonly indices: readonly Raw[];
      readonly term: Raw;
    }
  | {
      readonly r: "HCom";
      readonly from: Raw;
      readonly to: Raw;
      readonly type: Raw;
      readonly tubes: readonly Face<{ readonly name: string; readonly body: Raw }>[];
      readonly cap: Raw;
    }
  | { readonly r: "V"; readonly parts: readonly Raw[] }
  | { readonly r: "VIn"; readonly parts: readonly Raw[] }
  | { readonly r: "VProj"; readonly parts: readonly Raw[] }
  | {
      readonly r: "Box";
      readonly from: Raw;
      readonly to: Raw;
      readonly type: Raw;
      readonly sides: readonly Face<{ readonly name: string; readonly tube: Raw; readonly side: Raw }>[];
      readonly cap: Raw;
    }
  | {
      readonly r: "Cap";
      readonly from: Raw;
      readonly to: Raw;
      readonly type: Raw;
      readonly tubes: readonly Face<{ readonly name: string; readonly body: Raw }>[];
      readonly term: Raw;
    }
);

export interface Named {
  readonly name: string;
  readonly span: Span;
}

/** `data …` or `record …` as parsed. */
export interface DataClause {
  readonly names: readonly Named[];
  readonly levelParams: readonly string[];
  readonly params: readonly (readonly [string, Raw])[];
  /** One declared type shared by every sort, or one per sort. */
  readonly sortTypes: readonly Raw[];
  /** Constructors (or a record's fields): name, its place, type. */
  readonly cons: readonly (readonly [string, Span, Raw])[];
  readonly span: Span;
}

export type Clause =
  | { readonly c: "Data"; readonly data: DataClause }
  | { readonly c: "Record"; readonly data: DataClause }
  | { readonly c: "Sig"; readonly name: string; readonly levelParams: readonly string[]; readonly type: Raw; readonly span: Span }
  | { readonly c: "Def"; readonly name: string; readonly body: Raw; readonly span: Span }
  | { readonly c: "Axiom"; readonly name: string; readonly nameSpan: Span; readonly levelParams: readonly string[]; readonly type: Raw }
  | { readonly c: "Sealed"; readonly name: string; readonly nameSpan: Span; readonly levelParams: readonly string[]; readonly type: Raw }
  | { readonly c: "Symbol"; readonly name: string; readonly nameSpan: Span; readonly bound: Raw | null };
