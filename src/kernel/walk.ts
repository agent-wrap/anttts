/**
 * The walk over raw terms that comes before typing (raw-terms.md): every
 * variable bound and used at a place of its class, every name known, every
 * reference at as many level arguments as its item has, every level in
 * scope and writable, every constructor at exactly its fields, and no
 * metavariable. Text under a face that cannot hold is walked like any other.
 */

import { fail } from "./error.ts";
import { LEVEL_INPUT_MAX, type Level } from "./level.ts";
import type { Globals } from "./globals.ts";
import type { Face, Term } from "./term.ts";

/** The class of a variable, which its binder writes (raw-terms.md §2). */
export type VarClass = "term" | "dim" | "cof" | "proof";

/**
 * The class of text a place asks for (raw-terms.md §2): a term, a type or
 * pretype, a Π's domain, an argument, a dimension, a cofibration.
 */
export type Place = "t" | "K" | "D" | "N" | "r" | "φ";

/** The variables in scope, nearest first. */
type Scope = { readonly cls: VarClass; readonly rest: Scope } | null;

/** Whether `n` is a whole number from 0 to `most`; NaN, ±∞ and fractions are not. */
const wholeUpTo = (n: number, most: number): boolean => Number.isInteger(n) && n >= 0 && n <= most;

/**
 * A level as written: in the saturated normal form of level.ts, with whole
 * numbers only, and small (`Level::INPUT_MAX`). AnTT's `u64` storage and
 * private constructors make anything else unwritable; here a reader hands
 * over plain objects, and level arithmetic and `levelEq` are sound only on
 * normal forms (a constant of -2⁶⁰ is its own successor: Type : Type).
 */
export function walkLevel(l: Level, levelParams: number): void {
  if (!wholeUpTo(l.base, LEVEL_INPUT_MAX)) {
    fail("LevelTooLarge", `a level is written with whole numbers from 0 to ${LEVEL_INPUT_MAX}, not ${l.base}`);
  }
  let last = -1;
  for (const t of l.terms) {
    if (!wholeUpTo(t.param, levelParams - 1)) fail("LevelScope", `level parameter ${t.param} is not in scope`);
    if (t.param <= last) fail("LevelScope", "the parameters of a level are not each written once, in increasing order");
    if (!wholeUpTo(t.offset, l.base)) {
      fail("LevelTooLarge", `an offset of a level is a whole number from 0 to its constant ${l.base}, not ${t.offset}`);
    }
    last = t.param;
  }
}

function walkLevels(levels: readonly Level[], want: number, levelParams: number, what: string): void {
  if (levels.length !== want) {
    fail("LevelArity", `${what} takes ${want} level arguments, not ${levels.length}`);
  }
  for (const l of levels) walkLevel(l, levelParams);
}

/**
 * Walks `t` at `place`, with `depth` variables and `levelParams` level
 * parameters in scope; the `dims` innermost variables are dimensions, the
 * others terms. Every root of an item is walked here.
 */
export function walk(g: Globals, t: Term, depth: number, levelParams: number, place: Place = "t", dims = 0): void {
  let scope: Scope = null;
  for (let k = 0; k < depth; k++) scope = { cls: k < depth - dims ? "term" : "dim", rest: scope };
  walkAt(g, t, scope, levelParams, place);
}

const PLACE_NAMES: Record<Place, string> = {
  t: "a term",
  K: "a type",
  D: "a domain",
  N: "an argument",
  r: "a dimension",
  φ: "a cofibration",
};

function illSorted(place: Place, what: string): never {
  return fail("IllSorted", `${what} stands where ${PLACE_NAMES[place]} is asked for`);
}

/** Whether a term may stand at the place: t, K, D and N all take one. */
const takesTerm = (p: Place): boolean => p === "t" || p === "K" || p === "D" || p === "N";
/** Whether a type or pretype may stand at the place. */
const takesType = (p: Place): boolean => p === "K" || p === "D";

function classOf(scope: Scope, index: number): VarClass | undefined {
  let s = scope;
  for (let k = 0; k < index && s !== null; k++) s = s.rest;
  return s?.cls;
}

function under(scope: Scope, cls: VarClass, n = 1): Scope {
  let s = scope;
  for (let k = 0; k < n; k++) s = { cls, rest: s };
  return s;
}

/** The class of the variable that a Π over the domain text `dom` binds. */
function binderClass(dom: Term): VarClass {
  switch (dom.tag) {
    case "I":
      return "dim";
    case "F":
      return "cof";
    case "PrfTy":
      return "proof";
    default:
      return "term";
  }
}

function walkAt(g: Globals, t: Term, scope: Scope, levelParams: number, place: Place): void {
  const go = (u: Term, s: Scope, p: Place): void => walkAt(g, u, s, levelParams, p);
  const faces = (fs: readonly Face[], s: Scope, p: Place): void => {
    for (const f of fs) {
      go(f.cof, s, "φ");
      go(f.body, s, p);
    }
  };
  const asTerm = (what: string): void => {
    if (!takesTerm(place)) illSorted(place, what);
  };
  switch (t.tag) {
    case "Var": {
      const cls = Number.isInteger(t.index) && t.index >= 0 ? classOf(scope, t.index) : undefined;
      if (cls === undefined) return fail("UnboundVariable", `variable ${t.index} is not bound`);
      const fits =
        cls === "term" ? takesTerm(place)
        : cls === "dim" ? place === "r" || place === "N"
        : cls === "cof" ? place === "φ" || place === "N"
        : false;
      if (!fits) illSorted(place, `a ${cls} variable`);
      return;
    }
    case "Type":
      asTerm("a universe");
      return walkLevel(t.level, levelParams);
    case "Def": {
      // a symbol's bare name is refused as such wherever it stands (raw-terms.md §6)
      if (g.symbol(t.name) !== undefined) return fail("ExpectedCofibration", `${t.name} is a proposition symbol; write Υ ${t.name}`);
      asTerm("a reference");
      const d = g.def(t.name);
      if (d === undefined) return fail("UnknownDefinition", `no definition ${t.name}`);
      return walkLevels(t.levels, d.levelParams.length, levelParams, t.name);
    }
    case "RecordTy": {
      asTerm("a record type");
      const r = g.record(t.name);
      if (r === undefined) return fail("UnknownDefinition", `no record ${t.name}`);
      return walkLevels(t.levels, r.levelParams.length, levelParams, t.name);
    }
    case "DataTy": {
      asTerm("a data type");
      const s = g.sort(t.sort);
      if (s === undefined) return fail("UnknownData", `no sort ${t.sort}`);
      return walkLevels(t.levels, s.data.levelParams.length, levelParams, t.sort);
    }
    case "Elim": {
      asTerm("an eliminator");
      const s = g.sort(t.sort);
      if (s === undefined) return fail("UnknownData", `no sort ${t.sort}`);
      return walkLevels(t.levels, s.data.levelParams.length + 1, levelParams, `elim ${t.sort}`);
    }
    case "Con": {
      asTerm("a constructor");
      const c = g.con(t.sort, t.con);
      if (c === undefined) return fail("UnknownData", `no constructor ${t.sort}.${t.con}`);
      if (c.decl.dims.length !== 0) {
        return fail("ConstructorArity", `${t.con} has dimensions: it is the constant ${t.con}{ℓ̄} applied to the parameters, the fields and the dimensions`);
      }
      if (t.args.length !== c.decl.fields.length) {
        fail("ConstructorArity", `${t.con} takes ${c.decl.fields.length} fields, not ${t.args.length}`);
      }
      for (const a of t.args) go(a, scope, "t");
      return;
    }
    case "PCon": {
      asTerm("a path constructor");
      const c = g.con(t.sort, t.con);
      if (c === undefined) return fail("UnknownData", `no constructor ${t.sort}.${t.con}`);
      if (c.decl.dims.length === 0) {
        return fail("ConstructorArity", `${t.con} has no dimensions: it is applied to exactly its fields`);
      }
      return walkLevels(t.levels, c.data.levelParams.length, levelParams, t.con);
    }
    case "Pi": {
      // A Π is a pretype when its domain is 𝕀, 𝔽 or [φ], or a side is a pretype;
      // only a place for a type sees the difference.
      if (takesType(place)) {
        go(t.dom, scope, "D");
        return go(t.cod, under(scope, binderClass(t.dom)), "K");
      }
      asTerm("a function type");
      go(t.dom, scope, "t");
      return go(t.cod, under(scope, "term"), "t");
    }
    case "Lam":
      asTerm("a λ");
      return go(t.body, under(scope, "term"), "t");
    case "ILam":
      asTerm("a λ over 𝕀");
      return go(t.body, under(scope, "dim"), "t");
    case "CLam":
      asTerm("a λ over 𝔽");
      return go(t.body, under(scope, "cof"), "t");
    case "LamP":
      asTerm("a λ over a proof");
      go(t.cof, scope, "φ");
      return go(t.body, under(scope, "proof"), "t");
    case "App":
      asTerm("an application");
      go(t.fn, scope, "t");
      return go(t.arg, scope, "N");
    case "Let": {
      asTerm("a let");
      go(t.type, scope, "K");
      go(t.value, scope, "t");
      return go(t.body, under(scope, "term"), takesType(place) ? "K" : "t");
    }
    case "The":
      asTerm("an ascription");
      go(t.type, scope, "K");
      return go(t.term, scope, "t");
    case "RecTy": {
      asTerm("a record type");
      let s = scope;
      for (const f of t.fields) {
        go(f.type, s, "t");
        s = under(s, "term");
      }
      return;
    }
    case "Rec":
      asTerm("a record");
      for (const f of t.fields) go(f.value, scope, "t");
      return;
    case "Proj":
    case "InS":
    case "OutS":
      asTerm(t.tag === "Proj" ? "a projection" : t.tag === "InS" ? "in_s" : "out_s");
      return go(t.term, scope, "t");
    case "Meta":
      return fail("MetaInKernel", `the hole ?${t.id} reached the kernel`);
    case "I":
    case "F":
      if (place !== "D") illSorted(place, t.tag === "I" ? "𝕀" : "𝔽");
      return;
    case "PrfTy":
      if (place !== "D") illSorted(place, "a proof sort [φ]");
      return go(t.cof, scope, "φ");
    case "I0":
    case "I1":
      if (place !== "r" && place !== "N") illSorted(place, "a dimension");
      return;
    case "CofEq":
    case "CofAnd":
    case "CofOr": {
      if (place !== "φ" && place !== "N") illSorted(place, "a cofibration");
      const side: Place = t.tag === "CofEq" ? "r" : "φ";
      go(t.left, scope, side);
      return go(t.right, scope, side);
    }
    case "CofTop":
    case "CofBot":
      if (place !== "φ" && place !== "N") illSorted(place, "a cofibration");
      return;
    case "CofSym":
      if (place !== "φ" && place !== "N") illSorted(place, "a cofibration");
      if (g.symbol(t.name) !== undefined) return;
      if (g.taken(t.name)) return fail("ExpectedCofibration", `${t.name} is no proposition symbol`);
      return fail("UnknownDefinition", `no proposition symbol ${t.name}`);
    case "Prf":
      if (place !== "N") illSorted(place, "the proof *");
      return;
    case "Sys":
      if (!takesTerm(place)) illSorted(place, "a system");
      return faces(t.faces, scope, takesType(place) ? "K" : "t");
    case "SubTy":
      if (!takesType(place)) illSorted(place, "a subtype");
      go(t.type, scope, "K");
      go(t.cof, scope, "φ");
      return go(t.term, scope, "t");
    case "Ext": {
      asTerm("an extension type");
      if (t.names.length === 0) return fail("IllSorted", "an extension type binds at least one dimension");
      const s = under(scope, "dim", t.names.length);
      go(t.family, s, "t");
      return faces(t.faces, s, "t");
    }
    case "ExtLam":
      asTerm("an extension abstraction");
      return go(t.body, under(scope, "dim"), "t");
    case "ExtApp":
      asTerm("an extension application");
      if (t.dims.length === 0) return fail("IllSorted", "an extension application takes at least one dimension");
      go(t.term, scope, "t");
      for (const r of t.dims) go(r, scope, "r");
      return;
    case "Coe":
    case "FCoe":
      asTerm(t.tag === "Coe" ? "a coe" : "an fcoe");
      go(t.r, scope, "r");
      go(t.s, scope, "r");
      go(t.line, under(scope, "dim"), "t");
      return go(t.arg, scope, "t");
    case "TCoe": {
      asTerm("a tcoe");
      go(t.r, scope, "r");
      go(t.s, scope, "r");
      // the line is a sort applied to its parameters (raw-terms.md §3, the place S)
      const inner = under(scope, "dim");
      let head: Term = t.line;
      while (head.tag === "App") {
        go(head.arg, inner, "t");
        head = head.fn;
      }
      if (head.tag !== "DataTy") illSorted("t", "the line of a tcoe, which is no sort applied to parameters,");
      go(head, inner, "t");
      for (const e of t.indices) go(e, scope, "t");
      return go(t.arg, scope, "t");
    }
    case "HCom":
      asTerm("an hcom");
      go(t.r, scope, "r");
      go(t.s, scope, "r");
      go(t.type, scope, "t");
      for (const u of t.tubes) {
        go(u.cof, scope, "φ");
        go(u.body, under(scope, "dim"), "t");
      }
      return go(t.cap, scope, "t");
    case "V":
    case "VIn":
    case "VProj":
      asTerm(t.tag === "V" ? "a V type" : t.tag === "VIn" ? "a vin" : "a vproj");
      go(t.r, scope, "r");
      go(t.a, scope, "t");
      go(t.b, scope, "t");
      go(t.e, scope, "t");
      if (t.tag === "VIn") {
        go(t.u, scope, "t");
        go(t.v, scope, "t");
      }
      if (t.tag === "VProj") go(t.arg, scope, "t");
      return;
    case "Box":
      asTerm("a box");
      go(t.r, scope, "r");
      go(t.s, scope, "r");
      go(t.type, scope, "t");
      for (const x of t.sides) {
        go(x.cof, scope, "φ");
        go(x.tube, under(scope, "dim"), "t");
        go(x.side, scope, "t");
      }
      return go(t.cap, scope, "t");
    case "Cap":
      asTerm("a cap");
      go(t.r, scope, "r");
      go(t.s, scope, "r");
      go(t.type, scope, "t");
      for (const u of t.tubes) {
        go(u.cof, scope, "φ");
        go(u.body, under(scope, "dim"), "t");
      }
      return go(t.arg, scope, "t");
  }
}
