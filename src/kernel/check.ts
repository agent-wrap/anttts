/**
 * Bidirectional type checking (theory.md J1 to J9; core.md; cubical.md;
 * extension-types.md). `infer` gives the type of a term that carries enough
 * information; `check` takes the type from outside for λ, record literals,
 * constructors, systems, `⟨i⟩` and `in_s`. `sortOf` judges what may stand
 * as a type: a Kan type at a level, or a pretype (cubical.md, "The
 * judgmental layer"). Types are values; the context holds the value and the
 * type of each variable. Hypotheses live in the current branch (`g.branch`):
 * a premise under φ runs once per clause of φ, and not at all where φ cannot
 * hold (a dead position).
 */

import { at, fail, KernelError } from "./error.ts";
import { Branch, clauses, cofEquiv, holds } from "./cof.ts";
import { LEVEL_INPUT_MAX, levelConst, levelFitsIn, levelMax, levelSucc, type Level } from "./level.ts";
import { applyAll, defValue, delay, equivApp, evaluate, extFaces, extFamily, inst, proj, whnf } from "./eval.ts";
import { conv, convTy, dimEq } from "./conv.ts";
import {
  conFieldType,
  conIndices,
  dataFormerType,
  dataView,
  elimType,
  pathConType,
  recordFields,
  recordFormerType,
} from "./data.ts";
import type { Globals, Tele } from "./globals.ts";
import { coe, hcom, landType } from "./kan.ts";
import { compositeHead } from "./universe.ts";
import type { Face, Term } from "./term.ts";
import { INTERVAL, PRF, variable, type Line, type Scope, type Val } from "./value.ts";

const I0: Val = { tag: "I0" };
const I1: Val = { tag: "I1" };

export interface Ctx {
  /** How many variables are in scope; a new variable gets this de Bruijn level. */
  readonly depth: number;
  readonly env: readonly Val[];
  readonly types: readonly Val[];
}

export const emptyCtx: Ctx = { depth: 0, env: [], types: [] };

/** The context with one more variable of type `type`, and that variable. */
export function bind(c: Ctx, type: Val): [Ctx, Val] {
  const x = variable(c.depth, type);
  return [{ depth: c.depth + 1, env: [...c.env, x], types: [...c.types, type] }, x];
}

/** The context with one more variable that stands for `value`. */
export function define(c: Ctx, type: Val, value: Val): Ctx {
  return { depth: c.depth + 1, env: [...c.env, value], types: [...c.types, type] };
}

/** Inside a declaration its level parameters stand for themselves (T5.6). */
export const scopeOf = (c: Ctx): Scope => ({ env: c.env, levels: null });

export function evalIn(g: Globals, c: Ctx, t: Term): Val {
  return evaluate(g, scopeOf(c), t);
}

/** Runs `f` once in each clause of φ relative to the current branch; with none, not at all. */
export function under(g: Globals, phi: Val, f: () => void): void {
  for (const cl of clauses(g, g.branch, phi)) g.withBranch(cl.branch, f);
}

/** What may stand as a type: a Kan type, at a level, or a pretype, which has none. */
export type Sort = { readonly tag: "Kan"; readonly level: Level } | { readonly tag: "Pre" };
const PRE: Sort = { tag: "Pre" };

/** `t` is a Kan type; its universe level (J1). */
export function typeLevel(g: Globals, c: Ctx, t: Term): Level {
  if (t.tag === "Sys") {
    const s = systemSort(g, c, t.faces);
    return s.tag === "Kan" ? s.level : fail("ExpectedType", "a system of pretypes is no Kan type");
  }
  const ty = whnf(g, infer(g, c, t));
  if (ty.tag !== "Type") return fail("ExpectedType", "this term is not a type");
  return ty.level;
}

/**
 * `t` is a type or a pretype (the place K of raw-terms.md). A pretype is
 * known by its shape: a Π with a binder sort or a pretype on a side, a
 * subtype, or a system or `let` of pretypes. Everything else is a term whose
 * type is a universe.
 */
export function sortOf(g: Globals, c: Ctx, t: Term): Sort {
  g.tick();
  switch (t.tag) {
    case "Pi":
      return piSort(g, c, t);
    case "SubTy": {
      sortOf(g, c, t.type);
      checkCof(g, c, t.cof);
      // the base is made on the face, where the partial element is checked (cubical.md "Agreement premises")
      under(g, evalIn(g, c, t.cof), () => check(g, c, t.term, evalIn(g, c, t.type)));
      return PRE;
    }
    case "Sys":
      return systemSort(g, c, t.faces);
    case "Let": {
      const a = letType(g, c, t);
      return sortOf(g, define(c, a, delay(g, scopeOf(c), t.value)), t.body);
    }
    case "I":
    case "F":
    case "PrfTy":
      return fail("IllSorted", "𝕀, 𝔽 and [φ] stand only as the domain of a Π");
    default:
      return { tag: "Kan", level: typeLevel(g, c, t) };
  }
}

/** `(x : D) → K`: Kan exactly when both sides are Kan types (cubical.md). */
function piSort(g: Globals, c: Ctx, t: Term & { tag: "Pi" }): Sort {
  const d = t.dom;
  if (d.tag === "I" || d.tag === "F") {
    sortOf(g, bind(c, evalIn(g, c, d))[0], t.cod);
    return PRE;
  }
  if (d.tag === "PrfTy") {
    checkCof(g, c, d.cof);
    const inner = define(c, evalIn(g, c, d), PRF);
    under(g, evalIn(g, c, d.cof), () => void sortOf(g, inner, t.cod));
    return PRE;
  }
  const dom = sortOf(g, c, d);
  const cod = sortOf(g, bind(c, evalIn(g, c, d))[0], t.cod);
  if (dom.tag === "Kan" && cod.tag === "Kan") return { tag: "Kan", level: levelMax(dom.level, cod.level) };
  return PRE;
}

const sameSort = (a: Sort, b: Sort): boolean =>
  a.tag === "Pre" ? b.tag === "Pre" : b.tag === "Kan" && levelFitsIn(a.level, b.level) && levelFitsIn(b.level, a.level);

/** The disjunction of a list of cofibrations. */
const anyOf = (cofs: readonly Val[]): Val =>
  cofs.reduce<Val>((acc, phi) => ({ tag: "CofOr", left: acc, right: phi }), { tag: "CofBot" });

/** The faces of a system: each a cofibration; the context entails their disjunction. */
function systemFaces(g: Globals, c: Ctx, faces: readonly Face[]): Val[] {
  for (const f of faces) checkCof(g, c, f.cof);
  const cofs = faces.map((f) => evalIn(g, c, f.cof));
  if (!holds(g.branch, anyOf(cofs))) fail("CofibrationNotEntailed", "the context does not entail the disjunction of the system's faces");
  return cofs;
}

/** Each pair of components agrees where both faces hold; `what` names the faces' owner in the refusal. */
export function agreement(
  g: Globals,
  c: Ctx,
  faces: readonly Face[],
  cofs: readonly Val[],
  same: (a: Val, b: Val) => boolean,
  what = "two components of a system",
): void {
  faces.forEach((f, k) => {
    for (let l = 0; l < k; l++) {
      const both: Val = { tag: "CofAnd", left: at(cofs, l), right: at(cofs, k) };
      const other = at(faces, l);
      under(g, both, () => {
        if (!same(evalIn(g, c, other.body), evalIn(g, c, f.body))) {
          fail("BoundaryMismatch", `${what} disagree where both faces hold`);
        }
      });
    }
  });
}

/**
 * A system standing as a type (cubical.md): each component has one sort
 * under the clauses of its own face, agrees as a type with each earlier one
 * where both faces hold, and has the sort of the components before it.
 */
function systemSort(g: Globals, c: Ctx, faces: readonly Face[]): Sort {
  const cofs = systemFaces(g, c, faces);
  let sort: Sort | null = null;
  faces.forEach((f, k) => {
    let own: Sort | null = null;
    under(g, at(cofs, k), () => {
      const s = sortOf(g, c, f.body);
      if (own === null) own = s;
      else if (!sameSort(own, s)) fail("ExpectedType", "a component of a system of types has different sorts under its face's clauses");
    });
    for (let l = 0; l < k; l++) {
      const both: Val = { tag: "CofAnd", left: at(cofs, l), right: at(cofs, k) };
      const other = at(faces, l);
      under(g, both, () => {
        if (!convTy(g, c.depth, evalIn(g, c, other.body), evalIn(g, c, f.body))) {
          fail("BoundaryMismatch", "two components of a system of types disagree where both faces hold");
        }
      });
    }
    if (own === null) return;
    if (sort === null) sort = own;
    else if (!sameSort(sort, own)) fail("ExpectedType", "the live components of a system of types have different sorts");
  });
  return sort ?? PRE;
}
/** `r` is a dimension: 0, 1 or a dimension variable. */
export function checkDim(g: Globals, c: Ctx, t: Term): void {
  if (t.tag === "I0" || t.tag === "I1") return;
  if (t.tag === "Var" && whnf(g, at(c.types, c.types.length - 1 - t.index)).tag === "I") return;
  fail("ExpectedDimension", "a dimension is 0, 1 or a dimension variable");
}

/** `φ` is a cofibration. */
export function checkCof(g: Globals, c: Ctx, t: Term): void {
  switch (t.tag) {
    case "CofEq":
      checkDim(g, c, t.left);
      return checkDim(g, c, t.right);
    case "CofAnd":
    case "CofOr":
      checkCof(g, c, t.left);
      return checkCof(g, c, t.right);
    case "CofTop":
    case "CofBot":
    case "CofSym":
      return;
    case "Var":
      if (whnf(g, at(c.types, c.types.length - 1 - t.index)).tag === "F") return;
      break;
  }
  fail("ExpectedCofibration", "a cofibration is built from r = s, ∧, ∨, ⊤, ⊥, Υ p and cofibration variables");
}

export function check(g: Globals, c: Ctx, t: Term, ty: Val): void {
  g.tick();
  switch (t.tag) {
    case "Lam":
    case "ILam":
    case "CLam":
    case "LamP":
      return checkLam(g, c, t, ty);
    case "Let": {
      const a = letType(g, c, t);
      return check(g, define(c, a, delay(g, scopeOf(c), t.value)), t.body, ty);
    }
    case "Rec":
      return checkRecord(g, c, t, ty);
    case "Con":
      return checkCon(g, c, t, ty);
    case "Sys": {
      const cofs = systemFaces(g, c, t.faces);
      t.faces.forEach((f, k) => under(g, at(cofs, k), () => check(g, c, f.body, ty)));
      return agreement(g, c, t.faces, cofs, (a, b) => conv(g, c.depth, ty, a, b));
    }
    case "ExtLam":
      return checkExtLam(g, c, t, ty);
    case "VIn":
      return checkVIn(g, c, t, ty);
    case "Box":
      return checkBox(g, c, t, ty);
    case "InS": {
      const s = whnf(g, ty);
      if (s.tag !== "SubTy") return fail("TypeMismatch", "in_s is checked against a type that is not a subtype");
      check(g, c, t.term, s.type);
      return under(g, s.cof, () => {
        if (!conv(g, c.depth, s.type, evalIn(g, c, t.term), s.bdry())) fail("BoundaryMismatch", "the element does not equal the subtype's boundary under its face");
      });
    }
    default: {
      const got = infer(g, c, t);
      if (!convTy(g, c.depth, got, ty)) fail("TypeMismatch", "the term's type is not the type it is checked against");
    }
  }
}

/** A λ of each sort goes against a Π whose domain has that sort. */
function checkLam(g: Globals, c: Ctx, t: Term & { tag: "Lam" | "ILam" | "CLam" | "LamP" }, ty: Val): void {
  const p = whnf(g, ty);
  if (p.tag !== "Pi") return fail("ExpectedFunction", "a λ is checked against a type that is not a Π");
  const dom = whnf(g, p.dom);
  const want = dom.tag === "I" ? "ILam" : dom.tag === "F" ? "CLam" : dom.tag === "PrfTy" ? "LamP" : "Lam";
  if (t.tag !== want) return fail("ExpectedFunction", "the λ binds another sort of variable than the Π's domain");
  if (t.tag === "LamP" && dom.tag === "PrfTy") {
    checkCof(g, c, t.cof);
    const phi = evalIn(g, c, t.cof);
    if (!cofEquiv(g, g.branch, phi, dom.cof)) fail("TypeMismatch", "λ [φ] is checked against [ψ] → B with another cofibration");
    const inner = define(c, dom, PRF);
    return under(g, phi, () => check(g, inner, t.body, inst(g, p.cod, PRF)));
  }
  if (t.tag === "LamP") return;
  const [inner, x] = bind(c, dom);
  return check(g, inner, t.body, inst(g, p.cod, x));
}

/** ⟨ī⟩ t against Ext (ī). A [φ ↦ u]: n layers, the body at A, and equal to each face where it holds. */
function checkExtLam(g: Globals, c: Ctx, t: Term & { tag: "ExtLam" }, ty: Val): void {
  const e = whnf(g, ty);
  if (e.tag !== "ExtTy") return fail("ExpectedPath", "⟨i⟩ is checked against a type that is not an extension type");
  let body: Term = t;
  let inner = c;
  const dims: Val[] = [];
  for (let k = 0; k < e.names.length; k++) {
    if (body.tag !== "ExtLam") return fail("ExpectedPath", `the extension type has ${e.names.length} dimensions; the abstraction binds fewer`);
    let x: Val;
    [inner, x] = bind(inner, INTERVAL);
    dims.push(x);
    body = body.body;
  }
  check(g, inner, body, extFamily(g, e, dims));
  for (const f of extFaces(g, e, dims)) {
    under(g, f.cof, () => {
      if (!conv(g, inner.depth, extFamily(g, e, dims), evalIn(g, inner, body), f.body())) {
        fail("BoundaryMismatch", "the abstraction does not equal the extension type's face where it holds");
      }
    });
  }
}

function letType(g: Globals, c: Ctx, t: Term & { tag: "Let" }): Val {
  sortOf(g, c, t.type);
  const a = evalIn(g, c, t.type);
  check(g, c, t.value, a);
  return a;
}

/** record {f̄ = t̄} against a record type: the same labels in the same order, each value at its field's type (P3). */
function checkRecord(g: Globals, c: Ctx, t: Term & { tag: "Rec" }, ty: Val): void {
  const fields = recordFields(g, ty);
  if (fields === null) return fail("ExpectedRecord", "a record literal is checked against a type that is not a record type");
  const labels = t.fields.map((f) => f.name);
  if (labels.length !== fields.names.length || labels.some((n, k) => n !== fields.names[k])) {
    fail("FieldMismatch", `the literal has fields {${labels.join("; ")}}, the type {${fields.names.join("; ")}}`);
  }
  const earlier: Val[] = [];
  t.fields.forEach((f, k) => {
    check(g, c, f.value, fields.type(k, earlier));
    earlier.push(delay(g, scopeOf(c), f.value));
  });
}

/** c t̄ against X p̄ ē: the fields at the constructor's telescope, then its target's indices equal to ē (E1). */
function checkCon(g: Globals, c: Ctx, t: Term & { tag: "Con" }, ty: Val): void {
  const view = dataView(g, ty);
  if (view === null || at(view.data.sorts, view.sort).name !== t.sort) {
    return fail("ExpectedDataType", `the constructor ${t.con} is checked against a type that is not ${t.sort}`);
  }
  const ref = g.con(t.sort, t.con);
  if (ref === undefined) return fail("UnknownData", `no constructor ${t.sort}.${t.con}`);
  const values: Val[] = [];
  t.args.forEach((arg, k) => {
    check(g, c, arg, conFieldType(g, view.data, view.levels, ref.decl, view.params, values, k));
    values.push(delay(g, scopeOf(c), arg));
  });
  const indices = conIndices(g, view.levels, ref.decl, view.params, values);
  const tele = at(view.data.sorts, view.sort).indices;
  const env = [...view.params];
  indices.forEach((idx, k) => {
    const want = evaluate(g, { env, levels: view.levels }, at(tele, k).type);
    if (!conv(g, c.depth, want, idx, at(view.indices, k))) {
      fail("IndexMismatch", `the constructor ${t.con} builds ${t.sort} at other indices`);
    }
    env.push(idx);
  });
}

/** An argument at a Π's domain: a dimension, a cofibration, `*` where the face holds, or a term. Its value. */
function checkArg(g: Globals, c: Ctx, arg: Term, domain: Val): Val {
  const dom = whnf(g, domain);
  switch (dom.tag) {
    case "I":
      checkDim(g, c, arg);
      return evalIn(g, c, arg);
    case "F":
      checkCof(g, c, arg);
      return evalIn(g, c, arg);
    case "PrfTy":
      if (arg.tag !== "Prf") return fail("TypeMismatch", "a proof is written `*`");
      if (!holds(g.branch, dom.cof)) fail("CofibrationNotEntailed", "the context does not entail the cofibration that `*` proves");
      return PRF;
    default:
      check(g, c, arg, dom);
      return delay(g, scopeOf(c), arg);
  }
}

/** Whether a face of an extension type mentions only its own dimensions (the `under` nearest), 0 and 1. */
function ownDimsOnly(t: Term, under: number): boolean {
  switch (t.tag) {
    case "CofEq":
      return ownDimsOnly(t.left, under) && ownDimsOnly(t.right, under);
    case "CofAnd":
    case "CofOr":
      return ownDimsOnly(t.left, under) && ownDimsOnly(t.right, under);
    case "Var":
      return t.index < under;
    case "CofSym":
      return false;
    default:
      return true;
  }
}

/** Ext (ī). A [φₕ ↦ uₕ]: A a Kan family, each face over ī alone and able to hold, components agreeing. */
function inferExt(g: Globals, c: Ctx, t: Term & { tag: "Ext" }): Val {
  const n = t.names.length;
  let inner = c;
  for (let k = 0; k < n; k++) [inner] = bind(inner, INTERVAL);
  const level = typeLevel(g, inner, t.family);
  for (const f of t.faces) {
    if (!ownDimsOnly(f.cof, n)) fail("ExtBoundaryScope", "a face of an extension type mentions only its own dimensions, 0 and 1");
    checkCof(g, inner, f.cof);
    if (clauses(g, Branch.EMPTY, evalIn(g, inner, f.cof)).length === 0) {
      fail("ExtBoundaryScope", "a face of an extension type that can never hold");
    }
  }
  // the family is made on each face, where the components are checked (cubical.md "Agreement premises")
  const family = (): Val => evalIn(g, inner, t.family);
  const cofs = t.faces.map((f) => evalIn(g, inner, f.cof));
  t.faces.forEach((f, k) => under(g, at(cofs, k), () => check(g, inner, f.body, family())));
  agreement(g, inner, t.faces, cofs, (a, b) => conv(g, inner.depth, family(), a, b));
  return { tag: "Type", level };
}

/** A Kan type for coe or hcom: a type that is a pretype is refused as `NotKan`. */
function kanOperand(g: Globals, c: Ctx, t: Term): void {
  let s: Sort;
  try {
    s = sortOf(g, c, t);
  } catch (e) {
    if (e instanceof KernelError && e.kind === "ExpectedType") fail("NotKan", "coe and hcom work only at a Kan type");
    throw e;
  }
  if (s.tag === "Pre") fail("NotKan", "coe and hcom work only at a Kan type, not at a pretype");
}

/** The line's term evaluated at the dimension `r`. */
const lineAt = (g: Globals, c: Ctx, line: Term, r: Val): Val => evaluate(g, { env: [...c.env, r], levels: null }, line);

/** coe r s (z. A) t: A a Kan type under z, t at A(r); the type A(s) (cubical.md). fcoe: A a data type with indices whose parameters do not move (kan-data.md R11). */
function inferCoe(g: Globals, c: Ctx, t: Term & { tag: "Coe" | "FCoe" }): Val {
  checkDim(g, c, t.r);
  checkDim(g, c, t.s);
  const [inner] = bind(c, INTERVAL);
  if (t.tag === "Coe") kanOperand(g, inner, t.line);
  else if (sortOf(g, inner, t.line).tag === "Pre") fail("ExpectedType", "fcoe moves along a line of Kan types");
  const start = lineAt(g, c, t.line, evalIn(g, c, t.r));
  if (t.tag === "FCoe") {
    const generic = whnf(g, evalIn(g, inner, t.line));
    const first = whnf(g, start);
    if (generic.tag !== "Former" || generic.kind !== "data" || first.tag !== "Former" || first.kind !== "data" || generic.name !== first.name) {
      return fail("ExpectedDataType", "fcoe moves along a line of one data type");
    }
    const view = dataView(g, generic);
    if (view === null || at(view.data.sorts, view.sort).indices.length === 0) {
      return fail("ExpectedDataType", "fcoe moves along a line of a data type that has indices");
    }
    const env: Val[] = [];
    view.data.params.forEach((p, k) => {
      const type = evaluate(g, { env, levels: generic.levels }, p.type);
      if (!conv(g, inner.depth, type, at(generic.args, k), at(first.args, k))) {
        fail("TypeMismatch", "the parameters of the data type move along the line of an fcoe");
      }
      env.push(at(generic.args, k));
    });
  }
  check(g, c, t.arg, start);
  return lineAt(g, c, t.line, evalIn(g, c, t.s));
}

/** tcoe r s (z. X p̄) ⟨ē⟩ t: a sort with indices at its parameters; ē at its index telescope at p̄(r); t at X p̄(r) ē (kan-data.md R12). */
function inferTCoe(g: Globals, c: Ctx, t: Term & { tag: "TCoe" }): Val {
  checkDim(g, c, t.r);
  checkDim(g, c, t.s);
  let head: Term = t.line;
  let count = 0;
  while (head.tag === "App") {
    head = head.fn;
    count += 1;
  }
  if (head.tag !== "DataTy") return fail("ExpectedDataType", "tcoe moves along a line of a data type at its parameters");
  const ref = g.sort(head.sort);
  if (ref === undefined) return fail("UnknownData", `no sort ${head.sort}`);
  const tele = at(ref.data.sorts, ref.sort).indices;
  if (count !== ref.data.params.length || tele.length === 0) {
    return fail("ExpectedDataType", "tcoe moves along a sort that has indices, applied to its parameters only");
  }
  const [inner] = bind(c, INTERVAL);
  infer(g, inner, t.line);
  if (t.indices.length !== tele.length) return fail("IndexMismatch", `the sort has ${tele.length} indices, the tcoe gives ${t.indices.length}`);
  const r = evalIn(g, c, t.r);
  const start = whnf(g, lineAt(g, c, t.line, r));
  if (start.tag !== "Former") return fail("ExpectedDataType", "tcoe moves along a line of a data type at its parameters");
  const env = [...start.args];
  const indices: Val[] = [];
  t.indices.forEach((e, k) => {
    check(g, c, e, evaluate(g, { env, levels: start.levels }, at(tele, k).type));
    const v = delay(g, scopeOf(c), e);
    env.push(v);
    indices.push(v);
  });
  check(g, c, t.arg, { ...start, args: [...start.args, ...indices] });
  const family: Line = { name: t.name, at: (z) => lineAt(g, c, t.line, z) };
  return landType(g, family, r, evalIn(g, c, t.s), indices);
}

/** hcom r s A [φ ↦ y. u] a: A Kan, a at A, each tube at A under its face and equal to a at r, tubes agreeing (cubical.md). */
function inferHCom(g: Globals, c: Ctx, t: Term & { tag: "HCom" }): Val {
  checkDim(g, c, t.r);
  checkDim(g, c, t.s);
  kanOperand(g, c, t.type);
  const a = evalIn(g, c, t.type);
  check(g, c, t.cap, a);
  tubesAt(g, c, evalIn(g, c, t.r), a, t.tubes.map((u) => ({ cof: u.cof, body: u.body })), () => evalIn(g, c, t.cap), "the hcom");
  return a;
}

/** Each tube at `ty` under its face (a line in one more dimension) and equal to the cap at r; tubes agreeing where two faces hold. */
function tubesAt(g: Globals, c: Ctx, r: Val, ty: Val, tubes: readonly Face[], cap: () => Val, what: string): void {
  const cofs = tubes.map((u) => {
    checkCof(g, c, u.cof);
    return evalIn(g, c, u.cof);
  });
  tubes.forEach((u, k) => {
    under(g, at(cofs, k), () => {
      check(g, bind(c, INTERVAL)[0], u.body, ty);
      if (!conv(g, c.depth, ty, lineAt(g, c, u.body, r), cap())) {
        fail("BoundaryMismatch", `a tube of ${what} does not equal its cap at the start`);
      }
    });
  });
  tubes.forEach((u, k) => {
    for (let l = 0; l < k; l++) {
      const other = at(tubes, l);
      under(g, { tag: "CofAnd", left: at(cofs, l), right: at(cofs, k) }, () => {
        const [inner, y] = bind(c, INTERVAL);
        if (!conv(g, inner.depth, ty, lineAt(g, c, other.body, y), lineAt(g, c, u.body, y))) {
          fail("BoundaryMismatch", `two tubes of ${what} disagree where both faces hold`);
        }
      });
    }
  });
}

// ---------------------------------------------------------------- the universe (theory-universe.md)

/** `t` is a Kan type (not a pretype); its level. */
function kanType(g: Globals, c: Ctx, t: Term): Level {
  const s = sortOf(g, c, t);
  return s.tag === "Kan" ? s.level : fail("ExpectedType", "a pretype stands where a Kan type is wanted");
}

const atZero = (r: Val): Val => ({ tag: "CofEq", left: r, right: I0 });

type VParts = { readonly r: Term; readonly a: Term; readonly b: Term; readonly e: Term };

/** V r A B e is a type (P6): B Kan at ℓ and, under r = 0, A : Type ℓ and e : Equiv A B. Its level and the V type. */
function vFormation(g: Globals, c: Ctx, t: VParts): [Level, Val] {
  checkDim(g, c, t.r);
  const level = kanType(g, c, t.b);
  under(g, atZero(evalIn(g, c, t.r)), () => {
    check(g, c, t.a, { tag: "Type", level });
    const equiv = applyAll(g, defValue(g, "Prim.Equiv", [level]), [evalIn(g, c, t.a), evalIn(g, c, t.b)]);
    check(g, c, t.e, equiv);
  });
  return [level, evalIn(g, c, { tag: "V", r: t.r, a: t.a, b: t.b, e: t.e })];
}

/**
 * The composite hcom r s (Type ℓ) [φ ↦ z. B] A is a type (P7): A Kan at a
 * level that can be written, each tube a line of types at that level equal
 * to A at r. The composite (or what it computes to).
 */
function composite(g: Globals, c: Ctx, rT: Term, sT: Term, aT: Term, tubes: readonly Face[]): Val {
  checkDim(g, c, rT);
  checkDim(g, c, sT);
  const level = kanType(g, c, aT);
  if (level.base > LEVEL_INPUT_MAX) fail("LevelTooLarge", `a composite at a level above ${LEVEL_INPUT_MAX}`);
  const universe: Val = { tag: "Type", level };
  const r = evalIn(g, c, rT);
  tubesAt(g, c, r, universe, tubes, () => evalIn(g, c, aT), "the composite");
  const lines = tubes.map((u, k) => ({ cof: evalIn(g, c, u.cof), name: `z${k}`, body: (y: Val) => lineAt(g, c, u.body, y) }));
  return hcom(g, r, evalIn(g, c, sT), universe, lines, evalIn(g, c, aT));
}

/**
 * The type that a vin or a box carries is the one asked for. When not:
 * AnnotationMismatch if the asked type is of the same kind at the same
 * dimensions; TypeMismatch if the written form computes; else the asked
 * type is of the wrong kind.
 */
function carries(g: Globals, c: Ctx, t: Term & { tag: "VIn" | "Box" }, found: Val, ty: Val): void {
  if (convTy(g, c.depth, found, ty)) return;
  const want = whnf(g, ty);
  if (t.tag === "VIn") {
    const r = evalIn(g, c, t.r);
    if (want.tag === "VTy" && dimEq(g, want.r, r)) fail("AnnotationMismatch", "the vin carries another V type than the one asked for");
    const computes = (dimEq(g, r, I0) || dimEq(g, r, I1)) && want.tag !== "VTy";
    return fail(computes ? "TypeMismatch" : "ExpectedVType", "a vin is checked against a type that is not its V type");
  }
  const r = evalIn(g, c, t.r);
  const s = evalIn(g, c, t.s);
  const head = compositeHead(g, want);
  if (head !== null && dimEq(g, head.r, r) && dimEq(g, head.s, s)) fail("AnnotationMismatch", "the box carries another composite than the one asked for");
  const computes = dimEq(g, r, s) || t.sides.some((x) => holds(g.branch, evalIn(g, c, x.cof)));
  return fail(computes ? "TypeMismatch" : "ExpectedComposite", "a box is checked against a type that is not its composite");
}

/** vin r A B e u v (P6): v : B and, under r = 0, u : A with e.0 u = v. */
function checkVIn(g: Globals, c: Ctx, t: Term & { tag: "VIn" }, ty: Val): void {
  const [, found] = vFormation(g, c, t);
  carries(g, c, t, found, ty);
  check(g, c, t.v, evalIn(g, c, t.b));
  under(g, atZero(evalIn(g, c, t.r)), () => {
    check(g, c, t.u, evalIn(g, c, t.a));
    const image = equivApp(g, evalIn(g, c, t.e), evalIn(g, c, t.u));
    if (!conv(g, c.depth, evalIn(g, c, t.b), image, evalIn(g, c, t.v))) {
      fail("BoundaryMismatch", "under r = 0 the vin's v is not the equivalence applied to its u");
    }
  });
}

/** box r s A [φ ↦ (z. B) u] a (P7): a : A; under each φ, u : B(s) with coe s r (z. B) u = a; sides agreeing at B(s). */
function checkBox(g: Globals, c: Ctx, t: Term & { tag: "Box" }, ty: Val): void {
  const tubes = t.sides.map((x) => ({ cof: x.cof, body: x.tube }));
  const found = composite(g, c, t.r, t.s, t.type, tubes);
  carries(g, c, t, found, ty);
  check(g, c, t.cap, evalIn(g, c, t.type));
  const cofs = t.sides.map((x) => evalIn(g, c, x.cof));
  t.sides.forEach((x, k) => {
    under(g, at(cofs, k), () => {
      const s = evalIn(g, c, t.s);
      check(g, c, x.side, lineAt(g, c, x.tube, s));
      const line: Line = { name: x.name, at: (z) => lineAt(g, c, x.tube, z) };
      const back = coe(g, s, evalIn(g, c, t.r), line, evalIn(g, c, x.side));
      if (!conv(g, c.depth, evalIn(g, c, t.type), back, evalIn(g, c, t.cap))) {
        fail("BoundaryMismatch", "a side of the box, coerced back to r, does not equal the cap");
      }
    });
  });
  t.sides.forEach((x, k) => {
    for (let l = 0; l < k; l++) {
      const other = at(t.sides, l);
      under(g, { tag: "CofAnd", left: at(cofs, l), right: at(cofs, k) }, () => {
        const type = lineAt(g, c, other.tube, evalIn(g, c, t.s));
        if (!conv(g, c.depth, type, evalIn(g, c, other.side), evalIn(g, c, x.side))) {
          fail("BoundaryMismatch", "two sides of the box disagree where both faces hold");
        }
      });
    }
  });
}

export function infer(g: Globals, c: Ctx, t: Term): Val {
  g.tick();
  switch (t.tag) {
    case "Var": {
      const ty = at(c.types, c.types.length - 1 - t.index);
      const sort = whnf(g, ty).tag;
      if (sort === "I" || sort === "F") return fail("ExpectedDimension", "a dimension or cofibration variable stands where a term is wanted");
      return ty;
    }
    case "Type":
      return { tag: "Type", level: levelSucc(t.level) };
    case "Pi": {
      const a = typeLevel(g, c, t.dom);
      const [inner] = bind(c, evalIn(g, c, t.dom));
      const b = typeLevel(g, inner, t.cod);
      return { tag: "Type", level: levelMax(a, b) };
    }
    case "RecTy": {
      const labels = new Set(t.fields.map((f) => f.name));
      if (labels.size !== t.fields.length) return fail("InvalidRecordType", "two fields of a record type share a label");
      let level = levelConst(0);
      let inner = c;
      for (const f of t.fields) {
        level = levelMax(level, typeLevel(g, inner, f.type));
        [inner] = bind(inner, evalIn(g, inner, f.type));
      }
      return { tag: "Type", level };
    }
    case "App": {
      const f = whnf(g, infer(g, c, t.fn));
      if (f.tag !== "Pi") return fail("ExpectedFunction", "an application of a term whose type is not a Π");
      return inst(g, f.cod, checkArg(g, c, t.arg, f.dom));
    }
    case "Proj": {
      const r = infer(g, c, t.term);
      const fields = recordFields(g, r);
      if (fields === null) return fail("ExpectedRecord", `a projection .${t.field} from a term whose type is not a record type`);
      const k = fields.names.indexOf(t.field);
      if (k < 0) return fail("UnknownField", `the record type has no field ${t.field}`);
      const value = evalIn(g, c, t.term);
      return fields.type(k, fields.names.slice(0, k).map((n) => proj(g, value, n)));
    }
    case "Let": {
      const a = letType(g, c, t);
      return infer(g, define(c, a, delay(g, scopeOf(c), t.value)), t.body);
    }
    case "The": {
      sortOf(g, c, t.type);
      const a = evalIn(g, c, t.type);
      check(g, c, t.term, a);
      return a;
    }
    case "Def": {
      const d = g.def(t.name);
      if (d === undefined) return fail("UnknownDefinition", `no definition ${t.name}`);
      const declared = evaluate(g, { env: [], levels: t.levels }, d.type);
      if (!d.sealed) return declared;
      // a reference to a sealed constant is out_s of it (sealed.md)
      const sub = whnf(g, declared);
      return sub.tag === "SubTy" ? sub.type : fail("InvalidSeal", `${t.name} is not sealed at a subtype`);
    }
    case "DataTy": {
      const s = g.sort(t.sort);
      if (s === undefined) return fail("UnknownData", `no sort ${t.sort}`);
      return dataFormerType(g, s.data, s.sort, t.levels);
    }
    case "RecordTy":
      return recordFormerType(g, t.name, t.levels);
    case "Elim":
      return elimType(g, t.sort, t.levels);
    case "PCon": {
      const ref = g.con(t.sort, t.con);
      if (ref === undefined) return fail("UnknownData", `no constructor ${t.sort}.${t.con}`);
      return pathConType(g, ref.data, ref.decl, t.levels);
    }
    case "Ext":
      return inferExt(g, c, t);
    case "ExtApp": {
      const e = whnf(g, infer(g, c, t.term));
      if (e.tag !== "ExtTy") return fail("ExpectedPath", "@ applies a term whose type is not an extension type");
      if (t.dims.length !== e.names.length) return fail("ExpectedPath", `the extension type has ${e.names.length} dimensions, the @ gives ${t.dims.length}`);
      for (const r of t.dims) checkDim(g, c, r);
      return extFamily(g, e, t.dims.map((r) => evalIn(g, c, r)));
    }
    case "OutS": {
      const s = whnf(g, infer(g, c, t.term));
      if (s.tag !== "SubTy") return fail("TypeMismatch", "out_s of a term whose type is not a subtype");
      return s.type;
    }
    case "Coe":
    case "FCoe":
      return inferCoe(g, c, t);
    case "TCoe":
      return inferTCoe(g, c, t);
    case "HCom":
      return inferHCom(g, c, t);
    case "V":
      return { tag: "Type", level: vFormation(g, c, t)[0] };
    case "VProj": {
      const [, v] = vFormation(g, c, t);
      check(g, c, t.arg, v);
      return evalIn(g, c, t.b);
    }
    case "Cap": {
      const ty = composite(g, c, t.r, t.s, t.type, t.tubes.map((u) => ({ cof: u.cof, body: u.body })));
      check(g, c, t.arg, ty);
      return evalIn(g, c, t.type);
    }
    case "VIn":
    case "Box":
      return fail("CannotInfer", `this ${t.tag === "VIn" ? "vin" : "box"} needs a type from outside: use \`the\``);
    case "Lam":
    case "ILam":
    case "CLam":
    case "LamP":
    case "ExtLam":
    case "Rec":
    case "Con":
    case "Sys":
    case "InS":
      return fail("CannotInfer", `this ${t.tag === "Rec" ? "record literal" : t.tag === "Con" ? "constructor" : t.tag === "Sys" ? "system" : t.tag === "InS" ? "in_s" : "λ"} needs a type from outside: use \`the\``);
    case "SubTy":
      return fail("IllSorted", "a subtype is a pretype: it is in no universe");
    case "I0":
    case "I1":
      return fail("ExpectedDimension", "a dimension stands where a term is wanted");
    case "CofEq":
    case "CofAnd":
    case "CofOr":
    case "CofTop":
    case "CofBot":
    case "CofSym":
      return fail("ExpectedCofibration", "a cofibration stands where a term is wanted");
    case "I":
    case "F":
    case "PrfTy":
    case "Prf":
      return fail("IllSorted", "a binder sort or a proof stands where a term is wanted");
    case "Meta":
      return fail("MetaInKernel", `the hole ?${t.id} reached the kernel`);
  }
}

/**
 * Checks a telescope of types and binds its variables. With `universe`, each
 * type must fit in it (signatures.md R6).
 */
export function checkTele(g: Globals, c: Ctx, tele: Tele, universe: Level | null, what: string): Ctx {
  let inner = c;
  for (const entry of tele) {
    const level = typeLevel(g, inner, entry.type);
    if (universe !== null && !levelFitsIn(level, universe)) {
      fail("InvalidSignature", `the type of ${what} ${entry.name} does not fit in the declared universe`);
    }
    [inner] = bind(inner, evalIn(g, inner, entry.type));
  }
  return inner;
}

/** Checks terms against a telescope of types instantiated at `params` and the earlier terms. */
export function checkAgainstTele(g: Globals, c: Ctx, terms: readonly Term[], tele: Tele, params: readonly Val[]): void {
  const env = [...params];
  terms.forEach((t, k) => {
    check(g, c, t, evaluate(g, { env, levels: null }, at(tele, k).type));
    env.push(delay(g, scopeOf(c), t));
  });
}
