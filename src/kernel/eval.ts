/**
 * Evaluation: from terms to values (theory.md J9.s1; the β, δ, ι and
 * projection rules; cubical.md and extension-types.md for the cubical forms).
 * Nothing here checks types; it is called on terms that were checked, or on
 * the kernel's own derived terms.
 *
 * Evaluation stands in the current branch (`g.branch`). A split takes the
 * first component whose face holds there; `@` and `out_s` on a neutral take
 * the boundary that the neutral's type gives, where its face holds. When
 * nothing holds the value is kept stuck, and `whnf` tries it again in the
 * branch where it is looked at.
 */

import { at, internal } from "./error.ts";
import { holds } from "./cof.ts";
import { levelInst, type Level } from "./level.ts";
import type { ConDecl, Globals, DataItem, FieldDecl } from "./globals.ts";
import { frameType, neutralType } from "./data.ts";
import { coe, elimFormal, fcoe, hcom, kanStep, tcoe } from "./kan.ts";
import { dimEq } from "./conv.ts";
import type { Face, Term } from "./term.ts";
import {
  Lazy,
  TERM,
  fn,
  isKanHead,
  type BoxSideVal,
  type Clo,
  type ExtVal,
  type Frame,
  type Later,
  type Line,
  type Scope,
  type SplitFace,
  type SubVal,
  type Tube,
  type Val,
} from "./value.ts";

export function lookup(s: Scope, index: number): Val {
  return at(s.env, s.env.length - 1 - index);
}

export function extend(s: Scope, x: Val): Scope {
  return { env: [...s.env, x], levels: s.levels };
}

export function evaluate(g: Globals, s: Scope, t: Term): Val {
  g.tick();
  switch (t.tag) {
    case "Var":
      return lookup(s, t.index);
    case "Type":
      return { tag: "Type", level: levelInst(t.level, s.levels) };
    case "Def":
      return defValue(g, t.name, t.levels.map((l) => levelInst(l, s.levels)));
    case "Pi":
      return { tag: "Pi", name: t.name, dom: evaluate(g, s, t.dom), cod: closure(s, t.cod) };
    case "Lam":
      return { tag: "Lam", name: t.name, sort: TERM, body: closure(s, t.body) };
    case "ILam":
      return { tag: "Lam", name: t.name, sort: { tag: "I" }, body: closure(s, t.body) };
    case "CLam":
      return { tag: "Lam", name: t.name, sort: { tag: "F" }, body: closure(s, t.body) };
    case "LamP":
      return { tag: "Lam", name: "*", sort: { tag: "Prf", cof: evaluate(g, s, t.cof) }, body: closure(s, t.body) };
    case "App":
      return apply(g, evaluate(g, s, t.fn), delay(g, s, t.arg));
    case "Let":
      return evaluate(g, extend(s, delay(g, s, t.value)), t.body);
    case "The":
      return evaluate(g, s, t.term);
    case "RecTy":
      return {
        tag: "RecTy",
        names: t.fields.map((f) => f.name),
        scope: s,
        types: t.fields.map((f) => f.type),
      };
    case "Rec":
      return { tag: "Rec", fields: t.fields.map((f) => [f.name, delay(g, s, f.value)] as const) };
    case "Proj":
      return proj(g, evaluate(g, s, t.term), t.field);
    case "RecordTy":
      return former(g, "record", t.name, t.levels.map((l) => levelInst(l, s.levels)));
    case "DataTy":
      return former(g, "data", t.sort, t.levels.map((l) => levelInst(l, s.levels)));
    case "Elim":
      return former(g, "elim", t.sort, t.levels.map((l) => levelInst(l, s.levels)));
    case "PCon":
      return pathConstant(g, t.sort, t.con, t.levels.map((l) => levelInst(l, s.levels)));
    case "Con":
      return { tag: "Con", sort: t.sort, con: t.con, args: t.args.map((a) => delay(g, s, a)) };
    case "Meta":
      return internal("a metavariable reached the evaluator");
    case "I":
    case "F":
    case "I0":
    case "I1":
    case "CofTop":
    case "CofBot":
    case "Prf":
      return { tag: t.tag };
    case "CofSym":
      return { tag: "CofSym", name: t.name };
    case "CofEq":
    case "CofAnd":
    case "CofOr":
      return { tag: t.tag, left: evaluate(g, s, t.left), right: evaluate(g, s, t.right) };
    case "PrfTy":
      return { tag: "PrfTy", cof: evaluate(g, s, t.cof) };
    case "Sys":
      return system(g, splitFaces(g, s, t.faces));
    case "Ext":
      return {
        tag: "ExtTy",
        names: t.names,
        family: (dims) => evaluate(g, { env: [...s.env, ...dims], levels: s.levels }, t.family),
        faces: (dims) => splitFaces(g, { env: [...s.env, ...dims], levels: s.levels }, t.faces),
      };
    case "ExtLam":
      return { tag: "ELam", name: t.name, body: closure(s, t.body) };
    case "ExtApp":
      return extApp(g, evaluate(g, s, t.term), t.dims.map((d) => evaluate(g, s, d)));
    case "SubTy":
      return { tag: "SubTy", type: evaluate(g, s, t.type), cof: evaluate(g, s, t.cof), bdry: () => evaluate(g, s, t.term) };
    case "InS":
      return { tag: "InS", term: delay(g, s, t.term) };
    case "OutS":
      return outS(g, evaluate(g, s, t.term), null);
    case "Coe":
      return coe(g, evaluate(g, s, t.r), evaluate(g, s, t.s), lineIn(g, s, t.name, t.line), delay(g, s, t.arg));
    case "FCoe":
      return fcoe(g, evaluate(g, s, t.r), evaluate(g, s, t.s), lineIn(g, s, t.name, t.line), delay(g, s, t.arg));
    case "TCoe": {
      const indices = t.indices.map((e) => delay(g, s, e));
      return tcoe(g, evaluate(g, s, t.r), evaluate(g, s, t.s), lineIn(g, s, t.name, t.line), indices, delay(g, s, t.arg));
    }
    case "HCom": {
      const tubes = t.tubes.map((u) => ({
        cof: evaluate(g, s, u.cof),
        name: u.name,
        body: (y: Val) => evaluate(g, extend(s, y), u.body),
      }));
      return hcom(g, evaluate(g, s, t.r), evaluate(g, s, t.s), evaluate(g, s, t.type), tubes, delay(g, s, t.cap));
    }
    case "V":
      return vType(g, evaluate(g, s, t.r), () => evaluate(g, s, t.a), delay(g, s, t.b), () => evaluate(g, s, t.e));
    case "VIn":
      return vin(
        g,
        evaluate(g, s, t.r),
        () => evaluate(g, s, t.a),
        delay(g, s, t.b),
        () => evaluate(g, s, t.e),
        () => evaluate(g, s, t.u),
        delay(g, s, t.v),
      );
    case "VProj":
      return vproj(g, evaluate(g, s, t.r), () => evaluate(g, s, t.a), delay(g, s, t.b), () => evaluate(g, s, t.e), evaluate(g, s, t.arg));
    case "Box": {
      const sides = t.sides.map((x) => ({
        cof: evaluate(g, s, x.cof),
        name: x.name,
        tube: (z: Val) => evaluate(g, extend(s, z), x.tube),
        side: () => evaluate(g, s, x.side),
      }));
      return box(g, evaluate(g, s, t.r), evaluate(g, s, t.s), delay(g, s, t.type), sides, delay(g, s, t.cap));
    }
    case "Cap": {
      const tubes = t.tubes.map((u) => ({
        cof: evaluate(g, s, u.cof),
        name: u.name,
        body: (y: Val) => evaluate(g, extend(s, y), u.body),
      }));
      return capOf(g, evaluate(g, s, t.r), evaluate(g, s, t.s), delay(g, s, t.type), tubes, evaluate(g, s, t.arg));
    }
  }
}

/** The line `z. A`: A under one more variable, the dimension. */
export function lineIn(g: Globals, s: Scope, name: string, body: Term): Line {
  return { name, at: (z) => evaluate(g, extend(s, z), body) };
}

/** A value for `t` that is computed only when needed (call by need). */
export function delay(g: Globals, s: Scope, t: Term): Val {
  if (t.tag === "Var") return lookup(s, t.index);
  return later(g, () => evaluate(g, s, t));
}

/** A value computed when needed, in the branch current now. */
export function later(g: Globals, thunk: () => Val): Val {
  return { tag: "Thunk", lazy: new Lazy(g, thunk) };
}

export function closure(s: Scope, body: Term): Clo {
  return { tag: "Term", scope: s, body };
}

/** The closure's body with its variable at `x` (β, J2.β). */
export function inst(g: Globals, c: Clo, x: Val): Val {
  return c.tag === "Fn" ? c.fn(x) : evaluate(g, extend(c.scope, x), c.body);
}

/** Resolves delayed values. */
export function force(v: Val): Val {
  let w = v;
  while (w.tag === "Thunk") w = w.lazy.get();
  return w;
}

/**
 * The head form: delayed values resolved, definitions unfolded (Δ1.2), and
 * every stuck split, `@` and `out_s` tried again in the current branch.
 */
export function whnf(g: Globals, v: Val): Val {
  let w = force(v);
  for (;;) {
    if (w.tag === "Glued") {
      g.tick();
      w = force(w.unfolded.get());
      continue;
    }
    const next = refire(g, w);
    if (next === null) return w;
    w = force(next);
  }
}

/**
 * What a stuck value computes to in the current branch, or `null` if it is
 * still stuck there: a split whose face now holds; a neutral whose Kan
 * operation now computes (tried once in each branch); or a neutral with an
 * `@` or `out_s` frame whose boundary now holds. The frames after what
 * computes are replayed on its value.
 */
export function refire(g: Globals, w: Val): Val | null {
  if (w.tag === "Split") return pickFace(g, w.faces);
  if (w.tag === "Con" && w.path !== undefined) return pickFace(g, w.path.faces);
  if (w.tag === "VTy" || w.tag === "VIn") {
    if (dimEq(g, w.r, I0)) return w.tag === "VTy" ? w.a() : w.u();
    if (dimEq(g, w.r, I1)) return w.tag === "VTy" ? w.b : w.v;
    return null;
  }
  if (w.tag === "Box") {
    // what it computes to may be another box (its side, at a composite whose tube is a composite)
    const side = w.sides.find((x) => holds(g.branch, x.cof));
    if (side !== undefined) return side.side();
    return dimEq(g, w.r, w.s) ? w.cap : null;
  }
  if (w.tag !== "Neu") return null;
  if (isKanHead(w.head) && w.head.memo.branch !== g.branch) {
    const next = kanStep(g, w.head);
    if (next !== null) return w.spine.reduce((acc, fr) => elimFrame(g, acc, fr), next);
    w.head.memo.branch = g.branch;
  }
  for (let k = 0; k < w.spine.length; k++) {
    const f = at(w.spine, k);
    let fired: Val | null = null;
    if (f.tag === "ExtApp" && f.ext !== null) fired = extBoundary(g, f.ext, f.dims);
    else if (f.tag === "OutS" && f.sub !== null && holds(g.branch, f.sub.cof)) fired = f.sub.bdry();
    else if (frameFires(g, f)) fired = elimFrame(g, { tag: "Neu", head: w.head, spine: w.spine.slice(0, k) }, f);
    if (fired !== null) return w.spine.slice(k + 1).reduce((acc, fr) => elimFrame(g, acc, fr), fired);
  }
  return null;
}

/** A reference to a definition: glued to its unfolding, a neutral constant for an axiom, `out_s` of the constant for a sealed one. */
export function defValue(g: Globals, name: string, levels: readonly Level[]): Val {
  const d = g.def(name) ?? internal(`no definition ${name}`);
  const body = d.body;
  if (body === null) {
    const constant: Val = { tag: "Neu", head: { tag: "Const", name, levels }, spine: [] };
    if (!d.sealed) return constant;
    const sub = whnf(g, evaluate(g, { env: [], levels }, d.type));
    return sub.tag === "SubTy" ? outS(g, constant, sub) : internal(`the sealed ${name} is not at a subtype`);
  }
  return {
    tag: "Glued",
    name,
    levels,
    spine: [],
    unfolded: new Lazy(g, () => evaluate(g, { env: [], levels }, body)),
  };
}

/** How many arguments a former takes before it is a type or computes. */
export function formerArity(g: Globals, kind: "data" | "record" | "elim", name: string): number {
  if (kind === "record") {
    return (g.record(name) ?? internal(`no record ${name}`)).params.length;
  }
  const ref = g.sort(name) ?? internal(`no sort ${name}`);
  const { data, sort } = ref;
  const indices = at(data.sorts, sort).indices.length;
  if (kind === "data") return data.params.length + indices;
  return data.params.length + data.sorts.length + data.cons.length + indices + 1;
}

function former(
  g: Globals,
  kind: "data" | "record" | "elim",
  name: string,
  levels: readonly Level[],
): Val {
  return saturate(g, { tag: "Former", kind, name, levels, args: [] });
}

function saturate(g: Globals, v: Val & { tag: "Former" }): Val {
  if (v.kind === "elim" && v.args.length === formerArity(g, "elim", v.name)) {
    return eliminate(g, v.name, v.levels, v.args);
  }
  return v;
}

/** The type of a definition through the frames applied to it, or `null` when a frame does not fit it. */
function gluedType(g: Globals, w: Val & { tag: "Glued" }): Val | null {
  const d = g.def(w.name);
  if (d === undefined) return null;
  let ty = evaluate(g, { env: [], levels: w.levels }, d.type);
  let cur = defValue(g, w.name, w.levels);
  for (const f of w.spine) {
    const next = frameType(g, ty, cur, f);
    if (next === null) return null;
    ty = next;
    cur = elimFrame(g, cur, f);
  }
  return ty;
}

function onGlued(g: Globals, v: Val & { tag: "Glued" }, frame: Frame): Val {
  return {
    tag: "Glued",
    name: v.name,
    levels: v.levels,
    spine: [...v.spine, frame],
    unfolded: new Lazy(g, () => elimFrame(g, v.unfolded.get(), frame)),
  };
}

export function elimFrame(g: Globals, v: Val, frame: Frame): Val {
  switch (frame.tag) {
    case "App":
      return apply(g, v, frame.arg);
    case "Proj":
      return proj(g, v, frame.field);
    case "Elim":
      return eliminate(g, frame.sort, frame.levels, [...frame.args, v]);
    case "ExtApp":
      return extApp(g, v, frame.dims);
    case "OutS":
      return outS(g, v, frame.sub);
    case "VProj":
      return vproj(g, frame.r, frame.a, frame.b, frame.e, v);
    case "Cap":
      return capOf(g, frame.r, frame.s, frame.type, frame.tubes, v);
  }
}

/** A neutral with one more frame. */
function grow(w: Val & { tag: "Neu" }, frame: Frame): Val {
  return { tag: "Neu", head: w.head, spine: [...w.spine, frame] };
}

// ---------------------------------------------------------------- splits

/** The components of a system, evaluated only where they are chosen. */
export function splitFaces(g: Globals, s: Scope, faces: readonly Face[]): SplitFace[] {
  return faces.map((f) => ({ cof: evaluate(g, s, f.cof), body: () => evaluate(g, s, f.body) }));
}

/** The first component whose face holds in the current branch, computed there; `null` if none holds. */
export function pickFace(g: Globals, faces: readonly SplitFace[]): Val | null {
  for (const f of faces) if (holds(g.branch, f.cof)) return f.body();
  return null;
}

/** [φ₁ ↦ t₁ | …]: the first component whose face holds, or the stuck split. */
export function system(g: Globals, faces: readonly SplitFace[]): Val {
  return pickFace(g, faces) ?? { tag: "Split", faces };
}

/** An elimination of a stuck split goes into each component. */
function intoSplit(w: Val & { tag: "Split" }, f: (x: Val) => Val): Val {
  return { tag: "Split", faces: w.faces.map((c) => ({ cof: c.cof, body: () => f(c.body()) })) };
}

// ---------------------------------------------------------------- eliminations

/** f a (J2.β for a λ; a neutral or a glued value grows a frame). */
export function apply(g: Globals, f: Val, a: Val): Val {
  g.tick();
  const w = force(f);
  switch (w.tag) {
    case "Lam":
      return inst(g, w.body, a);
    case "Neu":
      return grow(w, { tag: "App", arg: a });
    case "Glued":
      return onGlued(g, w, { tag: "App", arg: a });
    case "Former":
      return saturate(g, { ...w, args: [...w.args, a] });
    case "Split":
      return intoSplit(w, (x) => apply(g, x, a));
    default: {
      const again = madeElsewhere(g, w);
      return again !== null ? apply(g, again, a) : internal(`application of a ${w.tag}`);
    }
  }
}

/**
 * A vin or a box made in another branch, such as at a generic dimension and
 * then read under a face, may compute here; any eliminator tries this before
 * it gives up.
 */
function madeElsewhere(g: Globals, w: Val): Val | null {
  return w.tag === "Box" || w.tag === "VIn" ? refire(g, w) : null;
}

export function applyAll(g: Globals, f: Val, args: readonly Val[]): Val {
  return args.reduce((acc, a) => apply(g, acc, a), f);
}

/** r.f (P3.β). */
export function proj(g: Globals, r: Val, field: string): Val {
  g.tick();
  const w = force(r);
  switch (w.tag) {
    case "Rec": {
      const entry = w.fields.find(([name]) => name === field);
      return entry === undefined ? internal(`no field ${field}`) : entry[1];
    }
    case "Neu":
      return grow(w, { tag: "Proj", field });
    case "Glued":
      return onGlued(g, w, { tag: "Proj", field });
    case "Split":
      return intoSplit(w, (x) => proj(g, x, field));
    default: {
      const again = madeElsewhere(g, w);
      return again !== null ? proj(g, again, field) : internal(`projection from a ${w.tag}`);
    }
  }
}

/** The family of an extension type at dimensions r̄. */
export function extFamily(_g: Globals, e: ExtVal, dims: readonly Val[]): Val {
  return e.family(dims);
}

/** The faces of an extension type at dimensions r̄. */
export function extFaces(_g: Globals, e: ExtVal, dims: readonly Val[]): SplitFace[] {
  return e.faces(dims);
}

/** The boundary of an extension type at r̄ where one of its faces holds in the current branch, else `null`. */
export function extBoundary(g: Globals, e: ExtVal, dims: readonly Val[]): Val | null {
  return pickFace(g, extFaces(g, e, dims));
}

/**
 * e @ r̄ (extension-types.md): β on an abstraction; on a neutral, the
 * boundary that its type gives where a face holds at r̄, else a stuck frame.
 * `known` is e's type when the caller has it.
 */
export function extApp(g: Globals, e: Val, dims: readonly Val[], known: ExtVal | null = null): Val {
  g.tick();
  const w = force(e);
  switch (w.tag) {
    case "ELam": {
      const [first, ...rest] = dims;
      if (first === undefined) return w;
      const r = inst(g, w.body, first);
      return rest.length === 0 ? r : extApp(g, r, rest);
    }
    case "Neu": {
      let e2 = known;
      if (e2 === null) {
        const ty = neutralType(g, w);
        const ext = ty === null ? null : whnf(g, ty);
        e2 = ext?.tag === "ExtTy" ? ext : null;
      }
      const b = e2 === null ? null : extBoundary(g, e2, dims);
      return b ?? grow(w, { tag: "ExtApp", dims, ext: e2 });
    }
    case "Glued": {
      // the boundary from the definition's type, so that the definition is not unfolded where a face holds
      let e2 = known;
      if (e2 === null) {
        const ty = gluedType(g, w);
        const ext = ty === null ? null : whnf(g, ty);
        e2 = ext?.tag === "ExtTy" ? ext : null;
      }
      const b = e2 === null ? null : extBoundary(g, e2, dims);
      return b ?? onGlued(g, w, { tag: "ExtApp", dims, ext: e2 });
    }
    case "Split":
      return intoSplit(w, (x) => extApp(g, x, dims, known));
    default: {
      const again = madeElsewhere(g, w);
      return again !== null ? extApp(g, again, dims, known) : internal(`@ on a ${w.tag}`);
    }
  }
}

/**
 * out_s t: β on `in_s`; on a neutral, the boundary that its subtype gives
 * where the face holds, else a stuck frame. `sub` is the subtype, if known.
 */
export function outS(g: Globals, t: Val, sub: SubVal | null): Val {
  g.tick();
  const w = force(t);
  switch (w.tag) {
    case "InS":
      return w.term;
    case "Neu": {
      let s = sub;
      if (s === null) {
        const ty = neutralType(g, w);
        const found = ty === null ? null : whnf(g, ty);
        s = found?.tag === "SubTy" ? found : null;
      }
      if (s !== null && holds(g.branch, s.cof)) return s.bdry();
      return grow(w, { tag: "OutS", sub: s });
    }
    case "Glued":
      return onGlued(g, w, { tag: "OutS", sub });
    case "Split":
      return intoSplit(w, (x) => outS(g, x, sub));
    default: {
      const again = madeElsewhere(g, w);
      return again !== null ? outS(g, again, sub) : internal(`out_s of a ${w.tag}`);
    }
  }
}

/**
 * c{ℓ̄} (hits.md): a function of the parameters, the fields and the
 * dimensions, one at a time. With all of them it is a path constructor's
 * value (`pathCon`).
 */
export function pathConstant(g: Globals, sort: string, con: string, levels: readonly Level[]): Val {
  const ref = g.con(sort, con) ?? internal(`no constructor ${sort}.${con}`);
  const params = ref.data.params;
  const decl = ref.decl;
  const np = params.length;
  const nf = decl.fields.length;
  const go = (args: readonly Val[]): Val => {
    const k = args.length;
    if (k === np + nf + decl.dims.length) {
      return pathCon(g, sort, decl, levels, args.slice(0, np), args.slice(np, np + nf), args.slice(np + nf));
    }
    const name = k < np ? at(params, k).name : k < np + nf ? at(decl.fields, k - np).name : at(decl.dims, k - np - nf);
    return { tag: "Lam", name, sort: k < np + nf ? TERM : { tag: "I" }, body: fn((x) => go([...args, x])) };
  };
  return go([]);
}

/**
 * A path constructor at its parameters, fields and dimensions: the first
 * face that holds in the current branch, computed there; else the
 * constructor, which keeps its faces to try them again where it is used.
 */
export function pathCon(
  g: Globals,
  sort: string,
  decl: ConDecl,
  levels: readonly Level[],
  params: readonly Val[],
  fields: readonly Val[],
  dims: readonly Val[],
): Val {
  const faces = splitFaces(g, { env: [...params, ...fields, ...dims], levels }, decl.faces);
  const dimVals = dims.map(force);
  return pickFace(g, faces) ?? { tag: "Con", sort, con: decl.name, args: fields, path: { levels, params, dims: dimVals, faces } };
}

/** The data value X{ℓ̄} args. */
export function dataType(name: string, levels: readonly Level[], args: readonly Val[]): Val {
  return { tag: "Former", kind: "data", name, levels, args };
}

/**
 * elim_X{ℓ̄, κ} p̄ P̄ m̄ ē t (E1, ι). On a constructor it is the constructor's
 * method at the fields, each recursive field followed by its induction
 * hypothesis, which is computed only when it is used; on a path
 * constructor, that is then applied at its dimensions with `@` (E2). On a
 * neutral it is stuck.
 */
export function eliminate(
  g: Globals,
  sort: string,
  levels: readonly Level[],
  args: readonly Val[],
): Val {
  const { data } = g.sort(sort) ?? internal(`no sort ${sort}`);
  const np = data.params.length;
  const shared = args.slice(0, np + data.sorts.length + data.cons.length);
  const scrutinee = whnf(g, at(args, args.length - 1));
  if (scrutinee.tag === "Neu") {
    return elimFormal(g, sort, levels, args.slice(0, -1), scrutinee) ?? grow(scrutinee, { tag: "Elim", sort, levels, args: args.slice(0, -1) });
  }
  if (scrutinee.tag === "Split") {
    return intoSplit(scrutinee, (x) => eliminate(g, sort, levels, [...args.slice(0, -1), x]));
  }
  if (scrutinee.tag !== "Con") return internal(`elimination of a ${scrutinee.tag}`);
  const index = data.cons.findIndex(
    (c) => c.name === scrutinee.con && at(data.sorts, c.sort).name === scrutinee.sort,
  );
  const con = at(data.cons, index);
  const params = args.slice(0, np);
  let result = at(shared, np + data.sorts.length + index);
  const externals: Val[] = [];
  con.fields.forEach((field, k) => {
    const x = at(scrutinee.args, k);
    result = apply(g, result, x);
    if (field.tag === "ext") externals.push(x);
    else {
      const outer = [...params, ...externals];
      result = apply(g, result, hypothesis(g, data, levels, shared, field, outer, x));
    }
  });
  return scrutinee.path === undefined ? result : extApp(g, result, scrutinee.path.dims);
}

/** The induction hypothesis for a recursive field x: λȳ. elim … ē (x ȳ) (19.3). */
function hypothesis(
  g: Globals,
  data: DataItem,
  levels: readonly Level[],
  shared: readonly Val[],
  field: FieldDecl & { tag: "rec" },
  outer: readonly Val[],
  x: Val,
): Val {
  const declLevels = levels.slice(0, -1);
  const sortName = at(data.sorts, field.sort).name;
  const go = (k: number, env: readonly Val[], fx: Val): Val => {
    const dom = field.doms[k];
    if (dom === undefined) {
      const scope: Scope = { env, levels: declLevels };
      const indices = field.indices.map((t) => delay(g, scope, t));
      return later(g, () => eliminate(g, sortName, levels, [...shared, ...indices, fx]));
    }
    return { tag: "Lam", name: dom.name, sort: TERM, body: fn((y) => go(k + 1, [...env, y], apply(g, fx, y))) };
  };
  return go(0, outer, x);
}

// ---------------------------------------------------------------- V types and composites (theory-universe.md)

const I0: Val = { tag: "I0" };
const I1: Val = { tag: "I1" };

/** V r A B e: A where r = 0, B where r = 1, else the V type. */
export function vType(g: Globals, r: Val, a: Later, b: Val, e: Later): Val {
  if (dimEq(g, r, I0)) return a();
  if (dimEq(g, r, I1)) return b;
  return { tag: "VTy", r, a, b, e };
}

/** vin r u v (at V r A B e): u where r = 0, v where r = 1. */
export function vin(g: Globals, r: Val, a: Later, b: Val, e: Later, u: Later, v: Val): Val {
  if (dimEq(g, r, I0)) return u();
  if (dimEq(g, r, I1)) return v;
  return { tag: "VIn", r, a, b, e, u, v };
}

/** e.0 x: an equivalence's function applied (P6). */
export function equivApp(g: Globals, e: Val, x: Val): Val {
  return apply(g, proj(g, e, "0"), x);
}

/** vproj r A B e t (P6): t where r = 1, e.0 t where r = 0, v on vin u v, else stuck. */
export function vproj(g: Globals, r: Val, a: Later, b: Val, e: Later, x: Val): Val {
  g.tick();
  if (dimEq(g, r, I1)) return x;
  if (dimEq(g, r, I0)) return equivApp(g, e(), x);
  const w = force(x);
  const again = madeElsewhere(g, w);
  if (again !== null) return vproj(g, r, a, b, e, again);
  const frame: Frame = { tag: "VProj", r, a, b, e };
  switch (w.tag) {
    case "VIn":
      return w.v;
    case "Neu":
      return grow(w, frame);
    case "Glued":
      return onGlued(g, w, frame);
    case "Split":
      return intoSplit(w, (y) => vproj(g, r, a, b, e, y));
    default:
      return internal(`vproj of a ${w.tag}`);
  }
}

/** box r s A [φ ↦ (z. B) u] a (P7): a where r = s, u where φ holds, else the box. */
export function box(g: Globals, r: Val, s: Val, type: Val, sides: readonly BoxSideVal[], cap: Val): Val {
  const same = dimEq(g, r, s);
  for (const x of sides) if (holds(g.branch, x.cof)) return same ? cap : x.side();
  if (same) return cap;
  return { tag: "Box", r, s, type, sides, cap };
}

/** cap r s A [φ ↦ z. B] t (P7): t where r = s, coe s r (z. B) t where φ holds, the cap of a box, else stuck. */
export function capOf(g: Globals, r: Val, s: Val, type: Val, tubes: readonly Tube[], x: Val): Val {
  g.tick();
  if (dimEq(g, r, s)) return x;
  for (const t of tubes) if (holds(g.branch, t.cof)) return coe(g, s, r, { name: t.name, at: t.body }, x);
  const w = force(x);
  const again = madeElsewhere(g, w);
  if (again !== null) return capOf(g, r, s, type, tubes, again);
  const frame: Frame = { tag: "Cap", r, s, type, tubes };
  switch (w.tag) {
    case "Box":
      return w.cap;
    case "Neu":
      return grow(w, frame);
    case "Glued":
      return onGlued(g, w, frame);
    case "Split":
      return intoSplit(w, (y) => capOf(g, r, s, type, tubes, y));
    default:
      return internal(`cap of a ${w.tag}`);
  }
}

/** Whether a VProj or Cap frame computes in the current branch. */
function frameFires(g: Globals, f: Frame): boolean {
  if (f.tag === "VProj") return dimEq(g, f.r, I0) || dimEq(g, f.r, I1);
  if (f.tag === "Cap") return dimEq(g, f.r, f.s) || f.tubes.some((t) => holds(g.branch, t.cof));
  return false;
}
