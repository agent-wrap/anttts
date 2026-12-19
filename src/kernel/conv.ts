/**
 * Conversion: whether two values are definitionally equal (theory.md J3; core.md
 * "Definitional, in one list"). It is TYPED: the type decides η (Π, records,
 * extension types, subtypes, and E5 for empty types), and neutral spines are
 * compared argument by argument at the types their heads give them.
 *
 * It stands in the current branch: two dimensions are equal when they have
 * one representative there, two cofibrations when each entails the other,
 * two proofs always. A comparison under a hypothesis φ runs once per clause
 * of φ (`underCof`).
 */

import { at, GiveUp } from "./error.ts";
import { clauses, cofEquiv, dimKey, holds } from "./cof.ts";
import { levelEq, type Level } from "./level.ts";
import {
  apply,
  applyAll,
  defValue,
  elimFrame,
  evaluate,
  extApp,
  extFaces,
  extFamily,
  force,
  inst,
  outS,
  pickFace,
  capOf,
  proj,
  refire,
  vproj,
  whnf,
} from "./eval.ts";
import {
  conFieldType,
  dataFormerType,
  dataView,
  elimType,
  frameType,
  headType,
  isEmptyDecl,
  neutralType,
  recordFields,
  recordFormerType,
} from "./data.ts";
import { compositeHead } from "./universe.ts";
import type { Globals } from "./globals.ts";
import { INTERVAL, PRF, variable, type ExtVal, type Frame, type Head, type Line, type Tube, type Val } from "./value.ts";

/** The steps that an attempt may take before it gives up. */
const ATTEMPT = 1 << 12;

const levelsEq = (a: readonly Level[], b: readonly Level[]): boolean =>
  a.length === b.length && a.every((l, k) => levelEq(l, at(b, k)));

/** Whether `f` holds under φ: in every clause of φ relative to the current branch (none: it holds). */
export function underCof(g: Globals, phi: Val, f: () => boolean): boolean {
  return clauses(g, g.branch, phi).every((c) => g.withBranch(c.branch, f));
}

/**
 * Whether two values are one value without computing anything: the same
 * object, one variable, or closures of one term in one environment (AnTT's
 * `same`, which its hash-consed values give for free). Such values are equal
 * in every branch, so conversion answers yes at once instead of comparing
 * the closures' bodies again. Environments are looked at only shallowly.
 */
function same(a: Val, b: Val, deep = true): boolean {
  if (a === b) return true;
  if (a.tag === "Thunk" || b.tag === "Thunk") return false;
  if (a.tag === "Neu" && b.tag === "Neu") {
    return a.head.tag === "Var" && b.head.tag === "Var" && a.head.level === b.head.level && a.spine.length === 0 && b.spine.length === 0;
  }
  if (!deep) return false;
  if ((a.tag === "Lam" && b.tag === "Lam") || (a.tag === "ELam" && b.tag === "ELam")) {
    const x = a.body;
    const y = b.body;
    if (x.tag !== "Term" || y.tag !== "Term" || x.body !== y.body) return false;
    if (a.tag === "Lam" && b.tag === "Lam" && a.sort !== b.sort && (a.sort.tag === "Prf" || a.sort.tag !== b.sort.tag)) return false;
    const lx = x.scope.levels;
    const ly = y.scope.levels;
    if (lx !== ly && (lx === null || ly === null || !levelsEq(lx, ly))) return false;
    const ex = x.scope.env;
    const ey = y.scope.env;
    return ex.length === ey.length && ex.every((v, k) => same(v, at(ey, k), false));
  }
  return false;
}

/** Two dimensions are equal in the branch when they have one representative. */
export function dimEq(g: Globals, r: Val, s: Val): boolean {
  return g.branch.find(dimKey(r)) === g.branch.find(dimKey(s));
}

/** n fresh dimension variables from level `depth` on. */
export function freshDims(depth: number, n: number): Val[] {
  return Array.from({ length: n }, (_, k) => variable(depth + k, INTERVAL));
}

/** The disjunction of an extension type's faces at r̄. */
function extCover(g: Globals, e: ExtVal, dims: readonly Val[]): Val {
  return extFaces(g, e, dims).reduce<Val>((acc, f) => ({ tag: "CofOr", left: acc, right: f.cof }), { tag: "CofBot" });
}

/** a ≡ b : ty, with `depth` variables in scope. */
export function conv(g: Globals, depth: number, ty: Val, a: Val, b: Val): boolean {
  // A constructor's last field is compared in this loop, not by recursion, so
  // that a long chain such as a large numeral does not exhaust the stack.
  let next: Step = { ty, a, b };
  for (;;) {
    if (same(force(next.a), force(next.b))) return true;
    const r = convStep(g, depth, next.ty, next.a, next.b);
    if (typeof r === "boolean") return r;
    next = r;
  }
}

/** What is left to compare: the answer, or one more comparison at the same depth. */
type Step = { readonly ty: Val; readonly a: Val; readonly b: Val };

function convStep(g: Globals, depth: number, ty: Val, a: Val, b: Val): boolean | Step {
  g.tick();
  const t = whnf(g, ty);
  switch (t.tag) {
    case "Pi": {
      const dom = whnf(g, t.dom);
      if (dom.tag === "PrfTy") {
        return underCof(g, dom.cof, () => conv(g, depth, inst(g, t.cod, PRF), apply(g, a, PRF), apply(g, b, PRF)));
      }
      const x = variable(depth, dom);
      return conv(g, depth + 1, inst(g, t.cod, x), apply(g, a, x), apply(g, b, x));
    }
    case "ExtTy": {
      const dims = freshDims(depth, t.names.length);
      return conv(g, depth + dims.length, extFamily(g, t, dims), extApp(g, a, dims), extApp(g, b, dims));
    }
    case "SubTy":
      return conv(g, depth, t.type, outS(g, a, t), outS(g, b, t));
    case "PrfTy":
      return true;
    case "I":
      return dimEq(g, a, b);
    case "F":
      return cofEquiv(g, g.branch, a, b);
    case "Type":
      return convTy(g, depth, a, b);
    case "RecTy":
    case "Former": {
      const fields = recordFields(g, t);
      if (fields !== null) {
        const earlier: Val[] = [];
        return fields.names.every((name, k) => {
          const fa = proj(g, a, name);
          const ok = conv(g, depth, fields.type(k, earlier), fa, proj(g, b, name));
          earlier.push(fa);
          return ok;
        });
      }
      const view = dataView(g, t);
      if (view !== null && isEmptyDecl(view.data)) return true;
      return convHead(g, depth, t, a, b);
    }
    case "VTy": {
      // η at a V type: equal projections to B, and equal at A where r = 0
      const down = (v: Val): Val => vproj(g, t.r, t.a, t.b, t.e, v);
      if (!conv(g, depth, t.b, down(a), down(b))) return false;
      return underCof(g, { tag: "CofEq", left: t.r, right: { tag: "I0" } }, () => conv(g, depth, t, a, b));
    }
    case "Neu": {
      // η at a composite: equal caps at A, and equal under each tube's face
      const h = compositeHead(g, t);
      if (h === null) return convHead(g, depth, t, a, b);
      const cap = (v: Val): Val => capOf(g, h.r, h.s, h.cap, h.tubes, v);
      if (!conv(g, depth, h.cap, cap(a), cap(b))) return false;
      return h.tubes.every((tube) => underCof(g, tube.cof, () => conv(g, depth, t, a, b)));
    }
    default:
      return convHead(g, depth, t, a, b);
  }
}

/** A ≡ B as types (or pretypes, or binder sorts). */
export function convTy(g: Globals, depth: number, a: Val, b: Val): boolean {
  g.tick();
  if (same(force(a), force(b))) return true;
  const pair = unfold(g, depth, a, b);
  if (pair === true) return true;
  const [x, y] = pair;
  switch (x.tag) {
    case "Type":
      return y.tag === "Type" && levelEq(x.level, y.level);
    case "I":
    case "F":
      return y.tag === x.tag;
    case "PrfTy":
      return y.tag === "PrfTy" && cofEquiv(g, g.branch, x.cof, y.cof);
    case "Pi": {
      if (y.tag !== "Pi" || !convTy(g, depth, x.dom, y.dom)) return false;
      const dom = whnf(g, x.dom);
      if (dom.tag === "PrfTy") return underCof(g, dom.cof, () => convTy(g, depth, inst(g, x.cod, PRF), inst(g, y.cod, PRF)));
      const v = variable(depth, dom);
      return convTy(g, depth + 1, inst(g, x.cod, v), inst(g, y.cod, v));
    }
    case "ExtTy": {
      if (y.tag !== "ExtTy" || x.names.length !== y.names.length) return false;
      const dims = freshDims(depth, x.names.length);
      const inner = depth + dims.length;
      const family = extFamily(g, x, dims);
      if (!convTy(g, inner, family, extFamily(g, y, dims))) return false;
      const cover = extCover(g, x, dims);
      if (!cofEquiv(g, g.branch, cover, extCover(g, y, dims))) return false;
      return underCof(g, cover, () => {
        const u = pickFace(g, extFaces(g, x, dims));
        const w = pickFace(g, extFaces(g, y, dims));
        return u !== null && w !== null && conv(g, inner, family, u, w);
      });
    }
    case "SubTy":
      return (
        y.tag === "SubTy" &&
        convTy(g, depth, x.type, y.type) &&
        cofEquiv(g, g.branch, x.cof, y.cof) &&
        underCof(g, x.cof, () => conv(g, depth, x.type, x.bdry(), y.bdry()))
      );
    case "RecTy": {
      if (y.tag !== "RecTy" || x.names.length !== y.names.length) return false;
      if (!x.names.every((n, k) => n === y.names[k])) return false;
      const fx = recordFields(g, x);
      const fy = recordFields(g, y);
      if (fx === null || fy === null) return false;
      const vars: Val[] = [];
      return x.names.every((_, k) => {
        const ta = fx.type(k, vars);
        const ok = convTy(g, depth + k, ta, fy.type(k, vars));
        vars.push(variable(depth + k, ta));
        return ok;
      });
    }
    case "Former": {
      if (y.tag !== "Former" || x.kind !== y.kind || x.name !== y.name) return false;
      if (!levelsEq(x.levels, y.levels) || x.args.length !== y.args.length) return false;
      return convArgs(g, depth, formerType(g, x), x.args, y.args) !== null;
    }
    case "Neu":
      return y.tag === "Neu" && convNeutral(g, depth, x, y);
    case "VTy":
      return (
        y.tag === "VTy" &&
        dimEq(g, x.r, y.r) &&
        convTy(g, depth, x.b, y.b) &&
        underCof(g, { tag: "CofEq", left: x.r, right: { tag: "I0" } }, () => {
          const a = x.a();
          if (!convTy(g, depth, a, y.a())) return false;
          const equiv = applyAll(g, defValue(g, "Prim.Equiv", [{ base: 0, terms: [] }]), [a, x.b]);
          return conv(g, depth, equiv, x.e(), y.e());
        })
      );
    default:
      return false;
  }
}

function formerType(g: Globals, f: Val & { tag: "Former" }): Val {
  switch (f.kind) {
    case "data": {
      const ref = g.sort(f.name);
      return ref === undefined ? { tag: "Type", level: { base: 0, terms: [] } } : dataFormerType(g, ref.data, ref.sort, f.levels);
    }
    case "record":
      return recordFormerType(g, f.name, f.levels);
    case "elim":
      return elimType(g, f.name, f.levels);
  }
}

/**
 * Compares arguments one by one at the domains of a Π type; on success
 * returns the type that remains.
 */
function convArgs(g: Globals, depth: number, ty: Val, as: readonly Val[], bs: readonly Val[]): Val | null {
  let t = ty;
  for (let k = 0; k < as.length; k++) {
    const p = whnf(g, t);
    if (p.tag !== "Pi") return null;
    const a = at(as, k);
    if (!conv(g, depth, p.dom, a, at(bs, k))) return null;
    t = inst(g, p.cod, a);
  }
  return t;
}

/**
 * Controlled δ (Δ1.2): two calls of one definition are compared by their
 * spines before either is unfolded; otherwise the later definition is
 * unfolded first. Stuck values that compute in the current branch are
 * computed. Returns the two head forms, or `true` if the spines matched.
 */
function unfold(g: Globals, depth: number, a: Val, b: Val): readonly [Val, Val] | true {
  let x = force(a);
  let y = force(b);
  for (;;) {
    g.tick();
    if (x.tag === "Glued" && y.tag === "Glued") {
      // An attempt's no is never the answer: the two sides are unfolded after it. So an attempt
      // may give up, and does after ATTEMPT steps (with what is left of the attempt it is in);
      // otherwise a no is paid for again at each layer below it, and two different Church
      // numerals took time exponential in their depth.
      if (x.name === y.name && levelsEq(x.levels, y.levels) && x.spine.length === y.spine.length) {
        const head = defValue(g, x.name, x.levels);
        const outer = g.attemptUntil;
        g.attemptUntil = Math.min(outer, g.steps + ATTEMPT);
        try {
          if (convSpine(g, depth, defType(g, x.name, x.levels), head, x.spine, y.spine) !== null) return true;
        } catch (e) {
          // the attempt around this one may have run out too: its next step gives up again
          if (!(e instanceof GiveUp)) throw e;
        } finally {
          g.attemptUntil = outer;
        }
      }
      const ox = g.def(x.name)?.order ?? 0;
      const oy = g.def(y.name)?.order ?? 0;
      const ux = ox >= oy;
      const uy = oy >= ox;
      if (ux) x = force(x.unfolded.get());
      if (uy) y = force(y.unfolded.get());
    } else if (x.tag === "Glued") {
      x = force(x.unfolded.get());
    } else if (y.tag === "Glued") {
      y = force(y.unfolded.get());
    } else {
      const rx = refire(g, x);
      const ry = refire(g, y);
      if (rx === null && ry === null) return [x, y];
      if (rx !== null) x = force(rx);
      if (ry !== null) y = force(ry);
    }
  }
}

function defType(g: Globals, name: string, levels: readonly Level[]): Val {
  const d = g.def(name);
  return d === undefined ? { tag: "Type", level: { base: 0, terms: [] } } : evaluate(g, { env: [], levels }, d.type);
}

/** Elements of a type with no η: constructors fieldwise, neutrals by their heads and spines. */
function convHead(g: Globals, depth: number, ty: Val, a: Val, b: Val): boolean | Step {
  const pair = unfold(g, depth, a, b);
  if (pair === true) return true;
  const [x, y] = pair;
  if (x.tag === "Con" && y.tag === "Con") {
    if (x.sort !== y.sort || x.con !== y.con || x.args.length !== y.args.length) return false;
    // a path constructor that no face reduces: the same dimensions too (its parameters are the type's)
    const xd = x.path?.dims ?? [];
    const yd = y.path?.dims ?? [];
    if (xd.length !== yd.length || !xd.every((r, k) => dimEq(g, r, at(yd, k)))) return false;
    const view = dataView(g, ty);
    const ref = g.con(x.sort, x.con);
    if (view === null || ref === undefined) return false;
    const fieldType = (k: number): Val => conFieldType(g, view.data, view.levels, ref.decl, view.params, x.args, k);
    const last = x.args.length - 1;
    for (let k = 0; k < last; k++) if (!conv(g, depth, fieldType(k), at(x.args, k), at(y.args, k))) return false;
    return last < 0 ? true : { ty: fieldType(last), a: at(x.args, last), b: at(y.args, last) };
  }
  if (x.tag === "Neu" && y.tag === "Neu") return convNeutral(g, depth, x, y);
  if (isType(x) && isType(y)) return convTy(g, depth, x, y);
  return false;
}

/** Values that are types: in a universe they are compared as types. */
function isType(v: Val): boolean {
  return ["Former", "Pi", "RecTy", "Type", "ExtTy", "SubTy", "VTy"].includes(v.tag);
}

/** Whether two heads are equal: one variable, one constant, or one Kan operation at equal parts. */
function sameHead(g: Globals, depth: number, a: Head, b: Head): boolean {
  switch (a.tag) {
    case "Var":
      return b.tag === "Var" && a.level === b.level;
    case "Const":
      return b.tag === "Const" && a.name === b.name && levelsEq(a.levels, b.levels);
    case "Coe":
    case "FCoe":
      return (
        b.tag === a.tag &&
        dimEq(g, a.r, b.r) &&
        dimEq(g, a.s, b.s) &&
        sameLine(g, depth, a.line, b.line) &&
        conv(g, depth, a.line.at(a.r), a.arg, b.arg)
      );
    case "TCoe": {
      if (b.tag !== "TCoe" || !dimEq(g, a.r, b.r) || !dimEq(g, a.s, b.s) || !sameLine(g, depth, a.line, b.line)) return false;
      // the indices, compared as the arguments of the type they give the argument
      const start = a.line.at(a.r);
      const ty = applyAll(g, start, a.indices);
      return a.indices.length === b.indices.length && convTy(g, depth, ty, applyAll(g, start, b.indices)) && conv(g, depth, ty, a.arg, b.arg);
    }
    case "HCom": {
      if (b.tag !== "HCom" || !dimEq(g, a.r, b.r) || !dimEq(g, a.s, b.s) || !convTy(g, depth, a.type, b.type)) return false;
      if (!conv(g, depth, a.type, a.cap, b.cap)) return false;
      // the tubes as partial elements: over the same face, and equal wherever it holds
      const cover = (ts: readonly Tube[]): Val => ts.reduce<Val>((acc, t) => ({ tag: "CofOr", left: acc, right: t.cof }), { tag: "CofBot" });
      const phi = cover(a.tubes);
      if (!cofEquiv(g, g.branch, phi, cover(b.tubes))) return false;
      const y = variable(depth, INTERVAL);
      return underCof(g, phi, () => {
        const u = a.tubes.find((t) => holds(g.branch, t.cof));
        const w = b.tubes.find((t) => holds(g.branch, t.cof));
        return u !== undefined && w !== undefined && conv(g, depth + 1, a.type, u.body(y), w.body(y));
      });
    }
  }
}

/** Two lines are equal at a fresh dimension (as types, or as sorts at their parameters). */
function sameLine(g: Globals, depth: number, a: Line, b: Line): boolean {
  const z = variable(depth, INTERVAL);
  return convTy(g, depth + 1, a.at(z), b.at(z));
}

function convNeutral(g: Globals, depth: number, a: Val & { tag: "Neu" }, b: Val & { tag: "Neu" }): boolean {
  if (a.spine.length === b.spine.length && sameHead(g, depth, a.head, b.head)) {
    const head: Val = { tag: "Neu", head: a.head, spine: [] };
    if (convSpine(g, depth, headType(g, a.head), head, a.spine, b.spine) !== null) return true;
  }
  // All elements of an empty type are equal (its η), so two eliminations of
  // one are compared from the eliminator on, whatever their subjects (E5).
  const ka = lastEmptyElim(g, a.spine);
  const kb = lastEmptyElim(g, b.spine);
  if (ka < 0 || kb < 0 || a.spine.length - ka !== b.spine.length - kb) return false;
  const subject: Val & { tag: "Neu" } = { tag: "Neu", head: a.head, spine: a.spine.slice(0, ka) };
  const ty = neutralType(g, subject);
  return ty !== null && convSpine(g, depth, ty, subject, a.spine.slice(ka), b.spine.slice(kb)) !== null;
}

/** The position of the last frame that eliminates an element of an empty data type, or −1. */
function lastEmptyElim(g: Globals, spine: readonly Frame[]): number {
  for (let k = spine.length - 1; k >= 0; k--) {
    const f = at(spine, k);
    if (f.tag !== "Elim") continue;
    const data = g.sort(f.sort)?.data;
    if (data !== undefined && isEmptyDecl(data)) return k;
  }
  return -1;
}

/** Whether two frames on one head are equal, given the type of what they stand on. */
function convFrame(g: Globals, depth: number, ty: Val, fa: Frame, fb: Frame): boolean {
  switch (fa.tag) {
    case "App": {
      if (fb.tag !== "App") return false;
      const p = whnf(g, ty);
      return p.tag === "Pi" && conv(g, depth, p.dom, fa.arg, fb.arg);
    }
    case "Proj":
      return fb.tag === "Proj" && fa.field === fb.field;
    case "Elim":
      return (
        fb.tag === "Elim" &&
        fa.sort === fb.sort &&
        levelsEq(fa.levels, fb.levels) &&
        fa.args.length === fb.args.length &&
        convArgs(g, depth, elimType(g, fa.sort, fa.levels), fa.args, fb.args) !== null
      );
    case "ExtApp":
      return fb.tag === "ExtApp" && fa.dims.length === fb.dims.length && fa.dims.every((r, k) => dimEq(g, r, at(fb.dims, k)));
    case "OutS":
      return fb.tag === "OutS";
    case "VProj":
      return fb.tag === "VProj" && dimEq(g, fa.r, fb.r);
    case "Cap":
      return fb.tag === "Cap" && dimEq(g, fa.r, fb.r) && dimEq(g, fa.s, fb.s);
  }
}

/**
 * Compares two spines on a common head of type `ty`, frame by frame, each
 * at the type the head has at that point. Returns the type at the end, or
 * `null` if they differ.
 */
function convSpine(
  g: Globals,
  depth: number,
  ty: Val,
  head: Val,
  as: readonly Frame[],
  bs: readonly Frame[],
): Val | null {
  let t = ty;
  let cur = head;
  for (let k = 0; k < as.length; k++) {
    const fa = at(as, k);
    if (!convFrame(g, depth, t, fa, at(bs, k))) return null;
    const next = frameType(g, t, cur, fa);
    if (next === null) return null;
    t = next;
    cur = elimFrame(g, cur, fa);
  }
  return t;
}
