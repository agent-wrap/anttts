/**
 * The Kan operations at V types and at composites (theory-universe.md §15,
 * §16): HV1 (hcom at V), HV2 and HV3 (coe at V, across and along its
 * dimension), HU1 (hcom at a composite) and HU2 (coe at a composite).
 *
 * A composite is `hcom s s' (Type ℓ) [φ ↦ z. B] A`, a Kan operation at a
 * universe that never computes but where s = s' or a face holds: a neutral
 * whose head is that hcom. Its elements are boxes.
 *
 * The rules read the parts of the line's type at several dimensions: the
 * V type's A, B and e, or the composite's ends, tubes and cap. At a
 * dimension where the V type or the composite computes, its parts are read
 * with the Kan types kept whole (`openKan`).
 */

import { at, internal } from "./error.ts";
import { holds } from "./cof.ts";
import { dimEq } from "./conv.ts";
import { apply, applyAll, box, capOf, defValue, equivApp, extApp, force, later, proj, vin, vproj, whnf } from "./eval.ts";
import type { Globals } from "./globals.ts";
import { levelConst } from "./level.ts";
import { coe, com, hcom } from "./kan.ts";
import { fn, type Head, type Line, type Tube, type Val } from "./value.ts";

const I0: Val = { tag: "I0" };
const I1: Val = { tag: "I1" };
const eq = (left: Val, right: Val): Val => ({ tag: "CofEq", left, right });

export type VTyVal = Val & { readonly tag: "VTy" };
type HComHead = Head & { readonly tag: "HCom" };

/** A composite: an hcom at a universe that does not compute, with nothing applied to it. */
export function compositeHead(g: Globals, v: Val): HComHead | null {
  if (v.tag !== "Neu" || v.spine.length !== 0 || v.head.tag !== "HCom") return null;
  return whnf(g, v.head.type).tag === "Type" ? v.head : null;
}

/** `f()` with V types and composites kept whole at their ends. */
function open<T>(g: Globals, f: () => T): T {
  const saved = g.openKan;
  g.openKan = true;
  try {
    return f();
  } finally {
    g.openKan = saved;
  }
}

/** How a V type or a composite kept whole computes: to A or B, to its cap, or to its tube k. */
type Unwrap = "a" | "b" | "cap" | number;

/** The step by which `v`, kept whole, computes in the current branch, and what it computes to; `null` if it does not. Call under `open`. */
function unwrapStep(g: Globals, v: Val): readonly [Unwrap, Val] | null {
  if (v.tag === "VTy") {
    if (dimEq(g, v.r, I0)) return ["a", v.a()];
    if (dimEq(g, v.r, I1)) return ["b", v.b];
    return null;
  }
  const h = compositeHead(g, v);
  if (h === null) return null;
  if (dimEq(g, h.r, h.s)) return ["cap", h.cap];
  const k = h.tubes.findIndex((t) => holds(g.branch, t.cof));
  return k < 0 ? null : [k, at(h.tubes, k).body(h.s)];
}

/**
 * The steps by which the line's type at the fresh dimension z computes,
 * read with the Kan types kept whole. A step at z is one at every w, as a
 * substitution keeps what holds; so following the same steps at w gives the
 * line's V type or composite there with its parts, also where it computes.
 */
function unwrapPath(g: Globals, line: Line, z: Val): Unwrap[] {
  return open(g, () => {
    const steps: Unwrap[] = [];
    let v = whnf(g, line.at(z));
    for (let s = unwrapStep(g, v); s !== null; s = unwrapStep(g, v)) {
      steps.push(s[0]);
      v = whnf(g, s[1]);
    }
    return steps;
  });
}

/** What `v`, kept whole, computes to by the step, or `null` where that step does not apply. Call under `open`. */
function applyStep(g: Globals, v: Val, step: Unwrap): Val | null {
  if (v.tag === "VTy") {
    if (step === "a" && dimEq(g, v.r, I0)) return v.a();
    if (step === "b" && dimEq(g, v.r, I1)) return v.b;
    return null;
  }
  const h = compositeHead(g, v);
  if (h === null) return null;
  if (step === "cap") return dimEq(g, h.r, h.s) ? h.cap : null;
  if (typeof step !== "number") return null;
  const t = h.tubes[step];
  return t !== undefined && holds(g.branch, t.cof) ? t.body(h.s) : null;
}

/** The line's type at w, kept whole, after the steps. */
function follow(g: Globals, line: Line, w: Val, steps: readonly Unwrap[]): Val {
  return open(g, () => {
    let v = whnf(g, line.at(w));
    for (const step of steps) {
      const next = applyStep(g, v, step);
      if (next === null) return internal("a line of types computes at one of its dimensions in another way than at a fresh one");
      v = whnf(g, next);
    }
    return v;
  });
}

/** The V type of a line at w, with its parts. */
function vAt(g: Globals, line: Line, steps: readonly Unwrap[], w: Val): VTyVal {
  const v = follow(g, line, w, steps);
  return v.tag === "VTy" ? v : internal(`a line of V types is a ${v.tag} at one of its dimensions`);
}

/** The composite of a line at w, with its parts. */
function compositeAt(g: Globals, line: Line, steps: readonly Unwrap[], w: Val): HComHead {
  const v = follow(g, line, w, steps);
  return compositeHead(g, v) ?? internal(`a line of composites is a ${v.tag} at one of its dimensions`);
}

const renamed = (tubes: readonly Tube[], name: string): Tube[] => tubes.map((t) => ({ cof: t.cof, name, body: t.body }));

// ---------------------------------------------------------------- V

/**
 * HV1: hcom r s (V x A B e) [φ ↦ z. t] t₀ =
 *   vin x (O s) (hcom r s B [φ ↦ y. vproj t | x = 0 ↦ y. e.0 (O y) | x = 1 ↦ y. hcom r y B [φ ↦ z. t] t₀] (vproj t₀)),
 * with O w = hcom r w A [φ ↦ z. t] t₀ under x = 0.
 */
export function hcomV(g: Globals, r: Val, s: Val, ty: VTyVal, tubes: readonly Tube[], cap: Val): Val {
  const x = ty.r;
  const inner = renamed(tubes, "z");
  const o = (w: Val): Val => hcom(g, r, w, ty.a(), inner, cap);
  const down = (v: Val): Val => vproj(g, x, ty.a, ty.b, ty.e, v);
  const outer: Tube[] = [
    ...tubes.map((t) => ({ cof: t.cof, name: "y", body: (y: Val) => down(t.body(y)) })),
    { cof: eq(x, I0), name: "y", body: (y) => equivApp(g, ty.e(), o(y)) },
    { cof: eq(x, I1), name: "y", body: (y) => hcom(g, r, y, ty.b, inner, cap) },
  ];
  return vin(g, x, ty.a, ty.b, ty.e, () => o(s), hcom(g, r, s, ty.b, outer, down(cap)));
}

/** coe r s along a line of V types; `generic` is its type at the fresh dimension `z` (15.4: along when the V type's dimension is z). */
export function coeV(g: Globals, r: Val, s: Val, line: Line, u: Val, generic: VTyVal, z: Val): Val {
  const steps = unwrapPath(g, line, z);
  const parts = (w: Val): VTyVal => vAt(g, line, steps, w);
  const lineB = (name: string): Line => ({ name, at: (w) => parts(w).b });
  const lineA = (name: string): Line => ({ name, at: (w) => parts(w).a() });
  if (!dimEq(g, generic.r, z)) {
    // HV2, across: the dimension j does not move
    const j = generic.r;
    const atR = parts(r);
    const atS = parts(s);
    const tubes: Tube[] = [
      { cof: eq(j, I0), name: "z", body: (y) => coe(g, y, s, lineB("w"), equivApp(g, parts(y).e(), coe(g, r, y, lineA("w"), u))) },
      { cof: eq(j, I1), name: "z", body: (y) => coe(g, y, s, lineB("w"), coe(g, r, y, lineB("w"), u)) },
    ];
    const down = coe(g, r, s, lineB("z"), vproj(g, j, atR.a, atR.b, atR.e, u));
    return vin(g, j, atS.a, atS.b, atS.e, () => coe(g, r, s, lineA("z"), u), hcom(g, r, s, atS.b, tubes, down));
  }
  // HV3, along
  const atR = parts(r);
  const n = later(g, () => coe(g, r, s, lineB("z"), vproj(g, r, atR.a, atR.b, atR.e, u)));
  if (dimEq(g, s, I1)) return n;
  const atS = parts(s);
  // under s = 0: the fiber of e(s).0 over N, its contraction C, and O, the point of it
  const o = (): Val => {
    const e = atS.e();
    const fiber = applyAll(g, defValue(g, "Prim.Fiber", [levelConst(0)]), [atS.a(), atS.b, proj(g, e, "0"), n]);
    const c = apply(g, proj(g, e, "1"), n);
    const center = proj(g, c, "0");
    const refl: Val = { tag: "ELam", name: "_", body: fn(() => n) };
    const q: Val = { tag: "Rec", fields: [["0", u], ["1", refl]] };
    const tubes: Tube[] = [
      { cof: eq(r, I0), name: "y", body: (y) => extApp(g, apply(g, proj(g, c, "1"), q), [y]) },
      { cof: eq(r, I1), name: "y", body: () => center },
    ];
    return hcom(g, I1, I0, fiber, tubes, center);
  };
  const p = hcom(g, I1, s, atS.b, [
    { cof: eq(r, I0), name: "y", body: () => n },
    { cof: eq(r, s), name: "y", body: () => n },
    { cof: eq(s, I0), name: "y", body: (y) => extApp(g, proj(g, o(), "1"), [y]) },
  ], n);
  return vin(g, s, atS.a, atS.b, atS.e, () => proj(g, o(), "0"), p);
}

// ---------------------------------------------------------------- composites

/** A tube of a composite, as a line of types. */
const tubeLine = (t: Tube): Line => ({ name: t.name, at: t.body });

/**
 * HU1: hcom r r' (hcom s s' (Type) [φ ↦ z. B] A) [ψ ↦ y. t] t₀ =
 *   box s s' A [φ ↦ (z. B) (P r')] Q, with P w = hcom r w B(s') [ψ ↦ w. t] t₀ and
 *   Q = hcom r r' A [ψ ↦ y. cap t | φ ↦ y. coe s' s (z. B) (P y) | s = s' ↦ y. hcom r y A [ψ ↦ w. t] t₀] (cap t₀).
 */
export function hcomComposite(g: Globals, r: Val, r2: Val, ty: HComHead, tubes: readonly Tube[], t0: Val): Val {
  const s = ty.r;
  const s2 = ty.s;
  const a = ty.cap;
  const capT = (x: Val): Val => capOf(g, s, s2, a, renamed(ty.tubes, "z"), x);
  const inner = renamed(tubes, "w");
  const fill = (k: number, w: Val): Val => hcom(g, r, w, at(ty.tubes, k).body(s2), inner, t0);
  const q = hcom(g, r, r2, a, [
    ...tubes.map((t) => ({ cof: t.cof, name: "y", body: (y: Val) => capT(t.body(y)) })),
    ...ty.tubes.map((b, k) => ({ cof: b.cof, name: "y", body: (y: Val) => coe(g, s2, s, { name: "z", at: b.body }, fill(k, y)) })),
    { cof: eq(s, s2), name: "y", body: (y) => hcom(g, r, y, a, inner, t0) },
  ], capT(t0));
  const sides = ty.tubes.map((b, k) => ({ cof: b.cof, name: b.name, tube: b.body, side: () => fill(k, r2) }));
  return box(g, s, s2, a, sides, q);
}

/** The DNF clauses of φ that do not mention x, `x = x` ignored (16.2), as a cofibration. */
export function forAll(g: Globals, phi: Val, x: Val): Val {
  const isX = (d: Val): boolean => {
    const w = force(d);
    return w.tag === "Neu" && w.head.tag === "Var" && w.spine.length === 0 && x.tag === "Neu" && x.head.tag === "Var" && w.head.level === x.head.level;
  };
  const same = (a: Val, b: Val): boolean => {
    const u = force(a);
    const v = force(b);
    if (u.tag === "I0" || u.tag === "I1") return v.tag === u.tag;
    return u.tag === "Neu" && v.tag === "Neu" && u.head.tag === "Var" && v.head.tag === "Var" && u.head.level === v.head.level;
  };
  const w = force(phi);
  switch (w.tag) {
    case "CofAnd":
    case "CofOr":
      return { tag: w.tag, left: forAll(g, w.left, x), right: forAll(g, w.right, x) };
    case "CofEq":
      if (same(w.left, w.right)) return { tag: "CofTop" };
      if (isX(w.left) || isX(w.right)) return { tag: "CofBot" };
      return w;
    default:
      return w;
  }
}

/** HU2: coe r r' along a line of composites (theory-universe.md 16.3); `generic` is its composite at the fresh dimension `z`. */
export function coeComposite(g: Globals, r: Val, r2: Val, line: Line, m: Val, generic: HComHead, z: Val): Val {
  const steps = unwrapPath(g, line, z);
  const parts = (w: Val): HComHead => compositeAt(g, line, steps, w);
  const lineA: Line = { name: line.name, at: (w) => parts(w).cap };
  const tubeAt = (k: number, w: Val): Line => {
    const t = at(parts(w).tubes, k);
    return { name: t.name, at: t.body };
  };
  const atR = parts(r);
  const atR2 = parts(r2);
  const n = generic.tubes.length;
  const all = generic.tubes.map((t) => forAll(g, t.cof, z));
  const delta = forAll(g, eq(generic.r, generic.s), z);
  // the line x ↦ B(x)(σ'(x)) of tube k, along which M moves where the face holds at every x
  const farLine = (k: number): Line => ({ name: line.name, at: (x) => tubeAt(k, x).at(parts(x).s) });
  const cTubes = atR.tubes;
  const o = (w: Val): Val =>
    hcom(
      g,
      atR.s,
      w,
      atR.cap,
      cTubes.map((t) => ({ cof: t.cof, name: "z", body: (v: Val) => coe(g, v, atR.r, tubeLine(t), coe(g, atR.s, v, tubeLine(t), m)) })),
      capOf(g, atR.r, atR.s, atR.cap, cTubes, m),
    );
  const p = later(g, () =>
    hcom(g, r, r2, atR2.cap, [
      ...all.map((cof, k) => ({
        cof,
        name: line.name,
        body: (x: Val) => {
          const px = parts(x);
          return coe(g, x, r2, lineA, coe(g, px.s, px.r, tubeAt(k, x), coe(g, r, x, farLine(k), m)));
        },
      })),
      { cof: delta, name: line.name, body: (x) => coe(g, x, r2, lineA, coe(g, r, x, lineA, m)) },
    ], coe(g, r, r2, lineA, o(atR.r))),
  );
  if (atR2.tubes.length !== n) return internal("a line of composites has another number of tubes at one of its dimensions");
  const t = atR2.r;
  const t2 = atR2.s;
  const q = (k: number, w: Val): Val => {
    const d = tubeLine(at(atR2.tubes, k));
    return hcom(g, t, w, d.at(w), [
      ...all.map((cof, l) => ({
        cof,
        name: "z",
        body: (v: Val) => coe(g, v, w, d, coe(g, t2, v, d, coe(g, r, r2, farLine(l), m))),
      })),
      { cof: eq(r, r2), name: "z", body: (v) => coe(g, v, w, d, coe(g, t2, v, d, m)) },
    ], coe(g, t, w, d, p));
  };
  const h = hcom(g, t, t2, atR2.cap, [
    ...atR2.tubes.map((tb, k) => ({ cof: tb.cof, name: "z", body: (v: Val) => coe(g, v, t, tubeLine(tb), q(k, v)) })),
    { cof: eq(r, r2), name: "z", body: (v) => o(v) },
  ], p);
  const sides = atR2.tubes.map((tb, k) => ({ cof: tb.cof, name: tb.name, tube: tb.body, side: () => q(k, t2) }));
  return box(g, t, t2, atR2.cap, sides, h);
}

export { com };
