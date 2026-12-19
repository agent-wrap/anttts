import { describe, expect, test } from "bun:test";
import { Kernel } from "../src/kernel/kernel.ts";
import { levelConst, levelParam } from "../src/kernel/level.ts";
import { PRELUDE } from "../src/kernel/prelude.ts";
import { app, arrow, def, lam, pi, type, v, type Term } from "../src/kernel/term.ts";

const L0 = levelConst(0);
const Nat: Term = { tag: "DataTy", sort: "Nat", levels: [] };
const zero: Term = { tag: "Con", sort: "Nat", con: "zero", args: [] };
const suc = (n: Term): Term => ({ tag: "Con", sort: "Nat", con: "suc", args: [n] });
const the = (ty: Term, t: Term): Term => ({ tag: "The", type: ty, term: t });

function withNat(): Kernel {
  const k = new Kernel();
  const r = k.addData({
    levelParams: [],
    universe: L0,
    params: [],
    sorts: [{ name: "Nat", indices: [] }],
    cons: [
      { name: "zero", sort: 0, fields: [], indices: [], dims: [], faces: [] },
      { name: "suc", sort: 0, fields: [{ tag: "rec", name: "n", doms: [], sort: 0, indices: [] }], indices: [], dims: [], faces: [] },
    ],
  });
  expect(r).toEqual({ ok: true });
  return k;
}

// add = λ m n. elim Nat {0} (λ _. Nat) n (λ _ ih. suc ih) m
const add: Term = lam("m", lam("n", app(
  { tag: "Elim", sort: "Nat", levels: [L0] },
  lam("_", Nat),
  v(0),
  lam("p", lam("ih", suc(v(0)))),
  v(1),
)));

describe("the built-ins", () => {
  test("Fiber, IsContr and Equiv pass the door under other names", () => {
    const k = new Kernel();
    for (const d of PRELUDE) {
      expect(k.addDefinition({ name: `${d.name}Again`, levelParams: ["ℓ"], type: d.type, body: d.body })).toEqual({ ok: true });
    }
  });
});

describe("kernel", () => {
  test("identity at every level", () => {
    const k = new Kernel();
    const a = levelParam(0);
    expect(k.addDefinition({
      name: "id", levelParams: ["a"],
      type: pi("A", type(a), arrow(v(0), v(0))),
      body: lam("A", lam("x", v(0))),
    })).toEqual({ ok: true });
  });

  test("addition computes: 2 + 1 = 3 by conversion", () => {
    const k = withNat();
    expect(k.addDefinition({ name: "add", levelParams: [], type: arrow(Nat, arrow(Nat, Nat)), body: add })).toEqual({ ok: true });
    // P : Nat → Type 0, p : P 3 ⊢ p : P (add 2 1)
    const three = suc(suc(suc(zero)));
    const sum = app(def("add"), suc(suc(zero)), suc(zero));
    const ty = pi("P", arrow(Nat, type(L0)), arrow(app(v(0), three), app(v(0), sum)));
    expect(k.addDefinition({ name: "t", levelParams: [], type: ty, body: lam("P", lam("p", v(0))) })).toEqual({ ok: true });
    const bad = pi("P", arrow(Nat, type(L0)), arrow(app(v(0), three), app(v(0), suc(sum))));
    const r = k.addDefinition({ name: "u", levelParams: [], type: bad, body: lam("P", lam("p", v(0))) });
    expect(r.ok ? "" : r.kind).toBe("TypeMismatch");
  });

  test("record η and the unit type", () => {
    const k = withNat();
    const Pair: Term = { tag: "RecTy", fields: [{ name: "fst", type: Nat }, { name: "snd", type: Nat }] };
    // λ p. record {fst = p.fst; snd = p.snd} : Pair → Pair, and that it equals λ p. p
    const eta: Term = lam("p", { tag: "Rec", fields: [
      { name: "fst", value: { tag: "Proj", term: v(0), field: "fst" } },
      { name: "snd", value: { tag: "Proj", term: v(0), field: "snd" } },
    ] });
    expect(k.addDefinition({ name: "eta", levelParams: [], type: arrow(Pair, Pair), body: eta })).toEqual({ ok: true });
    const F = arrow(Pair, Pair);
    const ty = pi("P", arrow(F, type(L0)), arrow(app(v(0), def("eta")), app(v(0), the(F, lam("p", v(0))))));
    expect(k.addDefinition({ name: "etaEq", levelParams: [], type: ty, body: lam("P", lam("x", v(0))) })).toEqual({ ok: true });
    const Unit: Term = { tag: "RecTy", fields: [] };
    const uty = pi("P", arrow(Unit, type(L0)), pi("a", Unit, pi("b", Unit, arrow(app(v(2), v(1)), app(v(2), v(0))))));
    expect(k.addDefinition({ name: "unit", levelParams: [], type: uty, body: lam("P", lam("a", lam("b", lam("x", v(0))))) })).toEqual({ ok: true });
  });

  test("refusals", () => {
    const k = withNat();
    const kind = (r: ReturnType<Kernel["addDefinition"]>) => (r.ok ? "ok" : r.kind);
    expect(kind(k.addDefinition({ name: "x", levelParams: [], type: Nat, body: lam("y", v(0)) }))).toBe("ExpectedFunction");
    expect(kind(k.addDefinition({ name: "x", levelParams: [], type: type(L0), body: type(L0) }))).toBe("TypeMismatch");
    expect(kind(k.addDefinition({ name: "x", levelParams: [], type: Nat, body: v(0) }))).toBe("UnboundVariable");
    for (const index of [-1, 0.5, Number.NaN]) {
      expect(kind(k.addDefinition({ name: "x", levelParams: [], type: arrow(Nat, arrow(Nat, Nat)), body: lam("a", lam("b", v(index))) }))).toBe("UnboundVariable");
    }
    expect(kind(k.addDefinition({ name: "x", levelParams: [], type: Nat, body: { tag: "Meta", id: 1 } }))).toBe("MetaInKernel");
    expect(kind(k.addDefinition({ name: "Nat", levelParams: [], type: Nat, body: zero }))).toBe("DuplicateDefinition");
    expect(kind(k.addDefinition({ name: "x", levelParams: [], type: type(levelParam(0)), body: Nat }))).toBe("LevelScope");
    expect(kind(k.addDefinition({ name: "x", levelParams: [], type: Nat, body: { tag: "Con", sort: "Nat", con: "suc", args: [] } }))).toBe("ConstructorArity");
  });

  // A level that is not a saturated normal form of whole numbers breaks level
  // arithmetic: at a constant of -2⁶⁰, ℓ + 1 is ℓ and Type ℓ : Type ℓ, from
  // which Hurkens' paradox proves every type.
  test("a level that cannot be written is refused wherever it stands", () => {
    const k = withNat();
    const kind = (r: ReturnType<Kernel["addDefinition"]>) => (r.ok ? "ok" : r.kind);
    const raw = (base: number, terms: { param: number; offset: number }[] = []) => ({ base, terms });
    const typeInType = (l: ReturnType<typeof raw>, levelParams: string[] = []) =>
      kind(k.addDefinition({ name: "x", levelParams, type: type(l), body: type(l) }));
    for (const base of [-(2 ** 60), -1, 0.5, Number.NaN, Number.POSITIVE_INFINITY, Number.NEGATIVE_INFINITY, 2 ** 24 + 1, 2 ** 60]) {
      expect(typeInType(raw(base))).toBe("LevelTooLarge");
    }
    expect(typeInType(raw(2 ** 24))).toBe("TypeMismatch");
    const one = ["a", "b"];
    expect(typeInType(raw(3, [{ param: 0, offset: -(2 ** 60) }]), one)).toBe("LevelTooLarge");
    expect(typeInType(raw(3, [{ param: 0, offset: 0.5 }]), one)).toBe("LevelTooLarge");
    expect(typeInType(raw(0, [{ param: 0, offset: 1 }]), one)).toBe("LevelTooLarge");
    expect(typeInType(raw(1, [{ param: -1, offset: 0 }]), one)).toBe("LevelScope");
    expect(typeInType(raw(1, [{ param: 0.5, offset: 0 }]), one)).toBe("LevelScope");
    expect(typeInType(raw(1, [{ param: 2, offset: 0 }]), one)).toBe("LevelScope");
    expect(typeInType(raw(1, [{ param: 1, offset: 0 }, { param: 0, offset: 0 }]), one)).toBe("LevelScope");
    expect(typeInType(raw(1, [{ param: 0, offset: 0 }, { param: 0, offset: 1 }]), one)).toBe("LevelScope");
    // the same in a level argument, and in the universe of a data and of a record declaration
    const id = pi("A", type(levelParam(0)), arrow(v(0), v(0)));
    expect(k.addDefinition({ name: "id", levelParams: ["a"], type: id, body: lam("A", lam("y", v(0))) })).toEqual({ ok: true });
    const idAt = (l: ReturnType<typeof raw>) => ({ tag: "Def" as const, name: "id", levels: [l] });
    expect(kind(k.addDefinition({ name: "x", levelParams: [], type: Nat, body: app(idAt(raw(-1)), Nat, zero) }))).toBe("LevelTooLarge");
    expect(kind(k.addData({ levelParams: [], universe: raw(-(2 ** 60)), params: [], sorts: [{ name: "B", indices: [] }], cons: [] }))).toBe("LevelTooLarge");
    expect(kind(k.addRecord({ name: "R", levelParams: [], universe: raw(0.5), params: [], fields: [] }))).toBe("LevelTooLarge");
  });
});

describe("higher inductive types", () => {
  const S: Term = { tag: "DataTy", sort: "S", levels: [] };
  const base: Term = { tag: "Con", sort: "S", con: "base", args: [] };
  const loop: Term = { tag: "PCon", sort: "S", con: "loop", levels: [] };
  // loop : (i : 𝕀) → S [i = 0 ↦ base | i = 1 ↦ end], under the one dimension
  const circle = (end: Term) => ({
    levelParams: [],
    universe: L0,
    params: [],
    sorts: [{ name: "S", indices: [] }],
    cons: [
      { name: "base", sort: 0, fields: [], indices: [], dims: [], faces: [] },
      {
        name: "loop", sort: 0, fields: [], indices: [], dims: ["i"],
        faces: [
          { cof: { tag: "CofEq", left: v(0), right: { tag: "I0" } }, body: base },
          { cof: { tag: "CofEq", left: v(0), right: { tag: "I1" } }, body: end },
        ],
      },
    ],
  } as const);

  test("the circle: loop 0 is base by computation", () => {
    const k = new Kernel();
    expect(k.addData(circle(base))).toEqual({ ok: true });
    // P : S → Type 0, p : P base ⊢ p : P (loop 0)
    const ty = pi("P", arrow(S, type(L0)), arrow(app(v(0), base), app(v(0), app(loop, { tag: "I0" }))));
    expect(k.addDefinition({ name: "t", levelParams: [], type: ty, body: lam("P", lam("p", v(0))) })).toEqual({ ok: true });
  });

  test("a face outside the grammar is refused, and the table is left as it was", () => {
    const k = new Kernel();
    const r = k.addData(circle({ tag: "Con", sort: "S", con: "loop", args: [] }));
    expect(r.ok ? "ok" : r.kind).toBe("InvalidSignature");
    // faces that disagree are found only after the declaration is installed to type them:
    // sq : (i j : 𝕀) → S [i = 0 ↦ base | j = 0 ↦ other] disagrees at i = 0 ∧ j = 0
    const other: Term = { tag: "Con", sort: "S", con: "other", args: [] };
    const r2 = k.addData({
      levelParams: [],
      universe: L0,
      params: [],
      sorts: [{ name: "S", indices: [] }],
      cons: [
        { name: "base", sort: 0, fields: [], indices: [], dims: [], faces: [] },
        { name: "other", sort: 0, fields: [], indices: [], dims: [], faces: [] },
        {
          name: "sq", sort: 0, fields: [], indices: [], dims: ["i", "j"],
          faces: [
            { cof: { tag: "CofEq", left: v(1), right: { tag: "I0" } }, body: base },
            { cof: { tag: "CofEq", left: v(0), right: { tag: "I0" } }, body: other },
          ],
        },
      ],
    });
    expect(r2.ok ? "ok" : r2.kind).toBe("BoundaryMismatch");
    expect(k.globals.taken("S")).toBe(false);
    expect(k.addData(circle(base))).toEqual({ ok: true });
  });
});

describe("the step limit bounds the work on cofibrations", () => {
  // (i₀ … iₙ₋₁ : 𝕀) → [⋀ₖ (iₖ = 0 ∨ iₖ = 1)] → Type 0: the hypothesis has 2ⁿ clauses
  const cube = (n: number): Term => {
    const dim = (k: number): Term => v(n - 1 - k);
    let phi: Term = { tag: "CofTop" };
    for (let k = 0; k < n; k++) {
      const either: Term = { tag: "CofOr", left: { tag: "CofEq", left: dim(k), right: { tag: "I0" } }, right: { tag: "CofEq", left: dim(k), right: { tag: "I1" } } };
      phi = k === 0 ? either : { tag: "CofAnd", left: phi, right: either };
    }
    let t: Term = pi("_", { tag: "PrfTy", cof: phi }, type(levelConst(0)));
    for (let k = n - 1; k >= 0; k--) t = pi(`i${k}`, { tag: "I" }, t);
    return t;
  };

  test("a hypothesis with 2¹³ clauses meets a small step limit at once", () => {
    const t0 = performance.now();
    const r = new Kernel({ stepLimit: 1000 }).addAxiom({ name: "ax", levelParams: [], type: cube(13) });
    expect(r.ok ? "ok" : r.kind).toBe("ResourceLimit");
    expect(performance.now() - t0).toBeLessThan(1000);
  });

  test("under the default limit it is admitted, as AnTT admits it", () => {
    expect(new Kernel().addAxiom({ name: "ax", levelParams: [], type: cube(13) }).ok).toBe(true);
  });
});
