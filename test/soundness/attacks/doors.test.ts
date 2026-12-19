/**
 * Attacks through the kernel's doors, with no reader in front: each builds
 * raw terms that no honest reader writes, and asks the kernel alone.
 *
 *   bun test test/soundness/attacks/doors.test.ts
 *
 * A test that is skipped names an open kernel fault; it asserts the refusal
 * the kernel owes. A test named A<n> guards a fault that was found and fixed.
 */

import { describe, expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { Kernel, type DataDecl, type Verdict } from "../../../src/kernel/kernel.ts";
import { levelConst, type Level } from "../../../src/kernel/level.ts";
import { app, arrow, def, lam, mapSubterms, pi, v, type Term } from "../../../src/kernel/term.ts";
import { Session } from "../../../src/text/session.ts";

const ty = (level: Level): Term => ({ tag: "Type", level });
const T = (n: number): Term => ty(levelConst(n));
const raw = (base: number, terms: { param: number; offset: number }[] = []): Level => ({ base, terms });
const dataTy = (sort: string): Term => ({ tag: "DataTy", sort, levels: [] });
const refused = (r: Verdict, kind?: string): void => {
  expect(r.ok).toBe(false);
  if (kind !== undefined && !r.ok) expect(String(r.kind)).toBe(kind);
};
const admitted = (r: Verdict): void => expect(r).toEqual({ ok: true });

const VOID: DataDecl = { levelParams: [], universe: levelConst(0), params: [], sorts: [{ name: "Void", indices: [] }], cons: [] };
const withVoid = (): Kernel => {
  const k = new Kernel();
  admitted(k.addData(VOID));
  return k;
};
const one = (name: string, fieldTypes: Term[]): DataDecl => ({
  levelParams: [],
  universe: levelConst(0),
  params: [],
  sorts: [{ name, indices: [] }],
  cons: [{ name: `mk${name}`, sort: 0, fields: fieldTypes.map((type, k) => ({ tag: "ext", name: `x${k}`, type })), indices: [], dims: [], faces: [] }],
});

describe("levels written at a door", () => {
  // Fault A1 (fixed in eb34382): walkLevel refused only levels above 2^24. A
  // negative base survived, and at -2^60 a successor rounds back to itself, so
  // Type ℓ : Type ℓ, and Hurkens' paradox gave a closed proof of ⊥.
  test("A1: Type(-2^60) : Type(-2^60) is refused", () => {
    refused(new Kernel().addDefinition({ name: "T", levelParams: [], type: ty(raw(-(2 ** 60))), body: ty(raw(-(2 ** 60))) }));
  });

  test("A1: Hurkens' paradox with every level at -2^60 admits no closed proof of ⊥", () => {
    const src = readFileSync(join(import.meta.dir, "text/universe/Hurkens.core.antt"), "utf8");
    const low = raw(-(2 ** 60));
    const sink = (t: Term): Term => (t.tag === "Type" ? ty(low) : mapSubterms(t, (u) => sink(u)));
    const k = new Kernel();
    const proxy = new Proxy(k, {
      get(target, prop) {
        if (prop === "addDefinition") return (d: Parameters<Kernel["addDefinition"]>[0]) => target.addDefinition({ ...d, type: sink(d.type), body: sink(d.body) });
        const value: unknown = Reflect.get(target, prop);
        return typeof value === "function" ? value.bind(target) : value;
      },
    });
    const out = new Session(proxy).load(src);
    expect(out.admitted).not.toContain("loop");
  });

  test("A1: a negative level is refused", () => {
    refused(new Kernel().addDefinition({ name: "T", levelParams: [], type: T(0), body: ty(raw(-1)) }));
  });

  test("A1: a fractional level is refused", () => {
    refused(new Kernel().addDefinition({ name: "T", levelParams: [], type: ty(raw(1.5)), body: ty(raw(0.5)) }));
  });

  test("A1: a negative offset of a level parameter is refused", () => {
    const l = raw(-(2 ** 60), [{ param: 0, offset: -(2 ** 60) }]);
    refused(new Kernel().addDefinition({ name: "T", levelParams: ["α"], type: ty(l), body: ty(l) }));
  });

  test("twin: Type 0 : Type 1 is admitted", () => {
    admitted(new Kernel().addDefinition({ name: "T", levelParams: [], type: T(1), body: T(0) }));
  });

  test("Type 0 : Type 0 is refused", () => {
    refused(new Kernel().addDefinition({ name: "T", levelParams: [], type: T(0), body: T(0) }), "TypeMismatch");
  });

  test("a level above 2^24 is refused", () => {
    refused(new Kernel().addDefinition({ name: "T", levelParams: [], type: T(2 ** 24 + 2), body: T(2 ** 24 + 1) }), "LevelTooLarge");
  });

  test("an infinite level is refused", () => {
    refused(new Kernel().addDefinition({ name: "T", levelParams: [], type: ty(raw(Infinity)), body: ty(raw(Infinity)) }));
  });

  test("a NaN level is refused", () => {
    refused(new Kernel().addDefinition({ name: "T", levelParams: [], type: ty(raw(NaN)), body: ty(raw(NaN)) }));
  });

  test("a level parameter out of scope is refused", () => {
    const l = raw(0, [{ param: 0, offset: 0 }]);
    refused(new Kernel().addDefinition({ name: "T", levelParams: [], type: ty({ base: 1, terms: [{ param: 0, offset: 1 }] }), body: ty(l) }), "LevelScope");
  });
});

describe("strict positivity at the data door, with no reader", () => {
  test("an external field Bad → Void is refused: the sort is not in view", () => {
    refused(withVoid().addData(one("Bad", [arrow(dataTy("Bad"), dataTy("Void"))])), "UnknownData");
  });

  test("an external field Neg Bad is refused", () => {
    const k = withVoid();
    admitted(k.addDefinition({ name: "Neg", levelParams: [], type: arrow(T(0), T(0)), body: lam("X", arrow(v(0), dataTy("Void"))) }));
    refused(k.addData(one("Bad", [app(def("Neg"), dataTy("Bad"))])), "UnknownData");
  });

  test("a recursive field whose domain is the sort is refused", () => {
    const d: DataDecl = {
      levelParams: [],
      universe: levelConst(0),
      params: [],
      sorts: [{ name: "Bad", indices: [] }],
      cons: [{ name: "mk", sort: 0, fields: [{ tag: "rec", name: "f", doms: [{ name: "y", type: dataTy("Bad") }], sort: 0, indices: [] }], indices: [], dims: [], faces: [] }],
    };
    refused(withVoid().addData(d), "UnknownData");
  });

  test("twin: an infinitary recursive field over a closed domain is admitted", () => {
    const d: DataDecl = {
      levelParams: [],
      universe: levelConst(0),
      params: [],
      sorts: [{ name: "W", indices: [] }],
      cons: [{ name: "mk", sort: 0, fields: [{ tag: "rec", name: "f", doms: [{ name: "y", type: dataTy("Void") }], sort: 0, indices: [] }], indices: [], dims: [], faces: [] }],
    };
    admitted(withVoid().addData(d));
  });

  test("an external field Type 0 does not fit Type 0", () => {
    refused(new Kernel().addData(one("Big", [T(0)])), "InvalidSignature");
  });

  test("twin: an external field Void fits Type 0", () => {
    admitted(withVoid().addData(one("Ok", [dataTy("Void")])));
  });

  test("a refused declaration leaves no sort behind", () => {
    const k = withVoid();
    refused(k.addData(one("Bad", [arrow(dataTy("Bad"), dataTy("Void"))])));
    refused(k.addDefinition({ name: "use", levelParams: [], type: T(1), body: dataTy("Bad") }), "UnknownData");
  });
});

describe("recursion through a name, with no reader", () => {
  test("a body that names its own definition is refused", () => {
    refused(withVoid().addDefinition({ name: "loop", levelParams: [], type: dataTy("Void"), body: def("loop") }), "UnknownDefinition");
  });

  test("a type that names its own definition is refused", () => {
    refused(new Kernel().addDefinition({ name: "T", levelParams: [], type: def("T"), body: T(0) }), "UnknownDefinition");
  });

  test("an axiom whose type names itself is refused", () => {
    refused(new Kernel().addAxiom({ name: "a", levelParams: [], type: arrow(def("a"), T(0)) }), "UnknownDefinition");
  });

  test("a record whose field names the record is refused", () => {
    const k = withVoid();
    refused(k.addRecord({ name: "R", levelParams: [], universe: levelConst(0), params: [], fields: [{ name: "next", type: { tag: "RecordTy", name: "R", levels: [] } }] }), "UnknownDefinition");
  });

  test("a symbol whose bound names itself is refused", () => {
    refused(new Kernel().addSymbol({ name: "p", bound: { tag: "CofSym", name: "p" } }));
  });

  test("twin: a definition that names an earlier one is admitted", () => {
    const k = withVoid();
    admitted(k.addDefinition({ name: "E", levelParams: [], type: T(0), body: dataTy("Void") }));
    admitted(k.addDefinition({ name: "id", levelParams: [], type: arrow(def("E"), def("E")), body: lam("x", v(0)) }));
  });
});

describe("variables and sorts, with no reader", () => {
  const idType = pi("A", T(0), arrow(v(0), v(0)));
  test("twin: λ A x. x is admitted", () => {
    admitted(new Kernel().addDefinition({ name: "id", levelParams: [], type: idType, body: lam("A", lam("x", v(0))) }));
  });
  for (const index of [2, -1, 0.5, 2 ** 32, NaN]) {
    test(`a variable at index ${index} is refused`, () => {
      refused(new Kernel().addDefinition({ name: "id", levelParams: [], type: idType, body: lam("A", lam("x", v(index))) }));
    });
  }
  test("a dimension where a term is asked for is refused", () => {
    const t = pi("A", T(0), pi("i", { tag: "I" }, arrow(v(1), v(1))));
    refused(new Kernel().addDefinition({ name: "f", levelParams: [], type: t, body: lam("A", { tag: "ILam", name: "i", body: lam("x", v(1)) }) }), "IllSorted");
  });
  test("a metavariable is refused", () => {
    refused(new Kernel().addDefinition({ name: "f", levelParams: [], type: T(1), body: { tag: "Meta", id: 0 } }), "MetaInKernel");
  });
  test("an axiom at the interval is refused", () => {
    refused(new Kernel().addAxiom({ name: "i", levelParams: [], type: { tag: "I" } }));
  });
  test("an axiom of a proof sort is refused", () => {
    refused(new Kernel().addAxiom({ name: "p", levelParams: [], type: { tag: "PrfTy", cof: { tag: "CofBot" } } }));
  });
});

describe("seals, with no reader", () => {
  const withSymbol = (): Kernel => {
    const k = withVoid();
    admitted(k.addSymbol({ name: "u", bound: { tag: "CofTop" } }));
    return k;
  };
  test("a seal under a disjunction is refused", () => {
    const face: Term = { tag: "CofOr", left: { tag: "CofSym", name: "u" }, right: { tag: "CofTop" } };
    refused(withSymbol().addSealed({ name: "c", levelParams: [], type: { tag: "SubTy", type: T(0), cof: face, term: dataTy("Void") } }), "InvalidSeal");
  });
  test("a seal of Void at ⊤ with the empty system is refused", () => {
    refused(withSymbol().addSealed({ name: "c", levelParams: [], type: { tag: "SubTy", type: dataTy("Void"), cof: { tag: "CofTop" }, term: { tag: "Sys", faces: [] } } }));
  });
  test("a seal whose term is not of its type is refused", () => {
    refused(withSymbol().addSealed({ name: "c", levelParams: [], type: { tag: "SubTy", type: dataTy("Void"), cof: { tag: "CofSym", name: "u" }, term: dataTy("Void") } }));
  });
  test("a seal whose type is no subtype is refused", () => {
    refused(withSymbol().addSealed({ name: "c", levelParams: [], type: T(0) }), "InvalidSeal");
  });
  test("a symbol bound by an equation is refused", () => {
    refused(new Kernel().addSymbol({ name: "p", bound: { tag: "CofEq", left: { tag: "I0" }, right: { tag: "I0" } } }));
  });
  test("twin: a seal of Void at its symbol is admitted", () => {
    admitted(withSymbol().addSealed({ name: "c", levelParams: [], type: { tag: "SubTy", type: T(0), cof: { tag: "CofSym", name: "u" }, term: dataTy("Void") } }));
  });
});
