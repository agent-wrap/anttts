import { expect, test } from "bun:test";
import { Kernel } from "../src/kernel/kernel.ts";
import { levelParam } from "../src/kernel/level.ts";
import { app, def, lam, pi, type, v, type Term } from "../src/kernel/term.ts";
import { normalForm, printTerm } from "../src/text/normal.ts";
import { Session } from "../src/text/session.ts";

const u0 = type({ base: 0, terms: [] });

function loaded(src: string): Kernel {
  const kernel = new Kernel();
  const out = new Session(kernel).load(src);
  expect(out.error).toBeNull();
  return kernel;
}

test("binders that share a hint get x, x', x'', x3", () => {
  const g = new Kernel().globals;
  expect(printTerm(g, lam("x", lam("x", lam("x", lam("x", v(0))))))).toBe("λ x x' x'' x3. x3");
  expect(printTerm(g, lam("_", v(0)))).toBe("λ x. x");
});

test("a binder keeps off the globals the term writes", () => {
  const kernel = loaded("f : Type 1\nf = Type 0\n");
  expect(printTerm(kernel.globals, lam("f", app(def("f"), v(0))))).toBe("λ f'. f f'");
});

test("Π is an arrow when the codomain does not use its variable", () => {
  const g = new Kernel().globals;
  expect(printTerm(g, pi("A", u0, pi("x", v(0), v(1))))).toBe("(A : Type 0) → A → A");
  expect(printTerm(g, pi("_", pi("_", u0, u0), u0))).toBe("(Type 0 → Type 0) → Type 0");
});

test("levels are written as the text format reads them", () => {
  const g = new Kernel().globals;
  expect(printTerm(g, type(levelParam(0, 1)), ["ℓ"])).toBe("Type (ℓ + 1)");
  expect(printTerm(g, type({ base: 2, terms: [{ param: 0, offset: 1 }] }), ["ℓ"])).toBe("Type (2 ⊔ (ℓ + 1))");
});

test("a record type with fields 0, 1 is a × type, named where a later field uses it", () => {
  const g = new Kernel().globals;
  const sigma: Term = { tag: "RecTy", fields: [{ name: "0", type: u0 }, { name: "1", type: v(0) }] };
  expect(printTerm(g, sigma)).toBe("(x : Type 0) × x");
  const named: Term = { tag: "RecTy", fields: [{ name: "a", type: u0 }, { name: "b", type: v(0) }] };
  expect(printTerm(g, named)).toBe("{a : Type 0; b : a}");
});

test("the normal form unfolds definitions and computes eliminators", () => {
  const kernel = loaded(
    [
      "data ℕ : Type 0 where",
      "  zero : ℕ",
      "  suc  : ℕ → ℕ",
      "",
      "add : ℕ → ℕ → ℕ",
      "add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k r. suc r) m",
      "",
      "three : ℕ",
      "three = add (suc zero) (suc (suc zero))",
      "",
      "plus2 : ℕ → ℕ",
      "plus2 = add (suc (suc zero))",
      "",
    ].join("\n"),
  );
  expect(normalForm(kernel, "three")).toEqual({ ok: true, text: "suc (suc (suc zero))" });
  expect(normalForm(kernel, "plus2")).toEqual({ ok: true, text: "λ n. suc (suc n)" });
  expect(normalForm(kernel, "nothing").ok).toBe(false);
});
