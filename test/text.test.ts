import { describe, expect, test } from "bun:test";
import { Kernel } from "../src/kernel/kernel.ts";
import { Session } from "../src/text/session.ts";

const load = (src: string) => new Session(new Kernel()).load(src);

const NAT = `data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

add : ℕ → ℕ → ℕ
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ _ r. suc r) m
`;

describe("reader", () => {
  test("admits a data type and a definition by elimination", () => {
    const o = load(`${NAT}
two : ℕ
two = suc (suc zero)

twoPlusOne : (P : ℕ → Type 0) → P (suc (suc (suc zero))) → P (add two (suc zero))
twoPlusOne = λ P p. p
`);
    expect(o.error?.message ?? null).toBeNull();
    expect(o.admitted).toEqual(["ℕ", "add", "two", "twoPlusOne"]);
    const wrong = load(`${NAT}
twoPlusTwo : (P : ℕ → Type 0) → P (suc (suc (suc zero))) → P (add (suc (suc zero)) (suc (suc zero)))
twoPlusTwo = λ P p. p
`);
    expect(wrong.error?.kind).toBe("TypeMismatch");
  });

  test("an unknown name is UnboundName, in the item that uses it", () => {
    const o = load(`${NAT}
bad : ℕ
bad = suc nothing
`);
    expect(o.error?.kind).toBe("UnboundName");
    expect(o.error?.definition).toBe("bad");
    expect(o.admitted).toEqual(["ℕ", "add"]);
  });

  test("a constructor of two sorts is written by its sort", () => {
    const two = `data A : Type 0 where
  c : A

data B : Type 0 where
  c : B
`;
    expect(load(`${two}
x : A
x = c
`).error?.kind).toBe("AmbiguousName");
    expect(load(`${two}
x : A
x = A.c
`).error).toBeNull();
  });

  test("the kernel refuses an ill-typed body", () => {
    const o = load(`${NAT}
bad : ℕ
bad = Type 0
`);
    expect(o.error?.kind).toBe("TypeMismatch");
    expect(o.error?.definition).toBe("bad");
  });
});
