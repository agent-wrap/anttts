import { describe, expect, test } from "bun:test";
import { Kernel } from "../src/kernel/kernel.ts";
import { normalForm } from "../src/text/normal.ts";
import { Session } from "../src/text/session.ts";

const load = (src: string) => new Session(new Kernel()).load(src);

const NAT = `data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

add : ℕ → ℕ → ℕ
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ _ r. suc r) m
`;

// a family over the circle whose fibre along loop is a V type, as std's Helix
const HELIX = `${NAT}
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]

Helix : Equiv {0} ℕ ℕ → S¹ → Type 0
Helix = λ e x. elim S¹ {1} (λ _. Type 0) ℕ (⟨i⟩ V i ℕ ℕ e) x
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

  // hits.md: any set of faces i = ε and i = j is a boundary, but not one face twice, in either orientation
  test("an end face and a diagonal face are two faces; one face twice is refused", () => {
    const square = (faces: string) => load(`data S : Type 0 where
  pt : S
  sq : (x y z : 𝕀) → S [${faces}]
`).error?.kind ?? "ok";
    expect(square("x = 1 ↦ pt | y = x ↦ pt")).toBe("ok");
    expect(square("x = y ↦ pt | 1 = x ↦ pt")).toBe("ok");
    expect(square("y = 0 ↦ pt | x = y ↦ pt | z = 1 ↦ pt | y = z ↦ pt")).toBe("ok");
    expect(square("y = x ↦ pt | x = y ↦ pt")).toBe("InvalidSignature");
    expect(square("x = 1 ↦ pt | 1 = x ↦ pt")).toBe("InvalidSignature");
  });
  test("coe along a line of V types that a path constructor gives, also where the constructor computes", () => {
    // Helix (loop z) is V z ℕ ℕ e; at z = 0 loop 0 is base and Helix base is ℕ, but HV3 reads e there
    const o = load(`${HELIX}
forth : (e : Equiv {0} ℕ ℕ) (n : ℕ) → Path ℕ (coe 0 1 (z. Helix e (loop z)) n) (e.0 n)
forth = λ e n. ⟨_⟩ e.0 n

back : Equiv {0} ℕ ℕ → ℕ → ℕ
back = λ e n. coe 1 0 (z. Helix e (loop z)) n

part : (e : Equiv {0} ℕ ℕ) (j : 𝕀) → ℕ → Helix e (loop j)
part = λ e (j : 𝕀) n. coe 0 j (z. Helix e (loop z)) n
`);
    expect(o.error?.message ?? null).toBeNull();
    const wrong = load(`${HELIX}
same : (e : Equiv {0} ℕ ℕ) (n : ℕ) → Path ℕ (coe 0 1 (z. Helix e (loop z)) n) n
same = λ e n. ⟨_⟩ n
`);
    expect(wrong.error?.kind).toBe("BoundaryMismatch");
  });

  test("coe along a line of composites whose hcom computes at an end", () => {
    // at z = 0 the hcom in S¹ (and, through a record, its first field) is base, and Helix base is ℕ
    const src = `${HELIX}
twice : (e : Equiv {0} ℕ ℕ) → ℕ → ℕ
twice = λ e n. coe 0 1 (z. Helix e (hcom 0 1 S¹ [z = 0 ↦ _. base | z = 1 ↦ j. loop j] (loop z))) n

twiceBack : (e : Equiv {0} ℕ ℕ) → ℕ → ℕ
twiceBack = λ e n. coe 1 0 (z. Helix e (hcom 0 1 S¹ [z = 0 ↦ _. base | z = 1 ↦ j. loop j] (loop z))) n

throughPair : (e : Equiv {0} ℕ ℕ) → ℕ → ℕ
throughPair = λ e n. coe 0 1 (z. Helix e (hcom 0 1 (S¹ × S¹) [z = 0 ↦ _. record {0 = base; 1 = base} | z = 1 ↦ j. record {0 = loop j; 1 = base}] (record {0 = loop z; 1 = base})).0) n
`;
    const kernel = new Kernel();
    const o = new Session(kernel).load(src);
    expect(o.error?.message ?? null).toBeNull();
    // the normal forms compute the coercions, which read each composite's parts at both ends
    for (const name of ["twice", "twiceBack", "throughPair"]) {
      const nf = normalForm(kernel, name);
      expect(nf.ok ? null : nf.message).toBeNull();
    }
  });

  test("a vin or a box made at a generic dimension is computed where η reads it under a face", () => {
    // conv's η at a V type (and at a composite) compares again under r = 0 (each tube's face),
    // where the values made at the generic dimension must compute before they are eliminated
    const BOOL = `data Bool : Type 0 where
  true : Bool
  false : Bool
`;
    const vSame = (ty: string, x: string, y: string, defs = "") => load(`${BOOL}${defs}
IdIsEquiv : Type 0
IdIsEquiv = (b : ${ty}) → IsContr {0} (Fiber {0} (${ty}) (${ty}) (λ x. x) b)

idEquiv : IdIsEquiv → Equiv {0} (${ty}) (${ty})
idEquiv = λ c. record { 0 = λ x. x; 1 = c }

same : (c : IdIsEquiv) (f g : ${ty}) (j : 𝕀) → Path (V j (${ty}) (${ty}) (idEquiv c)) (vin j (${ty}) (${ty}) (idEquiv c) f f) (vin j (${ty}) (${ty}) (idEquiv c) ${x} ${x})
same = λ c f g (j : 𝕀). ⟨_⟩ vin j (${ty}) (${ty}) (idEquiv c) ${y} ${y}
`).error?.kind ?? "ok";
    const rec = `
record Wrap : Type 0 where
  T : Bool
`;
    // application, projection and @ at A
    expect(vSame("Bool → Bool", "f", "f")).toBe("ok");
    expect(vSame("Wrap", "f", "f", rec)).toBe("ok");
    expect(vSame("Path Bool true true", "f", "f")).toBe("ok");
    expect(vSame("Bool → Bool", "g", "f")).toBe("BoundaryMismatch");
    expect(vSame("Wrap", "g", "f", rec)).toBe("BoundaryMismatch");
    expect(vSame("Path Bool true true", "g", "f")).toBe("BoundaryMismatch");
    const boxSame = (x: string) => load(`${BOOL}
F : Type 0
F = Bool → Bool

same : (f g : F) (i : 𝕀) → Path (hcom 0 1 (Type 0) [i = 0 ↦ z. F] F) (box 0 1 F [i = 0 ↦ (z. F) f] f) (box 0 1 F [i = 0 ↦ (z. F) ${x}] ${x})
same = λ f g (i : 𝕀). ⟨_⟩ box 0 1 F [i = 0 ↦ (z. F) f] f
`).error?.kind ?? "ok";
    expect(boxSame("f")).toBe("ok");
    expect(boxSame("g")).toBe("BoundaryMismatch");
  });
});

describe("coe along a line of extension types", () => {
  // L j is a line of extension types that, under j = 1, computes to another spelling of its faces:
  // ⟨z⟩ T z on one side of the path `same` and ⟨z⟩ T' z on the other
  const line = (t: string, t2: string) => `T : (A : Type 0) (x y : A) (q : Path A x y) → 𝕀 → Type 0
T = λ A x y q (z : 𝕀). ${t}

T' : (A : Type 0) (x y : A) (q : Path A x y) → 𝕀 → Type 0
T' = λ A x y q (z : 𝕀). ${t2}

same : (A : Type 0) (x y : A) (q : Path A x y) → Path (Ext (z. Type 0) []) (⟨z⟩ T A x y q z) (⟨z⟩ T' A x y q z)
same = λ A x y q. ⟨_⟩ ⟨z⟩ T A x y q z

L : (A : Type 0) (x y : A) (q : Path A x y) (w : 𝕀) → 𝕀 → Type 0
L = λ A x y q (w : 𝕀) (v : 𝕀). ((same A x y q) @ w) @ v

M : (A : Type 0) (x : A) → 𝕀 → Type 0
M = λ A x (z : 𝕀). Ext (i. A) [i = 0 ↦ x | i = 1 ↦ x]
`;
  const against = (t: string, t2: string, other: string) => load(`${line(t, t2)}
c : (A : Type 0) (x y : A) (q : Path A x y) (e : T A x y q 0) (j : 𝕀)
    → Path A ((coe 0 1 (z. L A x y q j z) e) @ j) ((coe 0 1 (z. ${other}) e) @ j)
c = λ A x y q e (j : 𝕀). ⟨_⟩ (coe 0 1 (z. L A x y q j z) e) @ j
`).error?.kind ?? "ok";

  test("each tube reads the boundary of the line's type by the face that holds, not by its place", () => {
    const t = "Ext (i. A) [i = 0 ↦ x | i = 1 ↦ q @ z]";
    // the faces in another order: before, the tube at j = 1 took the boundary of the face i = 0
    expect(against(t, "Ext (i. A) [1 = i ↦ q @ z | i = 0 ↦ x]", "T A x y q z")).toBe("ok");
    expect(against(t, "Ext (i. A) [1 = i ↦ q @ z | i = 0 ↦ x]", "M A x z")).toBe("BoundaryMismatch");
    // fewer faces: before, an Internal error (no second face); the verdicts are AnTT's
    const u = "Ext (i. A) [i = 0 ↦ x | i = 1 ↦ x]";
    const v = "Ext (i. A) [i = 0 ∨ i = 1 ↦ x]";
    expect(against(u, v, "T A x y q z")).toBe("ok");
    expect(against(u, v, "M A x z")).toBe("ok");
    expect(against(u, v, "Ext (i. A) [i = 0 ↦ x | i = 1 ↦ q @ z]")).toBe("BoundaryMismatch");
  });
});
describe("controlled δ", () => {
  const CHURCH = `Nat : Type 1
Nat = (N : Type 0) → (N → N) → N → N

zero : Nat
zero = λ N s z. z

suc : Nat → Nat
suc = λ n N s z. s (n N s z)

five : Nat
five = suc (suc (suc (suc (suc zero))))

add : Nat → Nat → Nat
add = λ m n N s z. m N s (n N s z)

mul : Nat → Nat → Nat
mul = λ m n N s z. m N (n N s) z

ten : Nat
ten = add five five

hundred : Nat
hundred = mul ten ten

EqN : Nat → Nat → Type 1
EqN = λ m n. (P : Nat → Type 0) → P m → P n
`;
  const same = (a: string, b: string) =>
    new Session(new Kernel({ stepLimit: 20_000_000 })).load(`${CHURCH}
x : EqN (${a}) (${b})
x = λ P p. p
`).error?.kind ?? "ok";

  test("two different Church numerals are told apart within a small step limit", () => {
    // each failed comparison of two calls of one definition is given up after a budget, so a no is
    // not paid for again at each layer below it (AnTT refuses 1000 against 10000 in about 40 ms)
    expect(same("mul five ten", "hundred")).toBe("TypeMismatch");
    expect(same("add hundred five", "add hundred (suc five)")).toBe("TypeMismatch");
    expect(same("mul ten hundred", "mul hundred hundred")).toBe("TypeMismatch");
    expect(same("mul ten hundred", "mul hundred ten")).toBe("ok");
    expect(same("add hundred hundred", "mul ten (add ten ten)")).toBe("ok");
  });
});
