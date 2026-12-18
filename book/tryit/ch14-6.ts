import { Antt } from "./antt.ts";

const k = new Antt();

// hcom at Type 0 is a type: the composite. With j = 0 it is the tube's
// far end B; for any other j it stays as written.
k.load(`
Comp : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) → Type 0
Comp = λ A B P (j : 𝕀). hcom 0 1 (Type 0) [j = 0 ↦ z. P @ z] A

atJ0 : (A B : Type 0) (P : Path (Type 0) A B) → Type 0
atJ0 = λ A B P. Comp A B P 0

atJ1 : (A B : Type 0) (P : Path (Type 0) A B) → Type 0
atJ1 = λ A B P. Comp A B P 1
`);
k.nf("atJ0");
k.nf("atJ1");

// A box is a cap in A and a side in B on j = 0. The side, coerced back
// along the tube, must be the cap. cap takes the cap out again.
k.load(`
boxIn : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) (b : B) → Comp A B P j
boxIn = λ A B P (j : 𝕀) b. box 0 1 A [j = 0 ↦ (z. P @ z) b] (coe 1 0 (z. P @ z) b)

capOf : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) → Comp A B P j → A
capOf = λ A B P (j : 𝕀) t. cap 0 1 A [j = 0 ↦ z. P @ z] t

capBox : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) (b : B) → A
capBox = λ A B P (j : 𝕀) b. capOf A B P j (boxIn A B P j b)
`);
k.nf("capBox");

// A side that does not coerce back to the cap.
k.load(`
badSide : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) (b : B) (a : A) → Comp A B P j
badSide = λ A B P (j : 𝕀) b a. box 0 1 A [j = 0 ↦ (z. P @ z) b] a
`);

// A box asked for at a type that is not its composite.
k.load(`
notAComposite : (A B : Type 0) (P : Path (Type 0) A B) (j : 𝕀) (b : B) → A
notAComposite = λ A B P (j : 𝕀) b. box 0 1 A [j = 0 ↦ (z. P @ z) b] (coe 1 0 (z. P @ z) b)
`);
