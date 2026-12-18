import { Antt } from "./antt.ts";
import { nat, circle } from "./hits.ts";

const k = new Antt();
k.load(nat + circle);

// The interval as data. A map out of it is a path, and back.
k.load(`
data I : Type 0 where
  left  : I
  right : I
  seg   : (i : 𝕀) → I [i = 0 ↦ left | i = 1 ↦ right]

funOf : (A : Type 0) (x y : A) → Path A x y → I → A
funOf = λ A x y p t. elim I {0} (λ _. A) x y p t

pathOf : (A : Type 0) (f : I → A) → Path A (f left) (f right)
pathOf = λ A f. ⟨i⟩ f (seg i)

roundTrip : (A : Type 0) (x y : A) (p : Path A x y) → Path (Path A x y) (pathOf A (funOf A x y p)) p
roundTrip = λ A x y p. ⟨_⟩ p
`);

// Truncation: any two points are joined by squash. The faces are
// recursive fields, and the term carries the parameter A.
k.load(`
data Trunc (A : Type 0) : Type 0 where
  inc    : A → Trunc A
  squash : (x y : Trunc A) → (i : 𝕀) → Trunc A [i = 0 ↦ x | i = 1 ↦ y]

isProp : (A : Type 0) (x y : Trunc A) → Path (Trunc A) x y
isProp = λ A x y. ⟨i⟩ squash A x y i

sq0 : Trunc ℕ
sq0 = squash ℕ (inc zero) (inc (suc zero)) 0
`);
k.nf("sq0");

// The set quotient: cls and eq quotient by R; hub and spoke make it a set.
k.load(`
data Quot (A : Type 0) (R : A → A → Type 0) : Type 0 where
  cls   : A → Quot A R
  eq    : (a b : A) (r : R a b) (i : 𝕀) → Quot A R [i = 0 ↦ cls a | i = 1 ↦ cls b]
  hub   : (f : S¹ → Quot A R) → Quot A R
  spoke : (s : S¹) (f : S¹ → Quot A R) (i : 𝕀) → Quot A R [i = 0 ↦ hub f | i = 1 ↦ f s]
`);
