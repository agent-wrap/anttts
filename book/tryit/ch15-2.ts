import { Antt } from "./antt.ts";

const k = new Antt();

// A square: two dimensions, four faces. Each face is one equation.
k.load(`
data T² : Type 0 where
  pt   : T²
  p    : (i : 𝕀) → T² [i = 0 ↦ pt | i = 1 ↦ pt]
  q    : (j : 𝕀) → T² [j = 0 ↦ pt | j = 1 ↦ pt]
  surf : (i j : 𝕀) → T² [i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i]
`);

// A triangle: a diagonal face i = j, and no face at i = 1 or j = 0.
k.load(`
data Δ² : Type 0 where
  v  : Δ²
  e₀ : (i : 𝕀) → Δ² [i = 0 ↦ v | i = 1 ↦ v]
  e₁ : (i : 𝕀) → Δ² [i = 0 ↦ v | i = 1 ↦ v]
  e₂ : (i : 𝕀) → Δ² [i = 0 ↦ v | i = 1 ↦ v]
  f  : (i j : 𝕀) → Δ² [i = 0 ↦ e₀ j | j = 1 ↦ e₁ i | i = j ↦ e₂ i]
`);

// A face whose equation always holds says nothing.
k.load(`
data C : Type 0 where
  o : C
  l : (i : 𝕀) → C [i = i ↦ o]
`);

// Two faces that meet must agree where they meet: here at i = 0, j = 0.
k.load(`
data Two : Type 0 where
  a : Two
  b : Two
  m : (i j : 𝕀) → Two [i = 0 ↦ a | j = 0 ↦ b]
`);
