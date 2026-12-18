// Core text that several blocks of chapter 15 load first.

export const nat = `
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ
`;

export const circle = `
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]
`;
