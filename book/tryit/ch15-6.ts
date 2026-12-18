import { Antt } from "./antt.ts";
import { nat, circle } from "./hits.ts";

const k = new Antt();
k.load(nat + circle);

// S¹ has no parameters and no indices: coe along it moves nothing.
k.load(`
moved : Path S¹ base base
moved = ⟨i⟩ coe 0 1 (_. S¹) (loop i)
`);
k.nf("moved");

// Vec has a parameter and an index. coe along a line of parameters is
// fcoe of tcoe: rebuild the constructor, then fix the index.
k.load(`
data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

moveV : (A : 𝕀 → Type 0) (m : ℕ) (x : A 0) (xs : Vec (A 0) m) → Vec (A 1) (suc m)
moveV = λ A m x xs. coe 0 1 (z. Vec (A z) (suc m)) (vcons m x xs)
`);
k.nf("moveV");

// The eliminator goes through fcoe: the length is still one.
k.load(`
len : (A : Type 0) (n : ℕ) → Vec A n → ℕ
len = λ A n v. elim Vec {0} A (λ _ _. ℕ) zero (λ m x xs ih. suc ih) n v

lenOne : (A : 𝕀 → Type 0) (x : A 0)
       → Path ℕ (len (A 1) (suc zero) (coe 0 1 (z. Vec (A z) (suc zero)) (vcons zero x vnil))) (suc zero)
lenOne = λ A x. ⟨_⟩ suc zero
`);
