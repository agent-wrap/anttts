import { Antt } from "./antt.ts";
import { circle } from "./hits.ts";

const k = new Antt();
k.load(circle);

// One method for each constructor. The method for loop is a path over
// loop, from b to b: loop's boundary, read in P.
k.load(`
ind : (P : S¹ → Type 0) (b : P base) (l : PathP (i. P (loop i)) b b) (x : S¹) → P x
ind = λ P b l x. elim S¹ {0} P b l x

onBase : (P : S¹ → Type 0) (b : P base) (l : PathP (i. P (loop i)) b b)
       → Path (P base) (ind P b l base) b
onBase = λ P b l. ⟨_⟩ b

onLoop : (P : S¹ → Type 0) (b : P base) (l : PathP (i. P (loop i)) b b) (i : 𝕀)
       → Path (P (loop i)) (ind P b l (loop i)) (l @ i)
onLoop = λ P b l (i : 𝕀). ⟨_⟩ l @ i
`);

// A method for loop that is just a point of P base is the wrong type.
k.load(`
bad : (P : S¹ → Type 0) (b : P base) (l : P base) (x : S¹) → P x
bad = λ P b l x. elim S¹ {0} P b l x
`);

// The torus: the method for surf is one extension type over i and j.
k.load(`
data T² : Type 0 where
  pt   : T²
  p    : (i : 𝕀) → T² [i = 0 ↦ pt | i = 1 ↦ pt]
  q    : (j : 𝕀) → T² [j = 0 ↦ pt | j = 1 ↦ pt]
  surf : (i j : 𝕀) → T² [i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i]

indT : (P : T² → Type 0) (a : P pt) (mp : PathP (i. P (p i)) a a) (mq : PathP (j. P (q j)) a a)
       (ms : Ext (i j. P (surf i j)) [i = 0 ↦ mq @ j | i = 1 ↦ mq @ j | j = 0 ↦ mp @ i | j = 1 ↦ mp @ i])
       (x : T²) → P x
indT = λ P a mp mq ms x. elim T² {0} P a mp mq ms x
`);
