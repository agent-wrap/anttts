import { Antt } from "./antt.ts";
import { nat, circle } from "./hits.ts";

const k = new Antt();
k.load(nat + circle);

// At ℕ, a plain data type, hcom goes through suc to the fields.
k.load(`
one : 𝕀 → ℕ
one = λ (i : 𝕀). hcom 0 1 ℕ [i = 0 ↦ j. suc zero] (suc zero)
`);
k.nf("one");

// At S¹ it does not, even with no tube at all: it is a value, fhcom.
k.load(`
still : S¹
still = hcom 0 1 S¹ [] base

twice : Path S¹ base base
twice = ⟨i⟩ hcom 0 1 S¹ [i = 0 ↦ j. base | i = 1 ↦ j. loop j] (loop i)
`);
k.nf("still");
k.nf("twice");

// The eliminator goes through fhcom: com in the motive, of the tubes
// and the cap eliminated. Into S¹ that is the same fhcom again.
k.load(`
idS : S¹ → S¹
idS = λ x. elim S¹ {0} (λ _. S¹) base (⟨i⟩ loop i) x

aroundTwice : Path S¹ base base
aroundTwice = ⟨i⟩ idS (twice @ i)
`);
k.nf("aroundTwice");
