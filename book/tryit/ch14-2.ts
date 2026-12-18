import { Antt } from "./antt.ts";
import { bool, someEquiv } from "./univ.ts";

const k = new Antt();
k.load(bool + someEquiv);

// V r A B e is A where r = 0 and B where r = 1.
k.load(`
atZero : Type 0
atZero = V 0 A B e

atOne : Type 0
atOne = V 1 A B e

ua : (X Y : Type 0) → Equiv {0} X Y → Path (Type 0) X Y
ua = λ X Y f. ⟨i⟩ V i X Y f
`);
k.nf("atZero");
k.nf("atOne");
k.nf("ua");

// The fourth part must be an equivalence. A function alone is not one.
k.load(`
bad : 𝕀 → Type 0
bad = λ (i : 𝕀). V i Bool Bool not
`);
