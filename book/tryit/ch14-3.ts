import { Antt } from "./antt.ts";
import { someEquiv } from "./univ.ts";

const k = new Antt();
k.load(someEquiv);

// vin i A B e u v: an element of the V type, made of u in A and v in B.
// It is u where i = 0 and v where i = 1.
k.load(`
vinAt0 : A
vinAt0 = vin 0 A B e a (e.0 a)

vinAt1 : B
vinAt1 = vin 1 A B e a (e.0 a)

inside : (i : 𝕀) → V i A B e
inside = λ (i : 𝕀). vin i A B e a (e.0 a)

beta : (i : 𝕀) → B
beta = λ (i : 𝕀). vproj i A B e (inside i)

eta : (i : 𝕀) (t : V i A B e) → Path (V i A B e) t (vin i A B e t (vproj i A B e t))
eta = λ (i : 𝕀) t. ⟨_⟩ t
`);
k.nf("vinAt0");
k.nf("vinAt1");
k.nf("beta");
