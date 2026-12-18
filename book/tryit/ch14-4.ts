import { Antt } from "./antt.ts";
import { someEquiv } from "./univ.ts";

const k = new Antt();
k.load(someEquiv);

// At i = 0 the two parts must agree: v is e.0 u.
k.load(`
notTheImage : (i : 𝕀) → V i A B e
notTheImage = λ (i : 𝕀). vin i A B e a b
`);

// A vin carries its V type, and the kernel compares it with the asked type.
k.load(`
notAVType : (i : 𝕀) → A
notAVType = λ (i : 𝕀). vin i A B e a (e.0 a)
`);
k.load(`
otherEquiv : (f : Equiv {0} A B) (i : 𝕀) → V i A B e
otherEquiv = λ f (i : 𝕀). vin i A B f a (f.0 a)
`);
