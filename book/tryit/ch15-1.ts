import { Antt } from "./antt.ts";
import { circle } from "./hits.ts";

const k = new Antt();
k.load(circle);

// loop i is a point of S¹ for each i. At i = 0 and at i = 1 a face
// holds, and there loop is the face's term.
k.load(`
atZero : S¹
atZero = loop 0

atOne : S¹
atOne = loop 1

around : Path S¹ base base
around = ⟨i⟩ loop i
`);
k.nf("atZero");
k.nf("atOne");
k.nf("around");

// In between no face holds, and loop i is not base.
k.load(`
flat : (i : 𝕀) → Path S¹ (loop i) base
flat = λ (i : 𝕀). ⟨_⟩ base
`);
