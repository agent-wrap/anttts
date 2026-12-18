import { v, c, Type, i0, i1, eq, Lam, PLam, at, arrow, hcom, Path, Refusal } from "./terms4.ts";
import { addAxiom, addDef } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("a", c("A"));
addAxiom("b", c("A"));
const A = c("A"), a = c("a"), b = c("b");
const i = v("i"), j = v("j");

// sym turns a path from a to b around. The cap, at j = 0, is the
// constant a. Write the two tubes: the one at i = 0 must end at b,
// the one at i = 1 must end at a, and both must start at the cap.
const sym = Lam("p", PLam("i", hcom(i0, i1, A, [[eq(i, i0), "j", at(v("TODO"), j)], [eq(i, i1), "j", v("TODO")]], a)));

try {
  addDef("sym", arrow(Path(A, a, b), Path(A, b, a)), sym);
  console.log("✓ sym");
} catch (err) {
  if (!(err instanceof Refusal)) throw err;
  console.log(`✗ ${err.message}`);
}
