import { v, c, Type, Pi, Pis, Lam, PLam, app, at, arrow, Path, Refusal } from "./terms4.ts";
import { addAxiom, addDef } from "./kernel4.ts";

addAxiom("A", Type(0));
addAxiom("B", Type(0));
const A = c("A"), B = c("B");
const f = v("f"), g = v("g"), x = v("x");

// Two functions that agree at every x are equal. From h, a path
// f x to g x for each x, build a path from f to g. At each point i
// of the new path, the value is a function. Its body is a path at
// i: which path?
const statement = Pis([["f", arrow(A, B)], ["g", arrow(A, B)]],
  arrow(Pi("x", A, Path(B, app(f, x), app(g, x))), Path(arrow(A, B), f, g)));
const proof = Lam("f g h", PLam("i", Lam("x", at(app(v("h"), x), v("i")))));

try {
  addDef("funext", statement, proof);
  console.log("✓ funext");
} catch (err) {
  if (!(err instanceof Refusal)) throw err;
  console.log(`✗ ${err.message}`);
}
