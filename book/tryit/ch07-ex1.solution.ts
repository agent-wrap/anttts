import { type Term, Pis, Lam, Type, v, c, app, arrow, Sigma, rec, proj, Refusal } from "./terms.ts";
import { addAxiom, addDef, equal } from "./kernel2.ts";

addAxiom("A", Type(0));
addAxiom("B", Type(0));
const pairOf = (X: Term, Y: Term): Term => Sigma("_", X, Y);

// swap turns an A × B into a B × A. Write its value: a record whose
// field 0 is p's field 1, and whose field 1 is p's field 0.
const swapType = Pis([["X", Type(0)], ["Y", Type(0)]], arrow(pairOf(v("X"), v("Y")), pairOf(v("Y"), v("X"))));
const swap: Term = Lam("X Y p", rec(["0", proj(v("p"), "1")], ["1", proj(v("p"), "0")]));

try {
  addDef("swap", swapType, swap);
  // Swapping twice gives back p, for a p we know nothing about.
  addAxiom("p", pairOf(c("A"), c("B")));
  const back = app(c("swap"), c("B"), c("A"), app(c("swap"), c("A"), c("B"), c("p")));
  console.log(`${equal(pairOf(c("A"), c("B")), back, c("p")) ? "✓" : "✗"} swap (swap p) = p`);
} catch (err) {
  if (!(err instanceof Refusal)) throw err;
  console.log(`✗ ${err.message}`);
}
