import { type Term, Lam, Type, v, c, app, arrow, show, Refusal } from "./terms.ts";
import { addAxiom, prove } from "./kernel1.ts";

addAxiom("A", Type(0));
addAxiom("B", Type(0));
addAxiom("C", Type(0));
const [A, B, C] = [c("A"), c("B"), c("C")];

// If A and B give C, then B and A give C. Write the proof: a function
// that takes f, b and a, and returns a C.
const statement = arrow(arrow(A, arrow(B, C)), arrow(B, arrow(A, C)));
const proof: Term = Lam("f b a", app(v("f"), v("a"), v("b")));

try {
  prove(statement, proof);
  console.log(`✓ ${show(proof)} proves ${show(statement)}`);
} catch (err) {
  if (!(err instanceof Refusal)) throw err;
  console.log(`✗ ${err.message}`);
}
