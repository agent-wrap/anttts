import { type Term, Pis, Lam, Type, v, arrow, show, Refusal } from "./terms.ts";
import { prove } from "./kernel1.ts";

// The constant function, for every two types: take an A and a B,
// return the A. Write its type with Pis and arrow.
const constant = Lam("A B x y", v("x"));
const type: Term = Pis([["A", Type(0)], ["B", Type(0)]], arrow(v("A"), arrow(v("B"), v("A"))));

try {
  prove(type, constant);
  console.log(`✓ ${show(constant)} : ${show(type)}`);
} catch (err) {
  if (!(err instanceof Refusal)) throw err;
  console.log(`✗ ${err.message}`);
}
