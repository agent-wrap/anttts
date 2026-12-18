import { Pi, Lam, Type, v, arrow, show, showIndices } from "./terms.ts";

// The type of the polymorphic identity: for every type A, A → A.
const idType = Pi("A", Type(0), arrow(v("A"), v("A")));
const id = Lam("A x", v("x"));

console.log(show(idType));
console.log(showIndices(idType));
console.log(show(id));
console.log(showIndices(id));
