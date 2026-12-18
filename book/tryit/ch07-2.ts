import { Lam, Type, v, c, app, arrow } from "./terms.ts";
import { addAxiom, equal, rules } from "./kernel2.ts";

addAxiom("A", Type(0));
addAxiom("f", arrow(c("A"), c("A")));
const AA = arrow(c("A"), c("A"));

console.log(`f = λ x. f x          : ${equal(AA, c("f"), Lam("x", app(c("f"), v("x"))))}`);
console.log(`λ x. x = λ y. y       : ${equal(AA, Lam("x", v("x")), Lam("y", v("y")))}`);
console.log(`f = λ x. x            : ${equal(AA, c("f"), Lam("x", v("x")))}`);

rules.eta = false;
console.log(`f = λ x. f x, no eta  : ${equal(AA, c("f"), Lam("x", app(c("f"), v("x"))))}`);
