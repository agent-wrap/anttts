import { Lam, Type, v, c, app, the, arrow, show } from "./terms.ts";
import { addAxiom, normalize } from "./kernel2.ts";

addAxiom("A", Type(0));
addAxiom("f", arrow(c("A"), c("A")));
const id = the(arrow(c("A"), c("A")), Lam("y", v("y")));

// Under a λ, x has no value. It evaluates to itself: a stuck value.
console.log(show(normalize(Lam("x", app(id, v("x"))))));
console.log(show(normalize(Lam("x", app(c("f"), app(id, v("x")))))));
console.log(show(normalize(Lam("x y", v("x")))));

// Church numerals again. 2 + 3, and 2 × 3.
const two = Lam("s z", app(v("s"), app(v("s"), v("z"))));
const three = Lam("s z", app(v("s"), app(v("s"), app(v("s"), v("z")))));
const plus = Lam("m n s z", app(v("m"), v("s"), app(v("n"), v("s"), v("z"))));
const times = Lam("m n s z", app(v("m"), app(v("n"), v("s")), v("z")));
console.log(show(normalize(app(plus, two, three))));
console.log(show(normalize(app(times, two, three))));
