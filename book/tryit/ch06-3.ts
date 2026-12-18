import { Lam, Type, v, app, the, arrow, attempt } from "./terms.ts";
import { addAxiom, normalize, typeOf, fuel } from "./kernel2.ts";

addAxiom("A", Type(0));
const w = Lam("x", app(v("x"), v("x")));

// Run the loop with no type check: fuel stops it. A small budget
// stops it fast.
fuel.budget = 200;
attempt("run (λ x. x x) (λ x. x x)", () => normalize(app(w, w)));
console.log(`fuel budget: ${fuel.budget} steps`);

// Check it first: the checker refuses it before anything runs.
attempt("check it", () => typeOf(app(the(arrow(Type(0), Type(0)), w), w)));
