import { Pi, Type, v, c, app, attempt } from "./terms.ts";
import { addAxiom, prove } from "./kernel1.ts";

const False = Pi("X", Type(0), v("X"));
addAxiom("Goal", Type(0)); // any statement at all

// One careless axiom.
addAxiom("oops", False);
attempt("Goal", () => prove(c("Goal"), app(c("oops"), c("Goal"))));
attempt("False", () => prove(False, c("oops")));
