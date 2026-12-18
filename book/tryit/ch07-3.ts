import { Type, v, c, app, arrow, Sigma, RecTy, rec, proj, the, show, attempt } from "./terms.ts";
import { addAxiom, equal, typeOf, normalize } from "./kernel2.ts";

addAxiom("A", Type(0));
addAxiom("B", arrow(c("A"), Type(0)));
addAxiom("a", c("A"));
addAxiom("b", app(c("B"), c("a")));

// A pair whose second part's type depends on the first part.
const AB = Sigma("x", c("A"), app(c("B"), v("x")));
const pair = rec(["0", c("a")], ["1", c("b")]);
console.log(show(AB));
attempt("the AB pair", () => typeOf(the(AB, pair)));
console.log(show(normalize(proj(the(AB, pair), "1"))));

// Eta for records: p is the pair of its own two fields.
addAxiom("p", AB);
const rebuilt = rec(["0", proj(c("p"), "0")], ["1", proj(c("p"), "1")]);
console.log(`p = record {0 = p.0; 1 = p.1} : ${equal(AB, c("p"), rebuilt)}`);

// A record type with no fields has one value. Any two are equal.
addAxiom("u", RecTy([]));
addAxiom("w", RecTy([]));
console.log(`u = w at {}                   : ${equal(RecTy([]), c("u"), c("w"))}`);
