import { Pi, Lam, Type, RecTy, rec, lvl, lv, v, app, arrow, c, data, elim, show, attempt } from "./terms.ts";
import { addData, addDef, typeOf } from "./kernel2.ts";
import { N, zero, suc } from "./nat.ts";
import { Id } from "./eq.ts";

console.log(`elim Id {α, β} :\n  ${show(typeOf(elim("Id", lv("α"), lv("β")), ["α", "β"]))}`);

// Chapter 9's IsZero, and Empty.
addData({ name: "Empty", levels: [], params: [], indices: [], level: lvl(0), cons: [] });
addDef("IsZero", arrow(N, Type(0)), Lam("n", app(elim("ℕ", lvl(1)), Lam("_", Type(0)), RecTy([]), Lam("k ih", data("Empty")), v("n"))));

// zero is not suc n: from a proof of zero = suc n, build an Empty.
// J carries the value of {} along the proof, to IsZero (suc n).
const noConfusion = Lam("n p", app(elim("Id", lvl(0), lvl(0)), N, zero, Lam("y _", app(c("IsZero"), v("y"))), rec(), suc(v("n")), v("p")));
attempt("zero ≠ suc n", () => addDef("zero≠suc", Pi("n", N, arrow(Id(N, zero, suc(v("n"))), data("Empty"))), noConfusion));
