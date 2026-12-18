import { Lam, lvl, v, app, arrow, c, elim, show, attempt } from "./terms.ts";
import { addDef, normalize } from "./kernel2.ts";
import { N, zero, suc, num } from "./nat.ts";

// add m n: walk down m. At zero, the answer is n. At suc, add one
// to the answer for the smaller number.
const add = Lam("m n", app(elim("ℕ", lvl(0)), Lam("_", N), v("n"), Lam("k ih", suc(v("ih"))), v("m")));
attempt("def add", () => addDef("add", arrow(N, arrow(N, N)), add));

console.log(show(normalize(app(c("add"), num(2), num(3)))));
console.log(show(normalize(Lam("n", app(c("add"), zero, v("n"))))));
console.log(show(normalize(Lam("n", app(c("add"), v("n"), zero)))));
