// Addition, from chapter 9, for chapter 10.

import { Lam, lvl, v, app, arrow, c, elim, type Term } from "./terms.ts";
import { addDef } from "./kernel2.ts";
import { N, suc } from "./nat.ts";

addDef("add", arrow(N, arrow(N, N)), Lam("m n", app(elim("ℕ", lvl(0)), Lam("_", N), v("n"), Lam("k ih", suc(v("ih"))), v("m"))));

export const add = (m: Term, n: Term): Term => app(c("add"), m, n);
