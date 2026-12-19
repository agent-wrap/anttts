import { Pi, Lam, lvl, v, app, arrow, c, elim, attempt } from "./terms.ts";
import { addDef } from "./kernel2.ts";
import { N, zero, suc } from "./nat.ts";
import { List, cons } from "./list.ts";
import { add } from "./add.ts";
import { Id, refl } from "./eq.ts";

const L = List(lvl(0), N);
addDef("append", arrow(L, arrow(L, L)), Lam("xs ys",
  app(elim("List", lvl(0), lvl(0)), N, Lam("_", L), v("ys"), Lam("h t ih", cons(v("h"), v("ih"))), v("xs"))));
const append = (xs: ReturnType<typeof v>, ys: ReturnType<typeof v>) => app(c("append"), xs, ys);

// A "length" that always says zero.
addDef("lazyLength", arrow(L, N), Lam("xs", zero));
const len = (xs: ReturnType<typeof v>) => app(c("lazyLength"), xs);

// The spec of section 4. Both sides compute to zero, so refl proves it.
const spec = Pi("xs", L, Pi("ys", L, Id(N, len(append(v("xs"), v("ys"))), add(len(v("xs")), len(v("ys"))))));
attempt("the spec of section 4", () => addDef("length-append", spec, Lam("xs ys", refl)));

// One more statement pins length down: a cons adds one.
const consOne = Pi("h", N, Pi("xs", L, Id(N, len(cons(v("h"), v("xs"))), suc(len(v("xs"))))));
attempt("a cons adds one", () => addDef("cons-one", consOne, Lam("h xs", refl)));
