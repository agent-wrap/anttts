import { Pi, Lam, lvl, v, app, arrow, c, elim, attempt } from "./terms.ts";
import { addDef } from "./kernel2.ts";
import { N, zero, suc } from "./nat.ts";
import { List, cons } from "./list.ts";
import { add } from "./add.ts";
import { Id, refl, cong } from "./eq.ts";

const L = List(lvl(0), N);
const walk = (motive: ReturnType<typeof Lam>, onNil: ReturnType<typeof v>, onCons: ReturnType<typeof Lam>, xs: ReturnType<typeof v>) =>
  app(elim("List", lvl(0), lvl(0)), N, motive, onNil, onCons, xs);

// The program: append two lists, and count a list.
addDef("append", arrow(L, arrow(L, L)), Lam("xs ys", walk(Lam("_", L), v("ys"), Lam("h t ih", cons(v("h"), v("ih"))), v("xs"))));
addDef("length", arrow(L, N), Lam("xs", walk(Lam("_", N), zero, Lam("h t ih", suc(v("ih"))), v("xs"))));
const len = (xs: ReturnType<typeof v>) => app(c("length"), xs);
const append = (xs: ReturnType<typeof v>, ys: ReturnType<typeof v>) => app(c("append"), xs, ys);

// The spec: appending adds the lengths.
const spec = Pi("xs", L, Pi("ys", L, Id(N, len(append(v("xs"), v("ys"))), add(len(v("xs")), len(v("ys"))))));

// The proof, by induction on xs.
const motive = Lam("xs", Id(N, len(append(v("xs"), v("ys"))), add(len(v("xs")), len(v("ys")))));
const step = Lam("h t ih", cong(N, N, Lam("m", suc(v("m"))), len(append(v("t"), v("ys"))), add(len(v("t")), len(v("ys"))), v("ih")));
const proof = Lam("xs ys", walk(motive, refl, step, v("xs")));

attempt("length-append", () => addDef("length-append", spec, proof));
