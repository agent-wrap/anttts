import { Pi, Lam, lvl, v, app, arrow, c, attempt } from "./terms.ts";
import { addDef } from "./kernel2.ts";
import { N, zero } from "./nat.ts";
import { List } from "./list.ts";
import { add } from "./add.ts";
import { Id, refl } from "./eq.ts";

const L = List(lvl(0), N);

// A "length" that always says zero.
addDef("lazyLength", arrow(L, N), Lam("xs", zero));
const len = (xs: ReturnType<typeof v>) => app(c("lazyLength"), xs);

// The same spec as before, with appending replaced by "keep xs". It holds.
const spec = Pi("xs", L, Pi("ys", L, Id(N, len(v("xs")), add(len(v("xs")), len(v("ys"))))));
attempt("the weak spec", () => addDef("weak", spec, Lam("xs ys", refl)));
