import { type Expr, bvar, free, lam, app, show, instantiate } from "./ch02.ts";

// The reverse of instantiate: turn the free variable `name` into #0,
// ready for a binder to be wrapped around the result. Under `depth`
// binders of the term itself, #0 of the new binder is written #depth.
// Indices that already point out move one further out.
function abstract(e: Expr, name: string, depth = 0): Expr {
  switch (e.kind) {
    case "var":
      return e.idx >= depth ? bvar(e.idx + 1) : e;
    case "free":
      return e; // TODO: the variable being abstracted becomes an index
    case "app":
      return app(abstract(e.fn, name, depth), abstract(e.arg, name, depth));
    case "lam":
      return lam(abstract(e.body, name, depth)); // TODO: one binder deeper
  }
}

// λ x y. x y, written with a name and then abstracted.
const named = lam(app(free("x"), bvar(0)));
const closed = lam(abstract(named, "x"));
console.log(`${show(closed) === "λ. λ. #1 #0" ? "✓" : "✗"} ${show(closed)}`);

// Round trip: abstract a name, instantiate it back, same term.
const back = instantiate(abstract(named, "x"), free("x"));
console.log(`${show(back) === show(named) ? "✓" : "✗"} round trip: ${show(back)}`);
