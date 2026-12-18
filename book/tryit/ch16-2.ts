import { v, c, app, arrow, Lam, lvl, data, con, elim, attempt } from "./terms4.ts";
import { type DataDecl, rules, addData, addDef, typeOf } from "./kernel4.ts";
import { Empty } from "./forge.ts";

// A Bad holds a function that takes a Bad: Bad is left of an arrow
// in its own constructor.
const Bad = data("Bad");
const decl: DataDecl = { name: "Bad", levels: [], params: [], indices: [], level: lvl(0),
  cons: [{ name: "bad", fields: [["f", arrow(Bad, Empty)]], targets: [] }] };
attempt("Bad, rule on", () => addData(decl));

rules.positivity = false;
attempt("Bad, rule off", () => addData(decl));

// Open a Bad and feed it to its own function.
attempt("notBad", () => addDef("notBad", arrow(Bad, Empty),
  Lam("b", app(elim("Bad", lvl(0)), Lam("_", Empty), Lam("f ih", app(v("f"), v("b"))), v("b")))));
attempt("bottom", () => addDef("bottom", Empty, app(c("notBad"), con("Bad", "bad", c("notBad")))));
attempt("its type", () => typeOf(c("bottom")));
