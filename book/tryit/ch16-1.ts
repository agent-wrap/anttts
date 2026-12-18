import { c, attempt } from "./terms4.ts";
import { rules, addDef, typeOf } from "./kernel4.ts";
import { Empty } from "./forge.ts";

// loop is defined as loop. With the rule on, the name is not there yet.
attempt("loop, rule on", () => addDef("loop", Empty, c("loop")));

rules.ownName = false;
attempt("loop, rule off", () => addDef("loop", Empty, c("loop")));
attempt("its type", () => typeOf(c("loop")));
