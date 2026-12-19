import { v, app, arrow, Lam, the, attempt, Refusal } from "./terms4.ts";
import { rules, addDef } from "./kernel4.ts";
import { Empty } from "./forge.ts"; // TODO: import what you give id

// Switch off the check of an argument. id takes an Empty, so
// id applied to anything has type Empty. Give it something you
// already have: forge.ts exports tt and ff.
rules.checkArg = false;
const id = the(arrow(Empty, Empty), Lam("x", v("x")));
const bottom = app(id, v("TODO"));

try {
  addDef("bottom", Empty, bottom);
  console.log("✓ forged ⊥ with the argument check off");
  rules.checkArg = true;
  attempt("the same, rule on", () => addDef("bottom′", Empty, bottom));
} catch (err) {
  if (!(err instanceof Refusal)) throw err;
  console.log(`✗ ${err.message}`);
}
