import { Lam, Type, v, c, app, the, arrow, show } from "./terms.ts";
import { addAxiom, evaluate, apply } from "./kernel2.ts";

addAxiom("A", Type(0));
const empty = { vals: [], levels: {} };

// A redex, evaluated. The value is the axiom A, with nothing applied.
const redex = app(the(arrow(Type(0), Type(0)), Lam("X", v("X"))), c("A"));
console.log(JSON.stringify(evaluate(empty, redex)));

// A function, evaluated, is a closure: its body, and the values it can see.
const k = evaluate(empty, Lam("x y", v("x")));
if (k.tag === "lam") console.log(`closure: sees ${k.body.env.vals.length} value(s), body ${show(k.body.body, ["x"])}`);

// Apply it to A. The result is another closure, which now sees A.
const kA = apply(k, evaluate(empty, c("A")));
if (kA.tag === "lam") console.log(`closure: sees ${kA.body.env.vals.length} value(s), body ${show(kA.body.body, ["y", "x"])}`);
