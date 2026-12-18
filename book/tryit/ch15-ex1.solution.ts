import { Antt } from "./antt.ts";
import { circle } from "./hits.ts";

const k = new Antt();
k.load(circle);

// Write the type of the method for loop. It is a path in the motive P,
// over loop, with base's method b at both ends.
// Ext (i. P (loop i)) [i = 0 ↦ b | i = 1 ↦ b] is the same type.
const loopMethod = "PathP (i. P (loop i)) b b";

const ok = k.load(`
ind : (P : S¹ → Type 0) (b : P base) (l : ${loopMethod}) (x : S¹) → P x
ind = λ P b l x. elim S¹ {0} P b l x
`);
console.log(ok ? "✓ ind" : "✗ ind");
