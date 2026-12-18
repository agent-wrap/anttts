import { Antt } from "./antt.ts";
import { circle } from "./hits.ts";

const k = new Antt();
k.load(circle);

// Write the type of the method for loop. It is a path in the motive P,
// over loop, with base's method b at both ends.
const loopMethod = "TODO";

const ok = k.load(`
ind : (P : S¹ → Type 0) (b : P base) (l : ${loopMethod}) (x : S¹) → P x
ind = λ P b l x. elim S¹ {0} P b l x
`);
console.log(ok ? "✓ ind" : "✗ ind");
