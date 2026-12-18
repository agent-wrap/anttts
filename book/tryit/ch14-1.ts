import { Antt } from "./antt.ts";
import { bool } from "./univ.ts";

const k = new Antt();
k.load(bool);

// Fiber, IsContr and Equiv are built in. Each one unfolds to a Σ type.
k.load(`
FiberOfNot : Bool → Type 0
FiberOfNot = λ y. Fiber {0} Bool Bool not y

ContrBool : Type 0
ContrBool = IsContr {0} Bool
`);
k.nf("FiberOfNot");
k.nf("ContrBool");

// A point of the fiber over true: an x, and a path from not x to true.
k.load(`
overTrue : Fiber {0} Bool Bool not true
overTrue = record { 0 = false; 1 = ⟨_⟩ true }
`);
k.load(`
wrong : Fiber {0} Bool Bool not true
wrong = record { 0 = true; 1 = ⟨_⟩ true }
`);

// An equivalence is a function and a proof, not a function and its inverse.
k.load(`
twoFunctions : Equiv {0} Bool Bool
twoFunctions = record { 0 = not; 1 = not }
`);
