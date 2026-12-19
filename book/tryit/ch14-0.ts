import { Antt } from "./antt.ts";

// Each Antt is a fresh kernel. load checks core text and prints what
// it admitted; nf prints a normal form.
const k = new Antt();
k.load(`
-- A data type: one constructor per line (chapter 8).
data Bool : Type 0 where
  true  : Bool
  false : Bool

-- A declaration: its type, then its value. elim takes a level in
-- braces, the motive, a method per constructor, the target (chapter 9).
not : Bool → Bool
not = λ b. elim Bool {0} (λ _. Bool) false true b

-- An axiom: a type and no value (chapter 4).
axiom A : Type 0

-- A pair type, a record value and a projection (chapter 7).
-- The fields of a pair are named 0 and 1.
Pair : Type 0
Pair = (x : Bool) × Bool

p : Pair
p = record { 0 = true; 1 = false }

second : Bool
second = p.1

-- A path, and a path applied to a dimension (chapter 12).
same : Path Bool true true
same = ⟨i⟩ true

atZero : Bool
atZero = same @ 0

-- coe along a line of types z. A (chapter 13).
moved : Bool
moved = coe 0 1 (z. Bool) true
`);
k.nf("second");
k.nf("atZero");
k.nf("moved");
