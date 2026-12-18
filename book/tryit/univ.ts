// Core text that several blocks of chapter 14 load first.

export const bool = `
data Bool : Type 0 where
  true  : Bool
  false : Bool

not : Bool → Bool
not = λ b. elim Bool {0} (λ _. Bool) false true b
`;

// not is an equivalence. The proof that its fibers are contractible is
// an axiom here: transport from 0 to 1 never reads it.
export const notEquiv = `
axiom c : (y : Bool) → IsContr {0} (Fiber {0} Bool Bool not y)

notEquiv : Equiv {0} Bool Bool
notEquiv = record { 0 = not; 1 = c }
`;

// Two types and an equivalence between them, with nothing known about
// them, so that normal forms show the rules and nothing else.
export const someEquiv = `
axiom A : Type 0
axiom B : Type 0
axiom e : Equiv {0} A B
axiom a : A
axiom b : B
`;
