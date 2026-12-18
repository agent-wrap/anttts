// Seven of AnTT's fixtures, copied byte for byte from its fixtures/ folder
// (Apache-2.0, Copyright 2026 Anthropic PBC), with the .core.nf sidecar
// where line 2 names a definition. The site has no files, so they are strings.

export interface Fixture {
  path: string;
  text: string;
  nf?: string;
}

export const fixtures: Fixture[] = [
  {
    path: "accept/core/TypeInTypeTwin.core.antt",
    text: `-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Twin of reject/core/TypeInType.core.antt: one universe up, Type 0 : Type 1 is fine.

U : Type 1
U = Type 0

Up {α} : Type (α + 1)
Up = Type α
`,
  },
  {
    path: "reject/core/TypeInType.core.antt",
    text: `-- expect: reject [TypeMismatch] U
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Type ℓ : Type ℓ is refused: Type 0 has type Type 1, and universes are
-- not cumulative either, so nothing but Type 1 will do. Twin: accept/core/TypeInTypeTwin.core.antt.

U : Type 0
U = Type 0
`,
  },
  {
    path: "reject/core/Russell.core.antt",
    text: `-- expect: reject [TypeMismatch] SET
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Russell's paradox, after cctt's tests/Russell.cctt, without data types.
-- cctt derives false from  inductive SET := set (X : U) (f : X → SET)  using U : U.
-- Here SET is Church-encoded, with the result type R a parameter so
-- that the only large quantifier left is the one that matters: a node ranges over an index
-- type X : Type 0, and for SET R to be a small type (so that X could be SET R itself, as the
-- paradox needs) the Π over X : Type 0 would have to live in Type 0 — which predicativity
-- refuses: it lives in Type 1. That is exactly the step where the hierarchy stops the
-- paradox. The inductive form of cctt's file fails
-- at SET's signature level instead. Twin: accept/core/RussellTwin.core.antt.

Empty : Type 1
Empty = (A : Type 0) → A

SET : Type 0 → Type 0
SET = λ R. ((X : Type 0) → (X → R) → R) → R
`,
  },
  {
    path: "accept/cubical/KanIdentities.core.antt",
    text: `-- expect: accept
-- nf: onTheDiagonal
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- The two identities every Kan operation satisfies by definition (docs/kernel/cubical.md, the
-- boundary of hcom's type and coe's rule): on the diagonal r = s both are the identity, and on
-- a true face hcom is its tube at s. Both are pinned as normal forms at a type VARIABLE, where
-- nothing else could make them compute.

onTheDiagonal : (A : Type 0) (i : 𝕀) (a : A) → A
onTheDiagonal = λ A (i : 𝕀) a. hcom i i A [ i = 0 ↦ j. a ] (coe i i (j. A) a)

onATrueFace : (A : Type 0) (a b : A) (p : Path A a b) → A
onATrueFace = λ A a b p. hcom 0 1 A [ 0 = 0 ↦ j. p @ j ] a

trueFaceIsTheTube : (A : Type 0) (a b : A) (p : Path A a b) → Path A (onATrueFace A a b p) b
trueFaceIsTheTube = λ A a b p. ⟨i⟩ b
`,
    nf: "λ A. λ (i : 𝕀). λ a. a",
  },
  {
    path: "reject/hits/ConstantFace.core.antt",
    text: `-- expect: reject [InvalidSignature] C
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- A face whose equation always holds (i = i, 0 = 0) or never holds (0 = 1) says nothing: the
-- constructor would be its face everywhere, or the face's term could never be reached or checked
-- (docs/kernel/hits.md). Refused as a signature error.
data C : Type 0 where
  pt : C
  l  : (i : 𝕀) → C [i = i ↦ pt]
`,
  },
  {
    path: "reject/universe/VinImage.core.antt",
    text: `-- expect: reject [BoundaryMismatch] bad
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- \`vin i A B e u v\` requires v ≡ e.0 u under i = 0 (docs/kernel/universe.md): the B-component must be
-- the equivalence's image of the A-component, or the element's two faces would not be related
-- by e. Here v is an arbitrary b.

bad : (A B : Type 0) (e : Equiv {0} A B) (a : A) (b : B) (i : 𝕀) → V i A B e
bad = λ A B e a b (i : 𝕀). vin i A B e a b
`,
  },
  {
    path: "accept/universe/UaNot.core.antt",
    text: `-- expect: accept
-- nf: notTwice
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Transport along univalence computes (docs/kernel/universe.md "Coercion at V", the redtt form
-- of App. B's rule): coe 0⇝1 (x. V x A B e) a ≡ coe 0⇝1 (_. B) (e.0 a), and coe at a closed data
-- sort is the identity (docs/kernel/kan-data.md), so transporting a closed boolean along
-- \`ua notEquiv\` applies \`not\`. The contractibility half of the equivalence is a parameter: the
-- forward rule never inspects it (backward, coe 1⇝0 goes through the center of contraction and
-- would). \`notTwice\` transports there and back again and is pinned as the normal form \`true\`
-- under the abstract proof.

data Bool : Type 0 where
  true  : Bool
  false : Bool

not : Bool → Bool
not = λ b. elim Bool {0} (λ _. Bool) false true b

IsEquivNot : Type 0
IsEquivNot = (b : Bool) → IsContr {0} (Fiber {0} Bool Bool not b)

notEquiv : IsEquivNot → Equiv {0} Bool Bool
notEquiv = λ c. record { 0 = not; 1 = c }

uaNot : IsEquivNot → Path (Type 0) Bool Bool
uaNot = λ c. ⟨x⟩ V x Bool Bool (notEquiv c)

transport : (A B : Type 0) → Path (Type 0) A B → A → B
transport = λ A B p a. coe 0 1 (x. p @ x) a

notByTransport : IsEquivNot → Bool → Bool
notByTransport = λ c. transport Bool Bool (uaNot c)

onTrue : (c : IsEquivNot) → Path Bool (notByTransport c true) false
onTrue = λ c. ⟨_⟩ false

onFalse : (c : IsEquivNot) → Path Bool (notByTransport c false) true
onFalse = λ c. ⟨_⟩ true

notTwice : IsEquivNot → Bool
notTwice = λ c. notByTransport c (notByTransport c true)

-- to the middle of the line the transported value is a vin over the starting point
toTheMiddle : (c : IsEquivNot) (j : 𝕀) → V j Bool Bool (notEquiv c)
toTheMiddle = λ c (j : 𝕀). coe 0 j (x. uaNot c @ x) true

middleIsVin : (c : IsEquivNot) (j : 𝕀)
            → Path (V j Bool Bool (notEquiv c)) (toTheMiddle c j) (vin j Bool Bool (notEquiv c) true (coe 0 j (z. Bool) false))
middleIsVin = λ c (j : 𝕀). ⟨_⟩ toTheMiddle c j
`,
    nf: "λ c. true",
  },
];
