# The notation card

<!-- Generated from terms.json by scripts/gen-notation-card.ts. -->
<!-- Do not edit by hand: the book gates compare this file against a -->
<!-- fresh generation and fail CI on any difference. -->

One page to keep open while reading. Every symbol and every piece of
jargon the book uses, how to say it out loud, what it means, and the
chapter that earns it. Nothing here is a prerequisite — each entry is
explained properly where it first appears.

## Symbols

| Notation | Say it | What it means | Ch. |
|---|---|---|---|
| `λ x. t` | lambda | A function: `λ x. body` takes `x` and returns `body`. | [1](ch01.md) |
| `e[a/x]` | substitution | Replace each free occurrence of a variable with a term. | [1](ch01.md) |
| β | beta | The one rule of computation: `(λ x. b) a` steps to `b[a/x]`. | [1](ch01.md) |
| `A → B` | arrow | The type of functions from `A` to `B`. | [3](ch03.md) |
| `Γ ⊢ e : T` | turnstile | The symbol between the context and the rest of a judgment. | [3](ch03.md) |
| `Γ ⊢ e ⇒ T` | infer | Given a term, work out its type. | [3](ch03.md) |
| `(x : A) → B` | pi type | A function type whose result type may mention the argument. | [4](ch04.md) |
| `Type α` | universe | A type whose elements are types. | [4](ch04.md) |
| δ | delta | The rule that unfolds a definition to its value. | [7](ch07.md) |
| η | eta | A rule of equality: a function is equal to `λ x. f x`, a record to the record of its projections. | [7](ch07.md) |
| `{a : A; b : B a}` | record | A list of named fields, where each field's type may mention earlier fields. | [7](ch07.md) |
| `(x : A) × B x` | sigma type | A record of two fields, where the second's type depends on the first. | [7](ch07.md) |
| `elim D` | eliminator | The one function that takes apart a data type: case analysis and recursion that always stops. | [9](ch09.md) |
| ι | iota | The rule that makes an eliminator compute when it meets a constructor. | [9](ch09.md) |
| `refl` | refl | The one constructor of equality: a proof that a value equals itself. | [10](ch10.md) |
| J | J | The eliminator of equality. | [10](ch10.md) |
| `𝕀` | interval | The segment from 0 to 1. Not a type: it stands only as the domain of a Π. | [11](ch11.md) |
| `φ` | cofibration | A formula about dimensions, built from `r = s`, `∧`, `∨`, `⊤` and `⊥`. | [11](ch11.md) |
| `φ ↦ t` | face | One case of a split: a cofibration and the body that applies where it holds. | [11](ch11.md) |
| `[φ₁ ↦ t₁ | … ]` | split | A term given by cases on cofibrations. Its faces must cover and agree where they overlap. | [11](ch11.md) |
| `Ext (i). A [φ ↦ u]` | extension type | The type of lines in `A` that equal `u` where `φ` holds. A path is one with two faces. | [12](ch12.md) |
| `Path A a b` | path | A line from `a` to `b`: `Ext (i). A [i = 0 ↦ a | i = 1 ↦ b]`. | [12](ch12.md) |
| `coe r s (z. A) t` | coe | Coercion: move `t` from `A` at `z = r` to `A` at `z = s`. | [13](ch13.md) |
| `hcom r s A [φ ↦ z. u] b` | h com | Composition: from a cap `b` and tubes `u`, make the lid of the box at `s`. | [13](ch13.md) |
| `φ ↦ z. u` | tube | A side of an `hcom` box: a line in `z`, present where `φ` holds, that starts at the cap. | [13](ch13.md) |
| `Equiv A B` | equivalence | A function whose fibers are all contractible. AnTT's kernel has it built in as `Prim.Equiv`. | [14](ch14.md) |
| `Fiber A B f b` | fiber | The points `x` with a path from `f x` to `b`: a record of the point and the path. | [14](ch14.md) |
| `IsContr C` | contractible | A type with a center and a path from each point to that center. | [14](ch14.md) |
| `V r A B e` | V type | A type that is `A` where `r = 0` and `B` where `r = 1`, glued along the equivalence `e`. | [14](ch14.md) |
| `ua e` | u-a | The path `⟨i⟩ V i A B e` from `A` to `B` in the universe. | [14](ch14.md) |
| `vin r A B e u v` | v-in | An element of a V type: `u` in `A` and `v` in `B`, with `v` equal to `e.0 u` where `r = 0`. | [14](ch14.md) |
| `vproj r A B e t` | v-proj | Takes an element of a V type to `B`: `e.0 t` where `r = 0`, `t` where `r = 1`. | [14](ch14.md) |
| `hcom r s (Type ℓ) [φ ↦ z. B] A` | composite | An `hcom` at the universe. It does not compute: it is a type of its own, whose elements are boxes. | [14](ch14.md) |
| `box r s A [φ ↦ (z. B) u] a` | box | An element of a composite: a cap in `A` and a side on each face. `cap` takes the cap out again. | [14](ch14.md) |
| `loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]` | path constructor | A constructor with dimensions and a boundary. Where a face of the boundary holds, it is that face's term. | [15](ch15.md) |
| `T²` | torus | A square whose opposite sides are glued: a point, two loops, and a square constructor between them. | [15](ch15.md) |
| `Trunc A` | truncation | `A` with any two points joined by a path: only the fact that `A` has an element remains. | [15](ch15.md) |
| `hcom r s X [φ ↦ j. t] b` | f h com | A formal composition: an `hcom` at a data type that is not plain, which is a value of its own. | [15](ch15.md) |
| `tcoe r s (z. X p̄) ⟨ē⟩ t` | t coe | Coercion along the parameters of a data type: the fields are moved and the constructor is built again. | [15](ch15.md) |
| `fcoe r s (z. X p̄ ē) t` | f coe | A formal coercion from one index of a data type to another. It computes only when its ends are the same. | [15](ch15.md) |

## Words

| Term | Say it | What it means | Ch. |
|---|---|---|---|
| **kernel** | kernel | The small component that checks proofs. The only part of a proof assistant that has to be correct. | [1](ch01.md) |
| **term** | term | The tree the kernel checks: variables, functions, calls, and later types too. | [1](ch01.md) |
| **bound variable** | bound variable | A variable that refers to a λ around it. | [1](ch01.md) |
| **free variable** | free variable | A variable with no λ around it that binds it. Its meaning comes from outside. | [1](ch01.md) |
| **closed** | closed | A term with no free variables. | [1](ch01.md) |
| **alpha-equivalence** | alpha equivalence | Two terms that differ only in the names of their bound variables are the same term. | [1](ch01.md) |
| **capture** | capture | A substitution bug: a free variable of the new term ends up bound by a λ it passes under. | [1](ch01.md) |
| **redex** | redex | A call whose function is a λ, so beta can fire. | [1](ch01.md) |
| **normal form** | normal form | A term with no redex left anywhere: the answer of a program. | [1](ch01.md) |
| **index** | index | Chapter 2: a variable written as the number of binders between it and its λ (a de Bruijn index). Chapter 8: an argument of a data type that each constructor may set to its own value. | [2](ch02.md) |
| **type** | type | What a term is allowed to be. The kernel refuses a term with no type. | [3](ch03.md) |
| **judgment** | judgment | One statement of the type checker, such as "in this context, `e` has type `T`". | [3](ch03.md) |
| **bidirectional** | bidirectional | A type checker with two modes: infer a type, or check a term against a given type. | [3](ch03.md) |
| **annotation** | annotation | A term with its type written next to it, `the T e`, so that the kernel can infer it. | [3](ch03.md) |
| **level** | level | The number on a universe. `Type α` lives in `Type (α + 1)`. | [4](ch04.md) |
| **level parameter** | level parameter | A name for a level that a declaration takes, such as `α` in `c {α}`. | [4](ch04.md) |
| **cumulativity** | cumulativity | A rule that lets a type of one level count as a type of every higher level. AnTT has none. | [4](ch04.md) |
| **axiom** | axiom | A name with a type and no value. The kernel trusts it. | [4](ch04.md) |
| **environment** | environment | The names the kernel knows: definitions, axioms and data types. | [4](ch04.md) |
| **Curry–Howard** | Curry Howard | The reading of types as statements and of programs as their proofs. | [5](ch05.md) |
| **proposition** | proposition | A statement. Read as a type, its values are its proofs. | [5](ch05.md) |
| **value** | value | The result of evaluation. | [6](ch06.md) |
| **closure** | closure | A function value: the body's code with the environment it was made in. | [6](ch06.md) |
| **neutral** | neutral | A value stuck on a variable: a head that cannot compute, and a spine of pending operations. | [6](ch06.md) |
| **spine** | spine | The list of operations, such as calls, that wait on a neutral's head. | [6](ch06.md) |
| **de Bruijn level** | de Bruijn level | A variable written as the number of binders opened before it, counted from the outside. | [6](ch06.md) |
| **quote** | quote | Turn a value back into a term. | [6](ch06.md) |
| **NbE** | N B E | Normalization by evaluation: evaluate, then quote, to get a normal form. | [6](ch06.md) |
| **fuel** | fuel | A count of steps. When it runs out, the kernel refuses instead of running forever. | [6](ch06.md) |
| **judge** | judge | The part of the kernel that decides whether two terms are equal. | [7](ch07.md) |
| **definition** | definition | A name with a type and a value. | [7](ch07.md) |
| **definitionally equal** | definitionally equal | Equal by computation and the eta rules, so the kernel sees it alone. | [7](ch07.md) |
| **unit type** | unit type | The record with no fields, `{}`. It has exactly one value. | [7](ch07.md) |
| **conversion** | conversion | The judge's check that two values are equal. | [7](ch07.md) |
| **data type** | data type | A type declared by the list of its constructors. | [8](ch08.md) |
| **constructor** | constructor | One way to build a value of a data type, such as `zero` or `suc`. | [8](ch08.md) |
| **field** | field | A part of a record, or an argument of a constructor. | [8](ch08.md) |
| **parameter** | parameter | An argument of a data type that is the same in every constructor, such as `A` in `List A`. | [8](ch08.md) |
| **nominal** | nominal | A data type's name is part of its identity: a copy with another name is another type. | [8](ch08.md) |
| **strict positivity** | strict positivity | The rule that a data type may occur in a field only to the right of every arrow. | [8](ch08.md) |
| **motive** | motive | The argument of an eliminator that gives the result type for each value. | [9](ch09.md) |
| **method** | method | The argument of an eliminator that handles one constructor. | [9](ch09.md) |
| **induction hypothesis** | induction hypothesis | The answer for a smaller value, which the eliminator gives to a method. | [9](ch09.md) |
| **recursive field** | recursive field | A field whose type ends in the data type itself, such as `Tree` or `ℕ → Tree`. | [9](ch09.md) |
| **large elimination** | large elimination | An eliminator whose motive returns types. | [9](ch09.md) |
| **induction** | induction | A proof by the eliminator, with a motive that returns a statement. | [9](ch09.md) |
| **cong** | cong | From `x = y`, a proof of `f x = f y`. | [10](ch10.md) |
| **dimension** | dimension | A point of the interval: `0`, `1`, or a variable of `𝕀`. | [11](ch11.md) |
| **pretype** | pretype | A form with no level, such as `(i : 𝕀) → A`. No universe contains it. | [11](ch11.md) |
| **generic point** | generic point | A dimension variable that nothing is known about. A cofibration holds when it holds there. | [11](ch11.md) |
| **union-find** | union find | The table of a context's equations between dimensions: each variable points at what it equals. | [11](ch11.md) |
| **clause** | clause | A list of equations that must all hold. A cofibration is a list of clauses, joined by ∨. | [11](ch11.md) |
| **dead position** | dead position | A body under a face that can never hold. It is never typed, but it is still sorted. | [11](ch11.md) |
| **boundary** | boundary | The faces of an extension type, with their bodies: what an element must be where each face holds. | [12](ch12.md) |
| **function extensionality** | function extensionality | Two functions that agree at every input are equal. With paths it is a one-line proof. | [12](ch12.md) |
| **proposition symbol** | proposition symbol | A cofibration constant with no proof. It holds only where a context assumes it. | [12](ch12.md) |
| **seal** | seal | A definition whose body is visible only where its proposition symbols hold. | [12](ch12.md) |
| **Kan** | Kan | A type that has `coe` and `hcom`. Every type of AnTT is Kan, and no pretype is. | [13](ch13.md) |
| **regularity** | regularity | The equation "coe along a constant line is the identity". AnTT does not have it. | [13](ch13.md) |
| **core text** | core text | The text form that AnTT's kernel reads: declarations and terms with nothing left to fill in. | [14](ch14.md) |
| **univalence** | univalence | An equivalence between two types gives a path between them in the universe. In AnTT it is `ua e`, built from a V type. | [14](ch14.md) |
| **higher inductive type** | higher inductive type | A data type with constructors that build paths as well as points, such as the circle. | [15](ch15.md) |
| **plain** | plain | A data declaration with no constructor that has a dimension and no sort with an index. `hcom` goes through its constructors. | [15](ch15.md) |
| **forgery** | forgery | A closed term of type `Empty` that a kernel accepts: a proof of false. | [16](ch16.md) |
| **canonicity** | canonicity | Every closed term of a data type computes to one of its constructors. | [16](ch16.md) |
| **wrong yes** | wrong yes | A text that a kernel accepted and should have refused. | [16](ch16.md) |
| **device** | device | A part of a kernel that only saves time or memory, such as a memo of calls. If it is wrong, it can change a verdict. | [16](ch16.md) |
| **plain way** | plain way | A build of AnTT's kernel with its devices off. Its verdicts must equal the usual build's. | [16](ch16.md) |
| **soundness** | soundness | A kernel accepts no closed term of type `Empty`, so it proves nothing false. | [16](ch16.md) |
| **fixture** | fixture | A file of core text whose first line states the verdict a kernel must give: `-- expect: accept`, or `-- expect: reject [Kind] name`. | [18](ch18.md) |
| **sidecar** | sidecar | The file `X.core.nf` beside a fixture: the normal form that line 2 names, byte for byte. | [18](ch18.md) |
| **twin** | twin | The accept fixture beside a reject fixture: the nearby text that must pass, so that the pair marks the edge of a rule. | [18](ch18.md) |
| **de Bruijn criterion** | de Bruijn criterion | The program that checks proofs must be small and simple enough for a person to check, or to write again, however large the rest of the system is. | [18](ch18.md) |

## Two conventions worth stating once

**The inference bar.** A rule written as a fraction —
premises above a horizontal line, conclusion below — reads "if
everything above the line holds, then the thing below it holds".

**Rule tags.** `[R: J2.β]` in a chapter is a citation into
[the rules appendix](../docs/RULES.md), where every rule of the kernel
has its AnTT row id, the AnTT document that states it, the place in
AnTT's own kernel, and the function in this one. On a first read they
are footnotes. [The same rules as inference rules](../docs/rules.pdf)
are a PDF beside it.
