# The rules of the kernel

This appendix maps every rule of AnTT to the TypeScript function that states it. The row ids are AnTT's own (`docs/kernel/theory.md`, `theory-data.md`, `theory-universe.md` in the AnTT repository). The last column is the Rust place, copied from AnTT's `docs/kernel/judge-rules.md`, so that a reader can compare the two kernels rule by rule.
Every row is also written as an inference rule, with each difference between AnTT's theory and this kernel marked, in [rules.tex](rules.tex) and its build [rules.pdf](rules.pdf) (the build command is at the top of `rules.tex`; `bun run test/rules-tex.ts` checks that each id has one rule).

## How to cite a row

Every id has its own anchor, `<a id="…">`, so that a link stays correct when a heading changes. The anchor is the id in lower case, with Greek letters spelled out and each `.` written as `-`:

| id | anchor |
|---|---|
| J2.β | `#j2-beta` |
| P3.η | `#p3-eta` |
| Δ1.2 | `#delta1-2` |
| HΠ.1 | `#hpi-1` |
| B1ᴰ | `#b1d` |
| 19.3 | `#19-3` |

`bun run rules` checks this file: every anchor is unique, every id of `judge-rules.md` has an anchor, and every TypeScript function named here exists.

## What the columns say

- **AnTT**: the document and section that state the row.
- **TypeScript**: the file in `src/kernel/` and the function. "stage N, not yet written" marks a rule of a later stage of this kernel: 2 is the interval, cofibrations, extension types, sealed definitions and symbols; 3 is higher inductive types; 4 is `coe` and `hcom`, including at data types; 5 is V types and composites.
- **Rust**: where AnTT's own judge states the row.

This kernel states only the rules. AnTT's judge also has *devices* that make it fast: lowered code and a register machine, memo tables, attempts, rent and drafts (`docs/kernel/judge.md`, "The devices"). This kernel has only one of them: conversion first asks whether the two values are one value, the same object or closures of one term in one environment (conv.ts `same`). AnTT gets that test from its hash-consed values (conv.rs `same`); without it, a check that compares two copies of a large eliminator's methods does not end in practice. Where the Rust column names another device (for example "in code: code.rs …"), the TypeScript column has no counterpart.

## Rules that have no row in the theory

| rule | TypeScript |
|---|---|
| <a id="names"></a>Names (`signatures.md`, "Names"): a definition, a record and a sort take a name that nothing else has; a constructor takes a name that no definition, record or sort has, and that no other name of its own declaration has (constructors of different declarations may share one). The names of the kernel's own definitions are taken from the start | kernel.ts `addData`, `fresh`; globals.ts `taken`, `takenByItem`, `KERNEL_NAMES`; prelude.ts `installPrelude` |
| <a id="scope"></a>Scope: every variable index, definition, sort, record and level parameter in a term refers to something that exists (a variable index is a whole number), and every level argument list has the right length. Every level is written as AnTT can store it: whole numbers, the constant at most 2²⁴, each offset at most the constant, the parameters increasing (saturated normal form, level.ts); anything else is refused (LevelTooLarge for a number, LevelScope for a parameter), because a constant of -2⁶⁰ is its own successor and gives Type : Type | walk.ts `walk`, `walkLevel` |
| <a id="steps"></a>A limit on work: one door takes at most `stepLimit` steps; past it, the verdict is `ResourceLimit`, neither yes nor no | globals.ts `tick`; kernel.ts `door` |
| <a id="on-the-face"></a>Agreement premises (`cubical.md`, "Agreement premises"): what a premise reads under a face is made on that face, the term and the type both, because a value made off the face is computed where it was made. And `e @ r̄` on a definition takes the boundary from the definition's type where a face holds, without an unfold | check.ts `tubesAt`, `inferExt`, `checkExtLam`, `sortOf`, `check`, the arm at InS; eval.ts `extApp`, with `gluedType` |
| <a id="positivity"></a>Strict positivity (`signatures.md` R1): the kernel's form of a data declaration cannot express a negative occurrence, because a recursive field gives only its domains and its indices. The reader, which is not trusted, finds the shape in the text (`NotStrictlyPositive`) | globals.ts `FieldDecl` |
## Sections 2 to 7, 9 and 10, and Δ1, Δ2, Δ5 to Δ7

| ids | AnTT | TypeScript | Rust (judge-rules.md) |
|---|---|---|---|
| <a id="f1"></a>F1, <a id="l3"></a>L3, <a id="t2"></a>T2, <a id="j8-a1"></a>J8.a1, <a id="j8-a2"></a>J8.a2, <a id="j8-a3"></a>J8.a3, <a id="j9-q"></a>J9.q, <a id="j9-w"></a>J9.w, <a id="j9-w2"></a>J9.w2, <a id="k0"></a>K0, <a id="k1"></a>K1, <a id="k2"></a>K2, <a id="k3"></a>K3, <a id="k4"></a>K4, <a id="k5"></a>K5, <a id="k6"></a>K6, <a id="k11"></a>K11, <a id="k12"></a>K12, <a id="9-3"></a>9.3 | theory.md §2 | no code: the framework, laws of the decided relation, or claims about a kernel | none: the framework, laws of the decided relation, or claims about a kernel |
| <a id="f6"></a>F6 | theory.md §2 | conv.ts `conv`, `convTy`, `convSpine`: values are compared part by part | congruence, as far as it is a rule here: conv.rs `alike`, `one_layer`, `spines`, `principals`, `arguments`, `coercions`, `as_functions` |
| <a id="f2"></a>F2, <a id="f5"></a>F5, <a id="j1-f"></a>J1.f, <a id="t1"></a>T1, <a id="t1-f"></a>T1.f, <a id="t4-2"></a>T4.2, <a id="r2"></a>R2, <a id="r6"></a>R6 | theory.md §2 | check.ts `sortOf`; two types are compared as types by conv.ts `convTy` | check.rs `sort_of`, `Sort`; two elements of a universe are compared as types: conv.rs `heads` |
| <a id="f3"></a>F3, <a id="f7"></a>F7, <a id="j2-f"></a>J2.f, <a id="j3-f"></a>J3.f, <a id="j4-f"></a>J4.f, <a id="j5-f"></a>J5.f, <a id="r1"></a>R1 | theory.md §2 | check.ts `infer`, the arm at Pi (J2.f); J3.f to J5.f: `sortOf`, `piSort` (a Π over 𝕀, 𝔽 or [φ] is a pretype) | check.rs `sort_of_form`, the arm at Π, with `with_level`; for a definition also `definition` |
| <a id="f4"></a>F4, <a id="j6-f"></a>J6.f | theory.md §2 | check.ts `sortOf`, the arm at SubTy: a subtype is a pretype | check.rs `sort_of_form`, the arm at a subtype |
| <a id="i1"></a>I1, <a id="c1"></a>C1, <a id="l4"></a>L4, <a id="j9-v2"></a>J9.v2, <a id="j9-v3"></a>J9.v3 | theory.md §9 | walk.ts `walk`, `classOf`, `walkAt` (places and classes of variables; a proof variable stands nowhere); as an argument: check.ts `checkArg`, `checkDim`, `checkCof`; the values: eval.ts `evaluate` | by the text: load.rs `read` (places), `walk` (classes of variables; a proof variable stands nowhere); as an argument: check.rs `argument`; the values: cube.rs `eval_cube` |
| <a id="c2-1"></a>C2.1, <a id="j0-p"></a>J0.p, <a id="j9-s4"></a>J9.s4 | theory.md §3 | check.ts `checkArg`, the arm at PrfTy: the proof is `*`, and φ holds in the branch | check.rs `argument`, the arm at [φ]: the proof is `*`, and φ is ⊤ |
| <a id="c3-1"></a>C3.1 | theory.md §3 | cof.ts `entails`, `cofEquiv` | cof.rs `equivalent`, `entails` |
| <a id="c4-1"></a>C4.1, <a id="c8-1"></a>C8.1, <a id="c8-2"></a>C8.2, <a id="j0-2a"></a>J0.2a, <a id="j0-2b"></a>J0.2b, <a id="j0-4b"></a>J0.4b | theory.md §3 | cof.ts `holds`: a cofibration is evaluated at the branch's generic point, and `r = s` holds when r and s have one representative (`Branch`, `dimKey`) | cof.rs `cof_eq`; a cofibration holds when it is ⊤: cube.rs `holds` |
| <a id="c4-2"></a>C4.2, <a id="j0-1"></a>J0.1, <a id="j0-4a"></a>J0.4a, <a id="j0-5b"></a>J0.5b, <a id="j0-5c"></a>J0.5c | theory.md §3 | cof.ts `Branch`, its `equate`: an assumed `r = s` joins two classes of the union-find, so that no term is substituted | cof.rs `split`, `equate`: an assumed clause becomes a substitution; subst.rs `subst` |
| <a id="c5"></a>C5 | theory.md §3 | no code: no raw term writes ∀ | cof.rs `for_all` |
| <a id="c6-1"></a>C6.1, <a id="c6-2"></a>C6.2, <a id="j0-5a"></a>J0.5a | theory.md §3 | cof.ts `holds`, `split`, the arms at CofAnd | cof.rs `cof_and`, `split` |
| <a id="c7-1"></a>C7.1, <a id="c7-2"></a>C7.2, <a id="j0-6a"></a>J0.6a, <a id="j0-6b"></a>J0.6b | theory.md §3 | cof.ts `holds`, `split`, `disjuncts`, the arms at CofOr | cof.rs `cof_or` |
| <a id="c9"></a>C9 | theory.md §3 | check.ts `checkCof`, the arm at CofSym; walk.ts `walk`; cof.ts `holds`, the arm at CofSym | load.rs `reference`; cube.rs `eval_cube`, the arms at a symbol |
| <a id="c10"></a>C10 | theory.md §3 | kernel.ts `addSymbol`; globals.ts `symbolEntails`; cof.ts `Branch`, its `withSymbol` | held.rs `install_symbol`, `symbol_holds`, `assume_all`, `join` |
| <a id="l1"></a>L1, <a id="j0-7a"></a>J0.7a, <a id="j0-7b"></a>J0.7b, <a id="j0-c5"></a>J0.c5, <a id="r3"></a>R3 | theory.md §4 | cof.ts `clauses`, and the loops over them: check.ts `under`, conv.ts `underCof`. With no clause nothing runs | cof.rs `clauses`, and the loops over them: check.rs `under`, conv.rs `under_each`, `cover`. With no clause nothing runs |
| <a id="l2-f"></a>L2.f, <a id="l6"></a>L6, <a id="x1-elem"></a>X1-elem | theory.md §4 | check.ts `check`, the arm at Sys, with `systemFaces`, `agreement` | check.rs `check_cube`, the arm at a system: `covered`, `partial_element`, `overlaps` |
| <a id="l2-1"></a>L2.1, <a id="l2-2"></a>L2.2, <a id="l2-3"></a>L2.3, <a id="x1-face"></a>X1-face, <a id="x1-eta"></a>X1-η | theory.md §4 | eval.ts `system`, `pickFace`, `splitFaces`; a stuck split computes once its branch decides it: eval.ts `refire` | cube.rs `eval_cube`, the arm at a system, with `first_face` |
| <a id="l5"></a>L5, <a id="x1-form"></a>X1-form, <a id="j7-f"></a>J7.f | theory.md §4 | check.ts `systemSort`, called by `sortOf` and `typeLevel` | check.rs `sort_of_form`, the arm at a system |
| <a id="x1-ext"></a>X1-ext, <a id="j8-c2"></a>J8.c2, <a id="j8-c3"></a>J8.c3, <a id="j8-c4"></a>J8.c4, <a id="j8-c5"></a>J8.c5 | theory.md §4 | conv.ts `convStep`, the arm at Pi, with `underCof` for a domain [φ] | conv.rs `heads`, the arm at two Π |
| <a id="t3"></a>T3, <a id="j8-b"></a>J8.b | theory.md §5 | conv.ts `convTy`; level.ts `levelEq` on the saturated normal form | conv.rs `conv_ty`, `heads`; equal levels have one id: level.rs `level` |
| <a id="t4-1"></a>T4.1 | theory.md §5 | check.ts `infer`, the arm at Type | check.rs `infer_other`, the arm at a universe |
| <a id="t5-1"></a>T5.1, <a id="t5-2"></a>T5.2, <a id="t5-3"></a>T5.3 | theory.md §5 | level.ts `levelSucc` (refuses a level above `LEVEL_LIMIT` = 2⁵², where sums stop being exact; AnTT's `Level::LIMIT` is 2⁶²), `levelMax`, `levelOf`; scope, normal form and the bound on written levels: walk.ts `walkLevel` | level.rs `level`, `level_succ`, `level_max`; scope and number: load.rs `reference`, `build_under`, `universe`; the bound on what is written: load.rs `level`, check.rs `composite` |
| <a id="t5-4"></a>T5.4 | theory.md §5 | level.ts `levelFitsIn` | level.rs `fits_in` |
| <a id="t5-5"></a>T5.5, <a id="t5-6"></a>T5.6 | theory.md §5 | level.ts `levelInst`; a declaration's own parameters stand for themselves: check.ts `scopeOf` | level.rs `inst_level`, `inst_levels`; eval.rs `lenv_of`; in a declaration its parameters stand for themselves: check.rs `EMPTY` |
| <a id="t6"></a>T6 | theory.md §5 | check.ts `kanOperand`; for an fcoe, `sortOf` | check.rs `kan_type`, `kan_operand` |
| <a id="j0-c1"></a>J0.c1, <a id="j0-c2"></a>J0.c2, <a id="j0-c3"></a>J0.c3, <a id="j0-c4"></a>J0.c4 | theory.md §6 | check.ts `emptyCtx`, `bind`, `define` | check.rs `EMPTY`, `assume`, `define`; conv.rs `bound` |
| <a id="j0-3"></a>J0.3, <a id="j8-c7"></a>J8.c7, <a id="j8-e"></a>J8.e | theory.md §6 | no code: values are compared after they are computed | none: a system has computed, and a universe is one value, before anything is compared |
| <a id="j2-i"></a>J2.i, <a id="j3-i"></a>J3.i, <a id="j4-i"></a>J4.i, <a id="j5-i"></a>J5.i | theory.md §6 | check.ts `checkLam`: Lam (J2.i), ILam (J3.i), CLam (J4.i), LamP (J5.i) | check.rs `check_form`, the two arms at λ, with `binder_for`; `definition` |
| <a id="j2-e"></a>J2.e, <a id="j3-e"></a>J3.e, <a id="j4-e"></a>J4.e, <a id="j5-e"></a>J5.e | theory.md §6 | check.ts `infer`, the arm at App, with `checkArg` (J2.e to J5.e) | check.rs `infer_app`, `argument` |
| <a id="j2-beta"></a>J2.β, <a id="j3-beta"></a>J3.β, <a id="j4-beta"></a>J4.β, <a id="j5-beta"></a>J5.β | theory.md §6 | eval.ts `apply`, `inst` (J2.β to J5.β) | eval.rs `apply_now`, `beta`; in code: code.rs `go` |
| <a id="j2-eta"></a>J2.η, <a id="j3-eta"></a>J3.η, <a id="j4-eta"></a>J4.η, <a id="j5-eta"></a>J5.η | theory.md §6 | conv.ts `convStep`, the arm at Pi (J2.η to J5.η; at a domain [φ], under each clause: `underCof`) | conv.rs `eta`, the arm at Π |
| <a id="j6-i"></a>J6.i | theory.md §6 | check.ts `check`, the arm at InS | check.rs `check_cube`, the arm at `in_s` |
| <a id="j6-e"></a>J6.e | theory.md §6 | check.ts `infer`, the arm at OutS | check.rs `infer_cube`, the arm at `out_s` |
| <a id="j6-beta"></a>J6.β, <a id="j6-1"></a>J6.1 | theory.md §6 | eval.ts `outS` | cube.rs `out_s`, with `type_of` |
| <a id="j6-eta"></a>J6.η | theory.md §6 | conv.ts `convStep`, the arm at SubTy | conv.rs `eta`, the arms at a subtype |
| <a id="j8-d"></a>J8.d | theory.md §6 | conv.ts `convTy`, the arm at SubTy, with `underCof` | conv.rs `heads`, the arm at two subtypes, with `cover` |
| <a id="j8-f"></a>J8.f | theory.md §6 | see X1-face, X1-η, X1-ext | see X1-face, X1-η, X1-ext |
| <a id="j8-1"></a>J8.1 | theory.md §6 | check.ts `check`, its last arm: infer, then conv.ts `convTy` (TypeMismatch) | check.rs `check`, its last line; `carries` |
| <a id="j9-v1"></a>J9.v1 | theory.md §6 | check.ts `infer`, the arm at Var | check.rs `infer`, the arm at a variable, with `type_of_index` |
| <a id="j9-s1"></a>J9.s1 | theory.md §6 | eval.ts `evaluate`, `closure`, `inst` | eval.rs `run`; close.rs `close`, `enter` |
| <a id="j9-s2"></a>J9.s2, <a id="j9-s3"></a>J9.s3 | theory.md §6 | no substitution on terms: a closure is instantiated with a value, eval.ts `inst` | subst.rs `subst`, `rebuild` |
| <a id="h1"></a>H1, <a id="h4-2"></a>H4.2, <a id="h6"></a>H6 | theory.md §7 | check.ts `inferHCom` | check.rs `infer_cube`, the arm at `hcom`, with `tubes` |
| <a id="h2"></a>H2, <a id="h4-1"></a>H4.1, <a id="h5"></a>H5 | theory.md §7 | check.ts `inferCoe` | check.rs `infer_cube`, the arm at `coe` |
| <a id="h3"></a>H3, <a id="h3-1"></a>H3.1 | theory.md §7 | kan.ts `com`: written out as `hcom` of `coe`, in `coeExt`, `hcomRecord`, `hcomPlain`, `elimFormal`, and in data.ts `depRead` | no code: `com` is written out in kan.rs `FillCom`, `CoeExt`, `CoeVAcross`, `CoeComposite`, `ElimFHCom`, and in data.rs `read_anew` |
| <a id="h5-1"></a>H5.1 | theory.md §7 | kan.ts `coeStep`, `fcoeStep`, `tcoeStep`: the first test, with conv.ts `dimEq` | cube.rs `coe`; before the parts are made, `eval_cube` |
| <a id="h5-2"></a>H5.2, <a id="h5-3"></a>H5.3 | theory.md §7 | kan.ts `hcomStep`: its first two tests; a neutral is tried again in each new branch: value.ts `KanMemo` | cube.rs `hcom`, `live`; before the parts are made, `eval_cube` |
| <a id="delta1"></a>Δ1 | theory.md §8 | kernel.ts `addDefinition` | door.rs `define`, `typed`; check.rs `definition` |
| <a id="delta1-1"></a>Δ1.1 | theory.md §8 | check.ts `infer`, the arm at Def | check.rs `constant`; eval.rs `def_type` |
| <a id="delta1-2"></a>Δ1.2 | theory.md §8 | eval.ts `defValue` (a glued value); which side unfolds: conv.ts `unfold`, after an attempt on the two spines of one definition that gives up after 2¹² steps (globals.ts `tick`, error.ts `GiveUp`) and is then no verdict | eval.rs `call_anew`, `unfold`; shape.rs `open_body`; a body that is another reference: eval.rs `see_through`; in code: code.rs `go_def`, run.rs `look`; when: conv.rs `unfold_pair` |
| <a id="delta2-1"></a>Δ2.1, <a id="delta2-5"></a>Δ2.5 | theory.md §8 | check.ts `letType`, and the arms at Let of `check` and `infer` | check.rs `let_bound`, called by `check_form`, `infer_other` and `sort_of_form` |
| <a id="delta2-2"></a>Δ2.2, <a id="delta2-4"></a>Δ2.4, <a id="delta2-6"></a>Δ2.6, <a id="r7"></a>R7 | theory.md §8 | eval.ts `evaluate`, the arms at Let and The | eval.rs `run`, the arms at `let` and `the` |
| <a id="delta2-3"></a>Δ2.3 | theory.md §8 | check.ts `infer`, the arm at The | check.rs `infer_other`, the arm at `the` |
| <a id="delta5"></a>Δ5 | theory.md §8 | kernel.ts `addAxiom` (axioms only: this kernel has no natives and no late bodies) | axioms, trust and late bodies: door.rs `part`, `define`, `admit`; gifts and their circles: reads.rs `may_give`, `give`, `lead_to`; bindings: bind.rs `bind_sort`, `bind_op`; literals: load.rs `literal`, native.rs `peel`, `fold`, `literal`, and against constructors force.rs `as_con`; answers: native.rs `operate`, `answer`, `answer_at_sight`, eval.rs `method_at_sight`; in code: native.rs `short_answer`, `at_literals`, `digits`, run.rs `native`, `compare` |
| <a id="delta6"></a>Δ6, <a id="delta6-2"></a>Δ6.2 | theory.md §8 | kernel.ts `addSealed`, `isSymbolFace` | held.rs `install_seal`, `conjunction`; door.rs `typed`; check.rs `subtype` |
| <a id="delta6-1"></a>Δ6.1 | theory.md §8 | check.ts `infer`, the arm at Def; eval.ts `defValue`, `outS`: a reference to a sealed constant is the projection out of a rigid constant | held.rs `reference_type`; shape.rs `unfolds`, `opens`; shut, it is rigid: eval.rs `call_anew` |
| <a id="delta7"></a>Δ7 | theory.md §8 | kernel.ts `addSymbol`, `isSymbolFace` | held.rs `install_symbol`, `conjunction` |
| <a id="9-1"></a>9.1, <a id="r4"></a>R4, <a id="r5"></a>R5 | theory.md §9 | check.ts `sortOf`, `check`, `infer`; Lam, Rec and Con are never inferred (CannotInfer) | the modes: check.rs `sort_of`, `check`, `infer`, `argument`; what is never inferred: the last arm of `infer_cube` |
| <a id="9-2"></a>9.2 | theory.md §9 | term.ts `Term`; walk.ts `walk`, which refuses a metavariable (MetaInKernel) | term.rs `Node`; load.rs `read`, `build`. No tag stands for a metavariable |
| <a id="9-4"></a>9.4 | theory.md §9 | check.ts `sortOf`; a variable carries its type in value.ts `Head` | check.rs `sort_of`, `type_or_pretype`; the type of a neutral: cube.rs `type_of`; the type of a comparison: conv.rs `How`, `made` |

## Section 8, and sections 14 to 16

| ids | AnTT | TypeScript | Rust (judge-rules.md) |
|---|---|---|---|
| <a id="p1-f"></a>P1.f, <a id="p2"></a>P2 | theory.md §8 | see F3: check.ts `infer`, the arm at Pi | see F3; as a term, check.rs `infer`, the arm at Π |
| <a id="p1-i"></a>P1.i, <a id="p1-e"></a>P1.e, <a id="p1-beta"></a>P1.β, <a id="p1-eta"></a>P1.η | theory.md §8 | see J2.i, J2.e, J2.β, J2.η | see J2.i, J2.e, J2.β, J2.η |
| <a id="p3-f"></a>P3.f | theory.md §8 | check.ts `infer`, the arm at RecTy; declared records: see Δ4a | check.rs `infer_other`, the arm at a record type; declared: see Δ4a |
| <a id="p3-i"></a>P3.i | theory.md §8 | check.ts `checkRecord` | check.rs `check_form`, the arm at a record, with `open_record`, `tuple` |
| <a id="p3-e"></a>P3.e | theory.md §8 | check.ts `infer`, the arm at Proj, with data.ts `recordFields` | check.rs `infer_proj`; cube.rs `field_type` |
| <a id="p3-beta"></a>P3.β | theory.md §8 | eval.ts `proj` | eval.rs `proj`; in code: run.rs `field` |
| <a id="p3-eta"></a>P3.η | theory.md §8 | conv.ts `conv`, the arm at a record type: field by field, so the empty record has one element | conv.rs `eta`, the arm at a record type, with `entries_equal`; `has_one_element` |
| <a id="p4-f"></a>P4.f | theory.md §8 | check.ts `inferExt` | check.rs `infer_cube`, the arm at an extension type |
| <a id="p4-i"></a>P4.i | theory.md §8 | check.ts `checkExtLam` | check.rs `check_cube`, the arm at ⟨ī⟩ |
| <a id="p4-e"></a>P4.e | theory.md §8 | check.ts `infer`, the arm at ExtApp | check.rs `infer_cube`, the arm at `@`, with `open_ext` |
| <a id="p4-beta"></a>P4.β | theory.md §8 | eval.ts `extApp`; on a face of its type: `extBoundary` | cube.rs `ext_app`; on a face of its type: `on_a_face`, with `type_of` |
| <a id="p4-eta"></a>P4.η | theory.md §8 | conv.ts `convStep`, the arm at ExtTy | conv.rs `eta`, the arm at an extension type |
| <a id="p4-q"></a>P4.q | theory.md §8 | conv.ts `convTy`, the arm at ExtTy, with `extCover` | conv.rs `heads`, the arm at two extension types, with `cover` |
| <a id="p5"></a>P5 | theory.md §8 | see T4.1, T4.2 | see T4.1, T4.2 |
| <a id="p6-f"></a>P6.f | theory.md §8 | check.ts `vFormation`, used by the arm at V of `infer`; two V types: conv.ts `convTy`, the arm at VTy | check.rs `v_formation`; two V types: conv.rs `v_types` |
| <a id="p6-1"></a>P6.1, <a id="p6-2"></a>P6.2 | theory.md §8 | eval.ts `vType`; where r becomes an end later: `refire` | cube.rs `v_type`; before the parts are made, `eval_cube` |
| <a id="p6-i"></a>P6.i | theory.md §8 | check.ts `checkVIn`, with `carries` | check.rs `check_cube`, the arm at `vin` |
| <a id="p6-3"></a>P6.3, <a id="p6-4"></a>P6.4 | theory.md §8 | eval.ts `vin`; where r becomes an end later: `refire`, which every eliminator tries on a vin made in another branch (`madeElsewhere` in `apply`, `proj`, `extApp`, `outS`, `vproj`, `capOf`) | cube.rs `vin`; before the parts are made, `eval_cube` |
| <a id="p6-e"></a>P6.e | theory.md §8 | check.ts `infer`, the arm at VProj, with `vFormation` | check.rs `infer_cube`, the arm at `vproj` |
| <a id="p6-5"></a>P6.5, <a id="p6-6"></a>P6.6, <a id="p6-beta"></a>P6.β | theory.md §8 | eval.ts `vproj`, `equivApp`; on a stuck value, later: `frameFires` | cube.rs `vproj`, `equiv_app`; before the parts are made, `eval_cube` |
| <a id="p6-eta"></a>P6.η | theory.md §8 | conv.ts `convStep`, the arm at VTy | conv.rs `eta`, the arm at a V type |
| <a id="p7-f"></a>P7.f | theory.md §8 | written: see H1; carried: check.ts `composite`; two composites: conv.ts `sameHead`, the arm at HCom | written: see H1; carried: check.rs `composite`; two composites: conv.rs `composites` |
| <a id="p7-1"></a>P7.1, <a id="p7-2"></a>P7.2 | theory.md §8 | see H5.2, H5.3 | see H5.2, H5.3 |
| <a id="p7-i"></a>P7.i | theory.md §8 | check.ts `checkBox`, with `carries` | check.rs `check_cube`, the arm at `box` |
| <a id="p7-3"></a>P7.3, <a id="p7-4"></a>P7.4 | theory.md §8 | eval.ts `box`; where it computes later: `refire`, which every eliminator tries on a box made in another branch (`madeElsewhere`), and which computes it also when its side is itself a box (at a composite whose tube is a composite) | cube.rs `mk_box`; before the parts are made, `eval_cube` |
| <a id="p7-e"></a>P7.e | theory.md §8 | check.ts `infer`, the arm at Cap, with `composite` | check.rs `infer_cube`, the arm at `cap` |
| <a id="p7-5"></a>P7.5, <a id="p7-6"></a>P7.6, <a id="p7-beta"></a>P7.β | theory.md §8 | eval.ts `capOf`; on a stuck value, later: `frameFires` | cube.rs `cap`; before the parts are made, `eval_cube` |
| <a id="p7-eta"></a>P7.η | theory.md §8 | conv.ts `convStep`, the arm at Neu, with universe.ts `compositeHead` | conv.rs `eta`, the arm at a composite type |
| <a id="hpi-1"></a>HΠ.1 | theory.md §8 (the Kan equations) | kan.ts `coePi` | kan.rs `CoePi`, `CoeArrow`, chosen by `compute_coe` |
| <a id="hpi-2"></a>HΠ.2 | theory.md §8 (the Kan equations) | kan.ts `hcomStep`, the arm at a Π | kan.rs `HComPi`, chosen by `compute_hcom` |
| <a id="hr-1"></a>HR.1, <a id="m4"></a>M4 | theory.md §8 (the Kan equations) | kan.ts `coeRecord`, with `mcoe` | kan.rs `compute_coe`, the arm at a record type, with `moved_entry`, `push_moved` |
| <a id="hr-2"></a>HR.2, <a id="m5"></a>M5, <a id="m6"></a>M6 | theory.md §8 (the Kan equations) | kan.ts `hcomRecord`; the marks: `fieldByCom`, used by `hcomPlain` | kan.rs `compute_hcom`, its last arm, with `filler`, `FillHCom`, `FillCom` |
| <a id="he-1a"></a>HE.1a, <a id="he-1b"></a>HE.1b | theory.md §8 (the Kan equations) | kan.ts `coeExt`, with `cube`; a tube takes its face from the type at r and reads the boundary of the type at y by the face that holds (eval.ts `system`), not by its place, since the type at y may spell its faces otherwise | kan.rs `CoeExt`, `CoeExtFree`; `bdry`: `on_a_face` |
| <a id="he-2"></a>HE.2 | theory.md §8 (the Kan equations) | kan.ts `hcomStep`, the arm at an extension type | kan.rs `HComExt` |
| <a id="ht-1"></a>HT.1 | theory.md §8 (the Kan equations) | kan.ts `coeStep`, the arm at a universe | kan.rs `compute_coe`, its first arm; cube.rs `coe` |
| <a id="ht-2"></a>HT.2 | theory.md §8 (the Kan equations) | kan.ts `hcomStep`: no arm computes at a universe, so the composite stays neutral; universe.ts `compositeHead` | kan.rs `compute_hcom`, at its head |
| <a id="m1"></a>M1 | theory-data.md §14 | check.ts `checkTele`, and the arm at RecTy of `infer` | check.rs `telescope`, and the loop at a record type in `infer_other` |
| <a id="m2"></a>M2 | theory-data.md §14 | check.ts `checkAgainstTele`, `checkRecord` | check.rs `tuple`; conv.rs `conv_tele`, `entries_equal` |
| <a id="m3"></a>M3 | theory-data.md §14 | no code: notation | none: notation |
| <a id="eq1"></a>EQ1, <a id="eq2"></a>EQ2, <a id="eq3"></a>EQ3 | theory-universe.md §15 | prelude.ts `PRELUDE`, `installPrelude`; the fiber again in universe.ts `coeV` | text.rs `BUILT_IN`; kan.rs `equiv_type`; the fiber again in `CoeVAlong` |
| <a id="hv1"></a>HV1 | theory-universe.md §15 | universe.ts `hcomV`, chosen by kan.ts `hcomStep`, the arm at VTy | kan.rs `HComV` |
| <a id="hv2"></a>HV2, <a id="hv3"></a>HV3, <a id="15-4"></a>15.4 | theory-universe.md §15 | universe.ts `coeV`, with `vAt`: A, B and e read at the line's fresh dimension and substituted (subst.ts `dimSubst`); chosen by kan.ts `coeStep`, the arm at VTy | kan.rs `CoeVAcross`; `CoeVAlong`, `CoeVToOne`; chosen by `compute_coe`, the arm at a V type |
| <a id="hu1"></a>HU1 | theory-universe.md §16 | universe.ts `hcomComposite`, chosen by kan.ts `hcomStep`, the arm at Neu | kan.rs `HComComposite` |
| <a id="hu2"></a>HU2, <a id="16-2"></a>16.2, <a id="16-3"></a>16.3 | theory-universe.md §16 | universe.ts `coeComposite`, `forAll`, `compositeAt`: the parts read at the line's fresh dimension and substituted (subst.ts `dimSubst`); chosen by kan.ts `coeStep`, the arm at Neu | kan.rs `CoeComposite`, with its arguments from `compute_coe`, the arm at a composite type; cof.rs `for_all` |

## Sections 17 to 21, and Δ3, Δ4

| ids | AnTT | TypeScript | Rust (judge-rules.md) |
|---|---|---|---|
| <a id="s1"></a>S1, <a id="s2"></a>S2 | theory-data.md §17 | kernel.ts `addData`: the parameters and each sort's indices, by check.ts `checkTele` | check.rs `data`, `telescope`; over the table before it: load.rs `data`, `root` |
| <a id="s3"></a>S3, <a id="s4"></a>S4, <a id="s5"></a>S5 | theory-data.md §17 | kernel.ts `addData`, the loop over the fields and the target; scope: kernel.ts `walkData` | scope, and no constant of the declaration: load.rs `data`, `root`; counts: data.rs `derive`; types: check.rs `data` |
| <a id="s6"></a>S6 | theory-data.md §17 | boundary.ts `checkBoundary`, with `faceKey` (one key per face in either orientation; an end face `d<k>=ε` and a diagonal `d<j>=d<k>` never share one) | data.rs `face_equations`, `boundary_shape_ok` |
| <a id="s7"></a>S7, <a id="b1"></a>B1, <a id="b2"></a>B2, <a id="b3"></a>B3, <a id="b4"></a>B4, <a id="b5"></a>B5, <a id="b6"></a>B6 | theory-data.md §17 | boundary.ts `Grammar`: `term` for B1 to B6 (a recursive field, a point constructor, a path constructor, a λ, a composition, a formal coercion), with `external`, `mentions`, `isDim`, `earlier`, `dims`, `sortAt`, `tubeCof` | data.rs `read_anew`, arm by arm, with `external`, `dim`, `keeps_off`, `earlier`, `motive_at`, `method_at` |
| <a id="b1d"></a>B1ᴰ, <a id="b2d"></a>B2ᴰ, <a id="b3d"></a>B3ᴰ, <a id="b4d"></a>B4ᴰ, <a id="b5d"></a>B5ᴰ, <a id="b6d"></a>B6ᴰ | theory-data.md §17 | data.ts `depRead`, arm by arm; B5ᴰ and B6ᴰ with `motiveAt` | what the same arms give |
| <a id="s8"></a>S8, <a id="s9"></a>S9, <a id="bt1"></a>BT1, <a id="bt2"></a>BT2, <a id="bt3"></a>BT3, <a id="bt4"></a>BT4, <a id="bt5"></a>BT5, <a id="bt6"></a>BT6 | theory-data.md §17 | kernel.ts `checkFaces`: each face walked, then checked at the target under its equation by check.ts `check`, by the ordinary rules; S9 by check.ts `agreement` | check.rs `data`, its last loop: `partial_element` at the target, by the ordinary rules |
| <a id="s10"></a>S10 | theory-data.md §17 | kan.ts `fieldByCom`: the marks are read only by G1 | data.rs `con`, the field `dependent` |
| <a id="s11"></a>S11, <a id="k7"></a>K7, <a id="k8"></a>K8 | theory-data.md §17 | no code: like a build of the reference without debug assertions, this kernel does no self-check, and admits on S1 to S10 | door.rs `admit`, check.rs `derived`, data.rs `rules_of` |
| <a id="17-2"></a>17.2 | theory-data.md §17 | kernel.ts `addData`, in the order of its checks; which declarations are plain or closed: kan.ts `isPlain`, `isClosed` | data.rs `derive`, the fields `plain` and `closed` |
| <a id="18-1"></a>18.1 | theory-data.md §18 | none: kernel.ts `addData` installs the whole declaration to type the faces, and globals.ts `remove` takes it out again if they fail | none: the faces are typed with the whole declaration in the table |
| <a id="n1"></a>N1, <a id="r8"></a>R8 | theory-data.md §18 | data.ts `dataFormerType`; eval.ts `saturate`, `formerArity`; two data types: conv.ts `convTy` | data.rs `derive`; check.rs `constant`; eval.rs `declared`, `saturate`; two data types: conv.rs `constants` |
| <a id="n2"></a>N2, <a id="r9"></a>R9, <a id="k9"></a>K9 | theory-data.md §18 | check.ts `checkCon`; two constructors: conv.ts `convHead` | check.rs `check_form`, the arm at a constructor; two constructors: conv.rs `fields` |
| <a id="n3"></a>N3 | theory-data.md §18 | data.ts `pathConType`; check.ts `infer`, the arm at a path constructor; eval.ts `pathConstant`; levels and arity: walk.ts `walkAt` | data.rs `con`, the field `path` |
| <a id="n4"></a>N4 | theory-data.md §18 | eval.ts `pathCon`; a face that comes to hold in a later branch: eval.ts `refire`; two path constructors: conv.ts `convHead` | cube.rs `path_con` |
| <a id="n5"></a>N5, <a id="r11"></a>R11 | theory-data.md §18 | check.ts `inferCoe`; kan.ts `fcoe`, `fcoeStep` | check.rs `infer_cube`, the arm at `coe` and `fcoe`; cube.rs `fcoe` |
| <a id="n6"></a>N6, <a id="r12"></a>R12 | theory-data.md §18 | check.ts `inferTCoe`; kan.ts `tcoe`, `landType`; the class of the line: walk.ts `walkAt` | check.rs `infer_cube`, the arm at `tcoe`; kan.rs `tcoe`, `tcoe_type`; the class of the line: load.rs `read`, `walk` |
| <a id="n7"></a>N7, <a id="19-1"></a>19.1 | theory-data.md §18 | data.ts `elimType`, `methodType` | data.rs `elim_type`, `shared`, `family`, `method`, `over` |
| <a id="19-3"></a>19.3 | theory-data.md §19 | eval.ts `hypothesis`: an induction hypothesis is computed only when it is used | data.rs `con`, the field `hypothesis`; force.rs `hypothesis`, close.rs `fetch`; in code: code.rs `chosen`, run.rs `hyp` |
| <a id="e1"></a>E1 | theory-data.md §19 | eval.ts `eliminate` | force.rs `elim_on`, `elim_text`, `iota`, `unroll`; in code: code.rs `case`, run.rs `select`, `chosen`, `recur` |
| <a id="e2"></a>E2 | theory-data.md §19 | eval.ts `eliminate`, its last line, with `extApp`; the method's type: data.ts `methodType` | cube.rs `elim_cube`, its last arm |
| <a id="e3"></a>E3 | theory-data.md §19 | kan.ts `elimFormal`, the arm at a formal `hcom`; chosen by eval.ts `eliminate` | kan.rs `ElimFHCom`, `RecFHCom`, chosen by cube.rs `elim_cube` |
| <a id="e4"></a>E4 | theory-data.md §19 | kan.ts `elimFormal`, the arm at an `fcoe` | kan.rs `ElimFCoe` |
| <a id="e5"></a>E5 | theory-data.md §19 | conv.ts `conv`, the arm at a data type, with data.ts `isEmptyDecl` | conv.rs `eta`, the arm at a data type; `has_one_element`; under an eliminator: `take_nothing` |
| <a id="19-4"></a>19.4, <a id="20-1"></a>20.1 | theory-data.md §19 | no code: notation | none: notation |
| <a id="g1"></a>G1 | theory-data.md §20 | kan.ts `hcomPlain`, with `fieldByCom` | kan.rs `hcom_plain`, with `filler`; applied to the end: `ground`, `computed_tree` |
| <a id="g2"></a>G2 | theory-data.md §20 | kan.ts `hcomStep`, the arm at a data type; `formal` | kan.rs `compute_hcom`, the arm at a data type |
| <a id="g3"></a>G3 | theory-data.md §20 | kan.ts `coeData`, with `isClosed` | kan.rs `compute_coe`; cube.rs `coe` |
| <a id="g4"></a>G4 | theory-data.md §20 | kan.ts `coeData` | kan.rs `CoeData` |
| <a id="g5"></a>G5 | theory-data.md §20 | kan.ts `tcoe`, `coeData` | kan.rs `tcoe`, `compute_coe`, `compute_tcoe` |
| <a id="g6"></a>G6 | theory-data.md §20 | kan.ts `tcoeStep`, through a formal `hcom` | kan.rs `TCoeFHCom` |
| <a id="g7"></a>G7 | theory-data.md §20 | kan.ts `tcoeStep`, through an `fcoe` | kan.rs `TCoeFCoe` |
| <a id="g8"></a>G8 | theory-data.md §20 | kan.ts `tcoeCon` | kan.rs `TCoePoint`, `TCoePath`, `TCoePathFree`, with `stage`, chosen by `compute_tcoe` |
| <a id="r10"></a>R10 | theory-data.md §21 | see H1, H2 | see H1, H2 |
| <a id="r13"></a>R13, <a id="delta3"></a>Δ3, <a id="delta3a"></a>Δ3a, <a id="p8"></a>P8 | theory-data.md §21 | kernel.ts `addData` | door.rs `admit`: load.rs `data`, data.rs `install`, check.rs `item` |
| <a id="k10"></a>K10 | theory-data.md §21 | conv.ts `convSpine` | conv.rs `spines`, `heads`: what they read of two frames, and of two path constructors |
| <a id="delta4"></a>Δ4, <a id="delta4a"></a>Δ4a | theory-data.md §21 | kernel.ts `addRecord` | door.rs `admit`: load.rs `record`, data.rs `install`, check.rs `item` |

## Section 12, the departures from the thesis

| ids | AnTT | TypeScript | Rust (judge-rules.md) |
|---|---|---|---|
| <a id="d1"></a>D1, <a id="d2"></a>D2, <a id="d3"></a>D3, <a id="d4"></a>D4, <a id="d5"></a>D5, <a id="d6"></a>D6, <a id="d7"></a>D7, <a id="d8"></a>D8, <a id="d9"></a>D9, <a id="d10"></a>D10, <a id="d11"></a>D11, <a id="d12"></a>D12, <a id="d13"></a>D13, <a id="d14"></a>D14, <a id="d15"></a>D15, <a id="d16"></a>D16, <a id="d17"></a>D17, <a id="d18"></a>D18, <a id="d19"></a>D19, <a id="d20"></a>D20, <a id="d21"></a>D21, <a id="d22"></a>D22, <a id="d23"></a>D23, <a id="d25"></a>D25, <a id="d26"></a>D26 | theory.md §12 | at the rows that each names | at the rows that each names |
| <a id="d24"></a>D24 | theory.md §12 | kernel.ts `Kernel` (the option `stepLimit`); globals.ts `tick`, which also counts the work on the clauses of a hypothesis, at most 2²⁰ of them (cof.ts `clauses`) | limit.rs `Meter`, `limit`; door.rs `task` |

A known limit. This kernel has none of AnTT's memo tables, so it computes again what AnTT computes once. Where a term costs 2ⁿ without sharing, a text that AnTT admits at once can meet the step limit here (ResourceLimit, which is no verdict). An example: AnTT's fixture `accept/evaluation/PremisesReadOnAFaceAreMadeThere` with a face `i = 0` written `0 = 0`, so that `lem big @ i` is read at a generic `i`.

## Terms: the kernel's terms are AnTT's

Three checks compare the kernel's terms with AnTT's, judged by AnTT's own digests (`docs/export-format.md` §3 in the AnTT repository) and its own sources. They are in `test/terms.ts` and `test/grammar.ts`, and `test/terms.test.ts` runs each one where its input is found.

| check | what it compares | result |
|---|---|---|
| the standard library | every message of an export of it: its roots read into the kernel's terms (export/convert.ts `ToTerm`), written back (`termToRaw`, export/file.ts `writeMessage`) and hashed (`messageDigest`), against the digest in the file | 6,455 items, 12,850 of 12,850 messages equal, data declarations with their eliminators included |
| AnTT's fixtures | the terms that this repository's reader (`src/text`) makes of each fixture, encoded as AnTT's messages (export/encode.ts), against AnTT's export of the same text by `antt-export`. A reject fixture is cut before the declaration that the reader refuses | 1,116 accept texts and 621 reject prefixes; 8,562 items, 15,190 of 15,190 messages equal |
| the grammar | the variants of `Node` in `kernels/judge/src/term.rs` against the tags of term.ts: each child, and how many variables AnTT's `binds()` binds over it, against `subterms`; the wire tags and ↑ marks of `export-format.md` §2 against stream.ts `TAG` and `bound`; the class of each place in `docs/kernel/raw-terms.md` §3 against what `walk` accepts there | 52 nodes, 48 tags, 101 children, 53 wire tags, 87 places: no difference |

The differences in the grammar, each with its reason in `test/grammar.ts`: AnTT's native literals (`Nat`, `Big`, `Char`, `Str`) have no term here, and the export reader refuses them; `Moved`, `Delay`, `Later` and `Prim` are the judge's store's own and are never read from a frame; our `Meta` is refused by `walk` (`MetaInKernel`). AnTT's store keeps `App` as a spine of arguments, and ours takes one argument; on the wire both write one argument for each `App`.

    ANTT_STD_EXPORT=/tmp/antt-std.export bun test test/terms.test.ts
    bun run test/terms.ts --std=/tmp/antt-std.export --fixtures --grammar
