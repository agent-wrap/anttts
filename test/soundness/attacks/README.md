# Attacks and mutation testing of the kernel

These tests look for a wrong yes in the kernel in `src/kernel/`: a text that the kernel accepts but must refuse. They do not prove soundness. They make some kinds of fault less likely, and they guard the faults that were found.

## Text attacks (`text/`)

Each attack is a core text, `X.core.antt`. Line 1 says what the kernel must do:

```
-- expect: reject [Kind] <definition>
-- expect: accept
```

A refusal passes only STRICTLY: the error kind and the definition must both agree. Thus an attack that fails for another reason (for example a parse error) does not pass. Each attack has an honest twin, `XTwin.core.antt` (or the file named by a `-- twin:` line), which the kernel must admit. A twin shows that the attack is refused for the reason it names, and not because the text is broken. A `-- skip: <reason>` line skips a file; use it only for an open kernel fault, and name the fault.

The folders group the attacks by area: `universe`, `signatures`, `recursion`, `hits`, `faces`, `sealed`, `empty`, `univalence`, `kan`, `rows`, `conv`, `frames`, `composites`. Each file says in its comment what it attacks.

```sh
bun run test/soundness/attacks/run.ts                   # all attacks and twins
bun run test/soundness/attacks/run.ts --show            # also each attack's refusal
bun run test/soundness/attacks/run.ts --only=Hurkens    # one attack and its twin
```

## Door tests (`doors.test.ts`)

These tests build raw terms and declarations that no reader writes, and give them to the kernel's doors (`addDefinition`, `addData`, …) directly. They cover levels, strict positivity with no reader, recursion through a name, variables and terms at the wrong place, seals, data declarations and boundary terms. Each refusal names its error kind. Tests named `A<n>` guard a fault that was found and fixed.

```sh
bun test test/soundness/attacks/doors.test.ts
bun run soundness:attacks          # the text attacks, then the door tests
```

## Faults found

| Fault | What | Status |
|---|---|---|
| A1 | `walkLevel` accepted negative and fractional levels. At −2^60 a successor rounds back to itself, so `Type ℓ : Type ℓ`, and Hurkens' paradox gave a closed proof of ⊥. | Fixed in `eb34382`; guarded by the `A1` door tests |

## Mutation testing (`../mutation/mutate.ts`)

The driver changes one refusal site of `src/kernel/` at a time, in a separate worktree, and runs the gate, the text attacks and the door tests against each change. A mutant is caught when one of them fails or hangs.

- `fail`: a refusal `fail(…)`, `illSorted(…)`, `bad(…)` or `this.bad(…)` becomes `(0 && …)`, so it never happens.
- `true`: `return false` becomes `return true` in `conv.ts`, `cof.ts`, `check.ts` and `boundary.ts`, so a judgment says yes.
- `want`: `want(c, …)` becomes `want(true || (c), …)`.
- `custom`: hand-written changes to code with no refusal site, such as the controlled-δ attempt that gives up, the tubes of coe at a line of extension types, and a box made in another branch (the list `CUSTOM` in the driver).

```sh
git worktree add --detach /tmp/anttts-mut HEAD          # the driver refuses to change this tree
bun run test/soundness/mutation/mutate.ts --tree=/tmp/anttts-mut --list
bun run test/soundness/mutation/mutate.ts --tree=/tmp/anttts-mut --out=/tmp/mut.jsonl     # about 15 minutes
bun run test/soundness/mutation/mutate.ts --tree=/tmp/anttts-mut --only=<id>,<id>
```

The gate in the worktree must find AnTT's fixtures. If neither `ANTT_FIXTURES` nor `ANTT_REPO` is set, the driver sets `ANTT_REPO` to `../rattle/antt` beside this repository; set one of them to use another checkout. Copy uncommitted tests into the worktree before a run (`rsync -a test/soundness/attacks/ /tmp/anttts-mut/test/soundness/attacks/`). Each line of the output file is one mutant: which nets caught it, how many texts meant to be refused were admitted (`wrongYes`), and the names of the attacks and door tests that failed. Mutant ids are `<file>:<line>:<kind>:<n>`, with the line numbers of the worktree's source, so they move when the kernel changes.

A mutant that survives is either a gap in the tests or equivalent: the same input is refused elsewhere with the same kind, or the site cannot be reached. Many checks happen twice (in `walk.ts` and again in `check.ts`, or in `boundary.ts` and again in `walk.ts`); a single mutant cannot show that each of the two checks works alone.
