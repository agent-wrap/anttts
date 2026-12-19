# Soundness tests (tester B)

These tests look for a wrong yes in the kernel in `src/kernel/`: a text that it accepts and that it must refuse. They do not prove soundness. They only make some kinds of fault less likely.

## Differential fuzzing (`fuzz/`)

`fuzz/mutate.ts` makes small, seeded changes to AnTT's fixtures. It edits tokens only: a name becomes another name in view (another variable, so another de Bruijn index), a mark `x@1`, a level or an endpoint, a face's connective, `⊤`/`⊥`, a dimension in a face, an argument is dropped, swapped or written twice, a face of a system or a field of a record is dropped or moved, or a term is replaced by another term of the same text.

`fuzz/run.ts` sends each mutant to this repository's kernel (in process) and to AnTT's `antt check` (a child process), and sorts the answers:

| class | meaning |
|---|---|
| `ts-yes-antt-no` | this kernel accepts, AnTT refuses: a possible wrong yes here (highest priority) |
| `antt-yes-ts-no` | AnTT accepts, this kernel refuses: a fault in one of them, or another reading of the rules |
| `both-accept`, `both-reject`, `both-reject-other-kind` | the two agree on the verdict |
| `limit` | a side met a limit (steps, time, stack) and the other did not refuse |
| `crash` | a side crashed |

Each fixture's mutants come from the run's seed and the fixture's path, so a run repeats.

The tests expect AnTT's checkout at `../rattle/antt` beside this repository (or set `ANTT_REPO` to another checkout): the fixtures in its `fixtures/` (or set `ANTT_FIXTURES`) and its binary in `target/release/antt` (or pass `--antt=<file>`).

```sh
# once, from this repository's folder: AnTT's binary (the crate `antt`; `antt-cli` is a library)
(cd ../rattle/antt && cargo build --release -p antt --bin antt)

bun run soundness:fuzz -- --seed=1 --accept=100 --reject=20     # about 14 minutes, 4 workers
bun run soundness:fuzz -- --seed=2 --area=hits --accept=300     # one area
```

Options: `--seed`, `--accept` and `--reject` (mutants per fixture), `--workers` (at most 4), `--area`, `--only`, `--max-files`, `--out` (default `/tmp/anttts-fuzz`), `--ts-steps` (default 20,000,000 per item), `--antt-steps`, `--antt-timeout` (ms), `--hang` (s), `--antt` (the binary). The run writes `results.jsonl`, `summary.txt` and `finds/<class>/NNNN.core.antt` (each with the mutant, what changed, and both answers) in the output folder.

A core file with axioms is "refused" by `antt check` unless each axiom is named in `--allow-axioms`. The fuzzer counts a run whose only errors are `AxiomNotAccepted` as a yes, because the kernel admitted every item.

### Kan operations on lines of composites (`fuzz/kan.ts`)

`kan.ts` does not start from the fixtures. It writes closed texts that coerce along a line `z. C j z` of composite types or V types, whose faces mention `z` and a free `j`, and whose tube bodies are `Bool`, `V y Bool Bool notEquiv`, a nested composite, a split over the tube's own face, or a type bound once by `let` and read by several tubes. Each text asks one conversion question about two coercions; this kernel and `antt check` answer it, and each disagreement goes to `finds/`. The prelude `fuzz/kan-prelude.core.antt` proves that `not` is an equivalence.

```sh
bun run soundness:kan -- --n=20000 --seed=11 --out=/tmp/anttts-kanfuzz   # about 8 minutes, one process
```

## Laws (`laws/`)

`laws/laws.ts` checks laws on well-typed terms: every definition of a corpus, and terms made from them by their types (an application to an argument of the domain type or to an endpoint, `@` at endpoints, `out_s`, a projection). The laws are listed at the top of the file: subject reduction, conversion is reflexive, symmetric and transitive, read-back is stable, substitution keeps types, faces agree with typing, and checks of a path or a system hold exactly when the two ends convert. The substitution and the α-equality are written in the harness, not taken from the kernel.

`soundness:laws-std` reads AnTT's export of its library `std` (`--std=<file>`, or `ANTT_STD_EXPORT`, default `/tmp/antt-std.export`). To make it from the repository's folder, with AnTT's checkout at `../rattle/antt` (as in the main README, section "4. A whole library"):

```sh
cd ../rattle/antt && cargo build --release -p antt-export && target/release/antt-export -o /tmp/antt-std.export lib/src
```

A definition at level parameters also takes part at level 0 (each parameter set to 0), so that the closed types of the corpus can be its arguments. An instance that reaches the step budget (`--budget`, default 2,000,000 per instance) is undecided, not a pass.

`laws/oracle.ts` uses AnTT as an oracle for this kernel's conversion. For each pair `a, b : T` that the path law compares, it writes the fixture's text with one more definition, `soundnessLawCheck : Path T a b = ⟨_⟩ a`, and runs `antt check` on it. AnTT must accept exactly when this kernel's `conv` said yes. A pair at level parameters has no closed text and is skipped. The class `print-ambiguous` counts texts where the printer wrote a constructor name that two sorts share (both kernels refuse those alike).

```sh
bun run soundness:laws -- --seed=1                      # every accepted fixture, about 80 s
bun run soundness:laws-std -- --seed=1 --std-seeds=2000 # AnTT's std export at /tmp/antt-std.export (see above), about 140 s
bun run soundness:oracle -- --per-file=200              # every accepted fixture, about 2 minutes, 4 antt processes
bun test test/soundness/repro.test.ts test/soundness/fuzz test/soundness/laws   # the unit tests and a sample of the laws
```

## Reproducers

`repro/` holds the minimal texts of the faults that these tests found, one file each, with what both kernels say. `repro.test.ts` holds each one to its expected verdict (skipped while the fault is open):

| fault | file | status |
|---|---|---|
| F1: a diagonal face and an end face had one key | `DiagonalFaceKeyedAsAnEndpoint` | fixed in 42c3e64 |
| F2: two different Church numerals take more than 200,000,000 steps to tell apart (AnTT: 40 ms) | `ChurchThousandAgainstTenThousand` | fixed in e905fa8 (speed; the kernel never accepted it) |
| F3: η at a V type or a composite met a vin or a box made at the generic dimension | `VinComparedUnderItsFace*`, `BoxComparedUnderItsTubeApplied` | fixed in 515a672 |
| F5: coe at an extension type took tube k's body from face k of another spelling of the type (a WRONG YES) | `ACoercionAlongAReorderedExtensionLine` (refuse), `…Twin`, `ACoercionAlongASplitExtensionLine` (accept); a closed proof of Empty: `TrueIsFalseByAReorderedExtensionLine` (refuse), `…Twin` (accept) | open |
