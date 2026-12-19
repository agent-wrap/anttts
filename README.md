# anttts

A proof checker for AnTT, written in TypeScript, and an interactive
eighteen-chapter book about building one.

AnTT is the proof assistant behind Rattle: Rattle's contracts and
proofs are written in it. AnTT's kernel is the part that has to be
right. Everything else may be wrong, because everything else has to
hand its result to the kernel before anything is believed.

This kernel aims at the de Bruijn criterion: the part you have to
trust should be small enough for one person to read in full. Here it
is <!-- count: kernel -->4,585<!-- /count --> lines of code in <!-- count: kernel-files -->17<!-- /count --> files, with no dependencies and no I/O.

---

## The book

The book is in [book/](book/README.md). Start at
[book/ch01.md](book/ch01.md). Once the repository is public and GitHub
Pages is on, the same book will be at
[agent-wrap.github.io/anttts](https://agent-wrap.github.io/anttts/).
To turn Pages on, a person with admin rights sets **Settings → Pages →
Source** to **GitHub Actions** once. After that, the `pages` workflow
builds and deploys the book on every push to `main`.

It is for a software engineer who knows TypeScript and has never
opened a proof assistant. Chapters 1 to 10 build a small kernel for
ordinary type theory, ending with a verified program. Chapters 11 to
13 add the interval, paths, `coe` and `hcom`. Chapters 14 and 15 run
univalence and higher inductive types on the kernel in `src/`.
Chapter 16 breaks a kernel on purpose, chapter 17 maps what AnTT adds,
and chapter 18 runs AnTT's own test files through two checkers.

On the site every code block is live: an editor, a Run button, and the
files it imports as tabs, all in the browser. All of the book's code is
in `book/tryit/`. `scripts/book-sync.ts` writes each chapter's code
blocks and outputs from those files, and `scripts/book-gates.ts` fails
CI when a chapter differs from them, when an exercise's solution does
not solve it, or when a chapter uses a term before the chapter that
defines it. [scripts/BOOK.md](scripts/BOOK.md) says how the book is put
together.

[docs/RULES.md](docs/RULES.md) is the rules appendix: every rule of
AnTT's kernel, with the TypeScript function that states it here and
the place in AnTT's Rust code that states it there.
[docs/rules.pdf](docs/rules.pdf) writes the same rules as inference
rules, one box for each rule id, and lists in its Appendix A where
this kernel differs from AnTT's theory.

---

## The trusted boundary

Only `src/kernel/` decides whether a proof is accepted. The two readers
turn text or files into terms. They are not trusted for the verdict,
but they decide *which* statement is checked, so a reader fault can
make the kernel check the wrong thing.

| part | what you trust it for | lines of code |
|---|---|---|
| `src/kernel/`, the kernel | the verdict | <!-- count: kernel -->4,585<!-- /count -->, in <!-- count: kernel-files -->17<!-- /count --> files |
| `src/text/`, the text reader | which statement is checked | <!-- count: text -->2,989<!-- /count --> |
| `src/export/`, the export reader | which items are checked | <!-- count: export -->1,804<!-- /count --> |
| AnTT's main kernel | the verdict | 17,238, and 8,233 that hand it the terms |
| AnTT's proved kernel | "no ⊥" | 16,574, with a theorem in Lean |

Lines are counted without comments or blank lines. AnTT's
numbers are its own count of 2026-12-16, as in
[chapter 18](book/ch18.md). `bun run trusted-lines` counts this
repository and also checks the borders: `src/kernel/` imports only its
own files, the readers import only their own files and the kernel, and
none of them uses Node or Bun, except `src/export/host.ts`, which reads
files.

The kernel is small because it leaves things out: no native values, no
cache, one device only (conversion first asks whether two values are
one value), no threads. It is slower for that.

---

## Run it yourself

Five steps, each larger than the last. Every command below was run
before this file was committed, and the output shown is the output it
printed. You need [Bun](https://bun.sh) (1.3 was used).

### 1. Thirty seconds

Open the book and press Run on any code block. Or, in a clone, run the
seven real AnTT fixtures that chapter 18 carries:

```text
$ bun install
$ bun book/tryit/ch18-1.ts
-- expect: reject [TypeMismatch] SET
{"accept":false,"kind":"TypeMismatch","name":"SET"}
✓ accept/core/TypeInTypeTwin.core.antt
✓ reject/core/TypeInType.core.antt
✓ reject/core/Russell.core.antt
✓ accept/cubical/KanIdentities.core.antt
✓ reject/hits/ConstantFace.core.antt
✓ reject/universe/VinImage.core.antt
✓ accept/universe/UaNot.core.antt
7/7 give the verdict that line 1 expects
```

To read the book as a site on your machine, build and serve it. This
needs `mdbook` and `mdbook-katex` on your PATH; without them,
`scripts/site.sh` takes them from nixpkgs, so it needs Nix. Without
`PORT`, the port is 3007.

```text
$ cd scripts
$ bun install
$ PORT=3017 bun run serve
...
 INFO Serving on: http://localhost:3017
```

### 2. The repository

```text
$ bun install
$ bun run check        # tsc, strict
$ bun test
...
 0 fail
$ bun run trusted-lines
```

`trusted-lines` prints each file and a total for each part. The sizes
in this file and in chapter 18 are written from its output at the last
commit (`scripts/counts.ts`), and the book's CI fails when one of them
is stale.

Some tests skip. Two load AnTT's standard library; step 5 shows how to
turn them on. Three reproduce a fault that is still open. Tests that
read AnTT's fixtures find them in the rattle checkout beside this
repository; `ANTT_FIXTURES` points elsewhere.

### 3. AnTT's 2,293 fixtures

AnTT's fixtures are short test texts, one rule each. Line 1 of each
says what the checker must answer: accept, or reject with a kind of
error in a named definition. They live in `antt/fixtures/` in AnTT's
repository, [anthropics/rattle](https://github.com/anthropics/rattle).
Check it out beside this repository, as `../rattle`; the gate then
finds the fixtures by itself. To use another place, set
`ANTT_FIXTURES` to the fixtures folder or `ANTT_REPO` to the `antt`
folder of the checkout:

```text
$ bun run test/gate.ts --all
area                 accept      reject strict   reject loose      nf   skipped
...
total                1116/1116      1177/1177      1177/1177   93/93         0
fixtures by stage: 1: 404, 2: 746, 3: 200, 4: 664, 5: 279
time 3.4 s; slowest accept/evaluation/ALongComparisonDiffersAtItsEndTwin.core.antt 664 ms

0 mismatches:
```

A rejection counts as strict when the kind of error and the named
definition both match, and as loose when only the kind matches. `nf`
compares a printed normal form with the file AnTT wrote beside the
fixture.

`docs/RULES.md` gives each of AnTT's rule ids an anchor here.
`bun run rules` checks that every row id in AnTT's
`docs/kernel/judge-rules.md` has one, and that every TypeScript name the
file cites exists in `src/kernel/`. It finds that file in the checkout
beside this repository; `ANTT_JUDGE_RULES` or `ANTT_REPO` points
elsewhere:

```text
$ bun run rules
331 anchors, 326 row ids compared, 300 TypeScript names cited
```

### 4. A whole library

AnTT's standard library `std` is 85 modules of mathematics. AnTT
elaborates it and writes the finished terms to an export file. The
export reader in `src/export/` checks each item's SHA-256 digest and
gives the item to the kernel, which checks it again. It believes
nothing in the file, not even the mark that says an item was admitted.

You need a Rust toolchain; `antt/rust-toolchain.toml` in the rattle
checkout pins the version. The build below was already done, so it
finished at once; a first build takes longer.

```text
$ cd ../rattle/antt
$ cargo build --release -p antt-export
    Finished `release` profile [optimized] target(s) in 0.19s
$ target/release/antt-export -o /tmp/antt-std.export lib/src
antt-export: /tmp/antt-std.export: 6455 items, 5754176 bytes; the kernel's trust report is NOT clean
$ cd ../../anttts
$ bun run load-export /tmp/antt-std.export
$ bun run test/load-export.ts /tmp/antt-std.export
header: build "src-30cb26e4f61e9d0610518756ac63270f8b8c56279940d90864c727467f299c4d"; clean false; 6455 items
how: antt-export: the library std, elaborated from source in one session; modules of its own: 85; of its dependencies: 0; source root: lib/src; no cache; step limit: the kernel's default (and 430 more lines)
read in 1340 ms: every digest matches; 150791 back-references; assumed: Prim.Axiom.lem, Prim.Axiom.ac; on trust: 0
loaded in 3266 ms: 3 built-ins equal to this kernel's, 4 Kan helpers checked, 6448 items admitted
every item is admitted
```

All 6,455 items load: 3 built-ins equal to the kernel's own, 4 helper
terms of the Kan rules, and 6,448 items admitted. Two of them are
axioms, `lem` and `ac`: excluded middle and choice. Nothing is taken on
trust. The "NOT clean" and "clean false" marks are expected: every
library export holds the built-in axioms `lem` and `ac` as assumed
items, so the clean byte of the header is 0, and the reader does not
use it.

### 5. The same check as a unit test

```text
$ ANTT_STD_EXPORT=/tmp/antt-std.export bun test test/export.test.ts
(pass) an export of AnTT's standard library (ANTT_STD_EXPORT) > every item is admitted, and the axioms are the two that the file declares [13560.95ms]
 12 pass
 0 fail
```

---

## What "accepted" means here

When this kernel accepts a text, its rules, as written in `src/kernel/`,
accept it. That is all.

- **Agreement is evidence, not proof.** The kernel gives AnTT's verdict
  on all 2,293 fixtures and admits every item of `std`. That shows the
  two kernels agree on those inputs. It does not show that either one is
  sound.
- **AnTT's main kernel has no published proof.** AnTT's proved kernel
  has a theorem in Lean ("no ⊥"), but it is a different program. Agreeing
  with the main kernel is agreeing with a program, not with a theorem.
- **Native values are left out.** AnTT can compute with native literals
  and operations. This kernel has none, so texts that need them are out
  of its reach.
- **Two axioms.** `std` assumes `lem` and `ac`. The kernel admits them
  as axioms and reports them; it does not prove them.

## Soundness testing

`test/soundness/` tries to make the kernel accept something false. It
does not prove soundness; it makes some kinds of fault less likely. It
is in progress, in four parts: attacks, each with an honest twin that
must still pass; mutation testing of the kernel; differential fuzzing,
which sends small changes of AnTT's fixtures to this kernel and to
`antt check` and compares the answers; and laws on well-typed terms,
such as subject reduction.
The attack suite runs with `bun run soundness:attacks`.

Faults found and fixed so far:

- **A1.** Malformed levels given straight to the kernel's entry points
  gave Type-in-Type. Fixed in `eb34382`.
- **F1.** A diagonal face was keyed like an end face, so the kernel
  answered no to a correct text. Fixed in `42c3e64`.
- **F3.** Eta at a V type or a composite met a `vin` or a `box` made
  at a dimension variable and stopped with an internal error. Fixed in
  `515a672`.
- **F4.** The step limit did not count the work on a hypothesis's
  clauses, so a text with many clauses ran for seconds. Fixed in
  `f0e26b3`.
- **F2.** Controlled delta paid for a failed try again at each nested
  layer, so two different Church numerals took more than 200,000,000
  steps to tell apart. Fixed in `e905fa8`.

A known limit stays by design: the kernel keeps no memo tables, so a
few texts that AnTT accepts in milliseconds give `ResourceLimit` here.

---

## Layout

- `src/kernel/` the kernel: terms, values, evaluation, conversion, the
  Kan operations, data types, the universe, the checker. Trusted.
- `src/text/` the reader for AnTT's core text format. Not trusted.
- `src/export/` the reader for AnTT's export files. Not trusted.
  `host.ts` alone reads files.
- `test/` unit tests; `gate.ts`, the fixture gate; `rules.ts`;
  `trusted-lines.ts`; `load-export.ts`; `soundness/`.
- `docs/RULES.md` the rules appendix; `docs/rules.pdf` (from
  `docs/rules.tex`) the same rules as inference rules.
- `book/` the eighteen chapters, their code in `book/tryit/`, and the
  notation card.
- `scripts/` the tools that build and check the book, and the
  in-browser editor and runner in `scripts/sandbox/`.

## How it relates to AnTT

AnTT, in [anthropics/rattle](https://github.com/anthropics/rattle), is
the reference. This kernel follows the rules in AnTT's `docs/kernel/`
pages, and it is checked against AnTT's fixtures and its `std` export.
No code is copied from AnTT. Two things in this repository do come from it, and say so:
the seven fixtures in `book/tryit/fixtures.ts`, copied byte for byte
with their license headers, and the Rust column of `docs/RULES.md`,
copied from AnTT's `docs/kernel/judge-rules.md`. [NOTICE](NOTICE) has
the attribution.

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
