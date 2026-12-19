# How the book is built

Maintainer notes for [the book](../book/README.md): who it is for, how
a chapter is put together, where its code lives, and the gates in
`book-gates.ts`. None of this is reader-facing. The machinery is
ported from [tean](https://github.com/agent-wrap/tean) (its
`docs/BOOK.md`), and the conventions are the same.

## The reader and the goal

A software engineer who knows TypeScript and has never opened a proof
assistant. The book is done with them when they have built a small
kernel for AnTT's theory, cubes included, used it to prove a program
meets a spec, and can say what an "accepted" verdict does and does not
establish. The plan has three parts. Chapters 1 to 10 build a kernel
for ordinary type theory, from three nodes to a verified program.
Chapters 11 to 15 add the interval, paths, `coe` and `hcom`,
univalence and higher inductive types. Chapters 16 to 18 break the
kernel, map what AnTT adds, and test the kernel in `src/` against
AnTT's fixtures. [SUMMARY.md](../book/SUMMARY.md) lists the chapters.

## How a chapter is put together

A chapter is a sequence of numbered steps, each one idea, each ending
in something the reader does:

- **predict, then run**: a question in the prose followed by a live
  block that answers it;
- **break it**: an edit to the kernel that removes one rule, so the
  reader sees what the rule was for;
- **an exercise**: a block with a gap, which reports ✓ or ✗ by itself
  and has a solution one click away.

A chapter opens with what the reader will build and closes with "What
you have". A map chapter (listed in `MAP_CHAPTERS` in
`book-gates.ts`) has nothing to run.

Writing rules:

- Code first, then the name for it, then the notation, if any.
- Reach for what the reader knows: a discriminated union, a generic, a
  `reduce`, structural typing, `never`, type erasure.
- Short sentences and plain words. No AnTT surface syntax before the
  chapter that introduces core text.
- The book describes the kernel and the theory as they are. It is not
  a development diary.

## Where the code lives

All code is in `../book/tryit/`. A chapter never contains hand-written
code or hand-written output. It contains markers:

```text
<!-- live: tryit/ch04-2.ts -->          the file, then what it prints
<!-- exercise: tryit/ch04-ex1.ts -->    the file, then ch04-ex1.solution.ts
<!-- excerpt: tryit/kernel1.ts infer -->  one top-level declaration
<!-- count: kernel -->N<!-- /count -->     a size, from scripts/counts.ts
```

`bun run --cwd scripts sync` writes the fenced blocks and outputs after
each marker by reading and running the files. It also writes each
`count` marker from the sources at the last commit. Edit a file, run
the script, commit both. The site build fills the `count` markers again
(`bun run --cwd scripts counts`), so the live book is current even when
a commit to `src/` left the committed numbers behind.

Files: `chNN-K.ts` is the Kth live block of chapter NN; `chNN-exK.ts`
and `chNN-exK.solution.ts` are an exercise and its solution; the
kernel at each stage is one whole file (`kernel1.ts`, `kernel2.ts`, …),
and the stages repeat each other on purpose, so a reader sees one
whole file per stage. Top-level declarations in these files are
separated by blank lines and contain none, because that is how
`excerpt` finds where one ends.

An exercise prints a line with ✓ when solved and ✗ when not, and has
`TODO` on every line the reader is meant to change. The sandbox tints
those lines. That is the whole protocol between an exercise and the
sandbox.

## The live sandbox

On github.com a chapter is static: code, then a `<details>` block with
the output or the solution. On the site every `live` and `exercise`
block is an editor.

- `mdbook-sandbox.ts` is an mdBook preprocessor. It wraps each marked
  group in `<div class="sandbox" data-file=...>`.
- `sandbox/sandbox.ts` runs in the browser. It fetches the file and
  everything it imports (mdBook copies `tryit/` to the site), shows
  each as a tab in a CodeMirror editor, strips types with sucrase, and
  runs the result in a Web Worker with a five-second limit. It compares
  the output with the chapter's.
- A block that imports from `../../src/` gets the real kernel:
  `sandbox/kernel-entry.ts` bundled as `book/sandbox/antt-kernel.js`.
  It exports `Kernel`, `Session`, `normalForm` and `printTerm`, and
  `tryit/antt.ts` wraps them for the chapters.
- `sandbox/typecheck-worker.ts` is the TypeScript compiler in a second
  worker. It loads on the first edit or run. Type errors are underlined
  and listed above the output, and never stop a run.

## Commands

The book's tools are a package of their own in this folder, so the
kernel's `package.json` does not carry the browser dependencies. Run
`bun install --cwd scripts` once, then from the repository root:

| command | does |
|---|---|
| `bun run --cwd scripts sync` | regenerate the code blocks and outputs in `book/ch*.md` |
| `bun run --cwd scripts counts` | fill in only the sizes in `book/ch*.md` (the site build runs it) |
| `bun run --cwd scripts gen` | regenerate `book/SUMMARY.md` and `book/NOTATION.md` |
| `bun run --cwd scripts gates` | the gates below |
| `bun run --cwd scripts check` | `tsc` over `scripts/` and `book/tryit/` |
| `bun run --cwd scripts site` | build the bundles and the site into `site/` |
| `bun run --cwd scripts serve` | the same, served with live reload (`PORT`, default 3007) |

`site.sh` uses `mdbook` and `mdbook-katex` from `PATH`, or takes them
from nixpkgs, which does not pin them (last tested: mdBook 0.5.4,
mdbook-katex 0.10.0).
`book/sandbox/` and `site/` are build output.

## The gates (`book-gates.ts`, run in CI)

1. Chapters `ch01.md`, `ch02.md`, … with no gap but the held ones
   (`HELD_CHAPTERS` in `gen-summary.ts`), 250 lines of prose
   each at most, each opening `# Chapter N — <title>`.
2. Each chapter ends with a link to the next by its real title, and
   every chapter cross-reference resolves.
3. Every chapter equals its own regeneration by `book-sync.ts`. Every
   exercise starts unsolved, marks where to type with `TODO`, and its
   solution solves it. Every chapter but a map has something to run
   and an exercise. Every file in `tryit/` is clean under the type
   checker the sandbox runs.
4. Every `[R: ID]` citation in a chapter's prose links to
   `../docs/RULES.md#anchor`, and the anchor exists there. The rules
   appendix is the kernel's; the book cites it and does not copy it.
5. No term is used before the chapter that defines it
   ([terms.json](../book/terms.json)).
6. [NOTATION.md](../book/NOTATION.md) and
   [SUMMARY.md](../book/SUMMARY.md) equal fresh generations.
7. A `count` marker that differs from `scripts/counts.ts` on the last
   commit is a warning, not a failure. `README.md` has no exact size:
   its `<!-- under: kernel -->N<!-- /under -->` bound must hold.

## What is not claimed

Nobody has watched a reader work through this book. The step structure
follows what is known to work for technical tutorials (worked examples
next to practice, prediction before running, small auto-checked
exercises), but whether these chapters teach is open until real readers
have tried them.
