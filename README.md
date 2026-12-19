# anttts

A proof checker for [AnTT](https://github.com/anthropics/rattle), the
proof assistant behind Rattle, written in TypeScript, and an
interactive book about how to build one.

The kernel aims at the de Bruijn criterion: the part you must trust is
small enough for one person to read. It is <!-- count: kernel -->4,585<!-- /count --> lines of code in <!-- count: kernel-files -->17<!-- /count --> files,
with no dependencies and no I/O. It gives AnTT's verdict on all 2,293
of AnTT's fixtures and admits every item of AnTT's standard library.

- **The book:** [book/](book/README.md), eighteen chapters with live
  code, for engineers who know TypeScript and have never used a proof
  assistant. Site: [agent-wrap.github.io/anttts](https://agent-wrap.github.io/anttts/),
  built by the `pages` workflow (Settings → Pages → Source: GitHub Actions).
- **The rules:** [docs/rules.pdf](docs/rules.pdf) as inference rules,
  and [docs/RULES.md](docs/RULES.md) with each rule's function here
  and its place in AnTT's code.

## Run it

You need [Bun](https://bun.sh). The commands that use AnTT find its
repository beside this one, at `../rattle`; `ANTT_REPO` points
elsewhere.

```text
bun install
bun run check                    # tsc, strict
bun test                         # unit tests
bun book/tryit/ch18-1.ts         # seven AnTT fixtures, no checkout needed
bun run gate -- --all            # all 2,293 fixtures: 0 mismatches
bun run load-export FILE         # an export of AnTT's std, item by item
```

To make that export, in `../rattle/antt`:
`cargo build --release -p antt-export && target/release/antt-export -o /tmp/antt-std.export lib/src`.
To serve the book locally: `cd scripts && bun install && bun run serve`
(needs `mdbook` and `mdbook-katex`, or Nix).

## Layout

- `src/kernel/`: the kernel. The only part that decides a verdict, and
  the only part you must trust.
- `src/text/` and `src/export/`: the readers of AnTT's core text (<!-- count: text -->2,989<!-- /count --> lines) and export files (<!-- count: export -->1,804<!-- /count --> lines).
  Not trusted for the verdict, but they decide which statement is
  checked.
- `test/`: unit tests, the fixture gate, the rules check and the
  soundness tests.
- `book/`: the chapters, with their code in `book/tryit/`. `scripts/`:
  the tools that build and check the book.
- `docs/`: the rules.

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE). The seven
fixtures in `book/tryit/fixtures.ts` and the Rust column of
`docs/RULES.md` come from AnTT; [NOTICE](NOTICE) has the attribution.
