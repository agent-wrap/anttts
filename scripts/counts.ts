/**
 * The sizes of the kernel and the readers, as `bun run trusted-lines`
 * prints them for the last commit.
 *
 * A chapter or the README writes a size as
 *
 *   <!-- count: kernel -->4,547<!-- /count -->
 *
 * and scripts/book-sync.ts fills in the number, so the book cannot carry
 * a stale one: the gates fail when a number differs from its regeneration.
 * The keys are `kernel`, `kernel-files`, `text` and `export`.
 *
 * The count is of HEAD, not of the working tree, so uncommitted work in
 * src/ does not reach the book. A commit to src/ leaves the committed
 * numbers behind; the gates only warn about that, and the site build
 * fills them in (bun run --cwd scripts counts), so the live book is
 * current.
 *
 * The README carries no exact size, only a bound that must hold:
 *
 *   <!-- under: kernel -->5,000<!-- /under -->
 *
 * and the gates fail when the count reaches it.
 */
import { spawnSync } from "node:child_process";
import { mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

let cached: Map<string, string> | undefined;

/** Parse the output of test/trusted-lines.ts into the four sizes. */
export function parseTrustedLines(out: string): Map<string, string> {
  const totals = [...out.matchAll(/^\s*total\s+(\d+) code lines/gm)].map((m) => Number(m[1]));
  const kernelFiles = out.split("\n").filter((l) => /^\s+src\/kernel\/\S+\.ts\s+\d+ code lines/.test(l)).length;
  if (totals.length !== 3 || kernelFiles === 0) throw new Error(`unexpected output of test/trusted-lines.ts:\n${out.slice(0, 400)}`);
  const fmt = (n: number): string => n.toLocaleString("en-US");
  return new Map([
    ["kernel", fmt(totals[0] ?? 0)],
    ["kernel-files", String(kernelFiles)],
    ["text", fmt(totals[1] ?? 0)],
    ["export", fmt(totals[2] ?? 0)],
  ]);
}

/** The sizes at HEAD: src/ and the counter are taken from git into a temporary folder. */
export function counts(): Map<string, string> {
  if (cached !== undefined) return cached;
  const dir = mkdtempSync(join(tmpdir(), "anttts-counts-"));
  try {
    const archive = spawnSync("sh", ["-c", `git archive HEAD src test/trusted-lines.ts | tar -x -C "${dir}"`], { encoding: "utf8" });
    if (archive.status !== 0) throw new Error(`git archive failed: ${archive.stderr.slice(0, 300)}`);
    const r = spawnSync("bun", [join(dir, "test/trusted-lines.ts")], { encoding: "utf8" });
    if (r.status !== 0) throw new Error(`test/trusted-lines.ts exited ${r.status}: ${(r.stderr || r.stdout).slice(0, 300)}`);
    cached = parseTrustedLines(r.stdout);
    return cached;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const COUNT = /<!-- count: ([a-z-]+) -->[^<]*<!-- \/count -->/g;
const UNDER = /<!-- under: ([a-z-]+) -->([^<]*)<!-- \/under -->/g;

/** The text with every count marker emptied, to compare texts apart from their sizes. */
export function withoutCounts(text: string): string {
  return text.replace(COUNT, (_all, key: string) => `<!-- count: ${key} --><!-- /count -->`);
}

/** One message for each bound marker that the count at HEAD does not stay under. */
export function brokenBounds(text: string): string[] {
  if (!text.includes("<!-- under: ")) return [];
  const sizes = counts();
  const out: string[] = [];
  for (const m of text.matchAll(UNDER)) {
    const key = m[1] ?? "";
    const bound = Number((m[2] ?? "").replace(/,/g, ""));
    const n = Number((sizes.get(key) ?? "").replace(/,/g, ""));
    if (!Number.isFinite(bound) || bound <= 0) out.push(`bound "${m[2]}" for ${key} is not a number`);
    else if (!Number.isFinite(n) || sizes.get(key) === undefined) out.push(`unknown count "${key}"`);
    else if (n >= bound) out.push(`${key} is ${sizes.get(key)} lines, not under ${m[2]}`);
  }
  return out;
}

/** Fill in every count marker of a text. */
export function fillCounts(text: string): string {
  if (!text.includes("<!-- count: ")) return text;
  const sizes = counts();
  return text.replace(COUNT, (_all, key: string) => {
    const n = sizes.get(key);
    if (n === undefined) throw new Error(`unknown count "${key}" (known: ${[...sizes.keys()].join(", ")})`);
    return `<!-- count: ${key} -->${n}<!-- /count -->`;
  });
}

// The site build: fill in the sizes of every chapter from HEAD.
if (import.meta.main) {
  for (const name of readdirSync("book").filter((n) => /^ch\d\d\.md$/.test(n))) {
    const path = `book/${name}`;
    const before = readFileSync(path, "utf8");
    const after = fillCounts(before);
    if (after !== before) {
      writeFileSync(path, after);
      console.log(`counts filled in ${path}`);
    }
  }
}
