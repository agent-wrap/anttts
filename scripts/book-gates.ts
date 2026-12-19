/**
 * The book's CI gates (see scripts/BOOK.md). Every check is mechanical
 * and every failure names its file. Run: bun run scripts/book-gates.ts
 *
 * Gates:
 *  1. The chapters are book/ch01.md, ch02.md, … with no gap but the
 *     held chapters (HELD_CHAPTERS in gen-summary.ts), each at most 250
 *     lines of prose, each opening "# Chapter N — <title>".
 *  2. Each chapter but the last ends with a link to the next by its real
 *     title and filename, and every "Chapter N" mention points at a
 *     chapter that exists.
 *  3. Code: every chapter equals its own regeneration by
 *     scripts/book-sync.ts, so each code block is the file it names and
 *     each output is what that file prints. A size of the kernel or a
 *     reader that differs from trusted-lines at HEAD is only a warning:
 *     the site build fills it in. The README's bound on the kernel's
 *     size must hold. Every exercise starts
 *     unsolved and its solution solves it. An exercise marks the lines
 *     to change with TODO (the sandbox tints them) and its solution has
 *     none left. Every chapter but a map (MAP_CHAPTERS) has something to
 *     run and something to solve. Every file in book/tryit/ is clean
 *     under the type checker the sandbox runs in the browser.
 *  4. Rule citations: the kernel's rules appendix is docs/RULES.md, one
 *     entry per AnTT rule id. A chapter cites a rule in prose as
 *     [R: ID](../docs/RULES.md#anchor), and the anchor must exist there.
 *  5. No forward references: each term in book/terms.json first occurs in
 *     or after its defining chapter.
 *  6. The generated pages are fresh: book/NOTATION.md from
 *     book/terms.json, book/SUMMARY.md from the chapter headings.
 *
 * Reference scanning is wrap-aware: chapters are scanned as joined text,
 * so a citation broken across a line wrap is still found.
 */
import { readFileSync, existsSync, readdirSync } from "node:fs";
import ts from "typescript";
import { makeChecker, collectLibs } from "./sandbox/typecheck.ts";
import { readLib } from "./sandbox/libs.ts";
import { basename } from "node:path";
import { generateNotationCard, loadTerms } from "./gen-notation-card.ts";
import { generateSummary, HELD_CHAPTERS } from "./gen-summary.ts";
import { sync, markers, runFile } from "./book-sync.ts";
import { brokenBounds, withoutCounts } from "./counts.ts";

/** Chapters that are a map and have nothing to run. */
const MAP_CHAPTERS = new Set<number>([17]);
const RULES = "docs/RULES.md";

let failures = 0;
function fail(msg: string): void {
  failures++;
  console.error(`GATE FAIL: ${msg}`);
}

let warnings = 0;
function warn(msg: string): void {
  warnings++;
  // GitHub shows a ::warning:: line as an annotation on the run.
  console.error(process.env["GITHUB_ACTIONS"] === "true" ? `::warning::${msg}` : `GATE WARN: ${msg}`);
}

function read(path: string): string {
  return readFileSync(path, "utf8");
}

// Gate 1: the chapters, numbered with no gap but the held ones, and the prose cap.
const chapterFiles = readdirSync("book")
  .filter((n) => /^ch\d\d\.md$/.test(n))
  .sort();
const CHAPTER_COUNT = chapterFiles.length;
if (CHAPTER_COUNT === 0) fail("book/ has no chapter");
const numbers: number[] = [];
for (let n = 1; numbers.length < CHAPTER_COUNT; n++) if (!HELD_CHAPTERS.has(n)) numbers.push(n);
for (const [i, f] of chapterFiles.entries()) {
  const n = numbers[i] ?? 0;
  const want = `ch${String(n).padStart(2, "0")}.md`;
  if (f === want) continue;
  if (HELD_CHAPTERS.has(Number(f.slice(2, 4)))) fail(`book/${f} exists: take ${Number(f.slice(2, 4))} out of HELD_CHAPTERS in scripts/gen-summary.ts`);
  else fail(`book/${want} is missing: chapters are numbered from 1 with no gap but the held ones (found book/${f})`);
}
const existing = new Set(chapterFiles.map((f) => Number(f.slice(2, 4))));

interface Chapter {
  path: string;
  num: number;
  text: string;
  joined: string; // wrap-aware: newlines become spaces
  prose: string; // wrap-aware, with fenced blocks removed
  title: string;
}

/** The cap is on PROSE, which is what a reader has to hold in their head.
 *  Code blocks are generated from files and held to their own standard
 *  (gate 3), so counting their lines here would only push authors toward
 *  showing less code. */
const PROSE_CAP = 250;
const stripFences = (s: string): string => s.replace(/```[\s\S]*?```/g, "");

const chapters: Chapter[] = [];
for (const f of chapterFiles) {
  const path = `book/${f}`;
  const text = read(path);
  const lines = text.split("\n");
  const proseLines = stripFences(text).split("\n").length - 1;
  if (proseLines > PROSE_CAP) fail(`${path} has ${proseLines} prose lines (cap: ${PROSE_CAP})`);
  const num = Number(f.slice(2, 4));
  const h1 = /^# Chapter (\d+) — (.+)$/.exec(lines[0] ?? "");
  if (h1 === null || Number(h1[1]) !== num) {
    fail(`${path} first line must be "# Chapter ${num} — <title>"`);
    continue;
  }
  const joined = text.replace(/\n>?\s*/g, " ");
  chapters.push({ path, num, text, joined, prose: stripFences(text).replace(/\n>?\s*/g, " "), title: h1[2] ?? "" });
}

// Gate 2: a resolving next-chapter link, and no dangling cross-reference.
// The link is checked as a link, not as prose: a chapter that renames
// itself breaks the previous chapter's footer, and CI says so.
for (const ch of chapters) {
  const next = chapters.find((c) => c.num === ch.num + 1);
  if (next !== undefined) {
    const expected = `[Chapter ${next.num} — ${next.title}](${basename(next.path)})`;
    if (!ch.joined.includes(expected)) fail(`${ch.path} must end with the link ${expected}`);
  }
  for (const m of ch.joined.matchAll(/[Cc]hapter (\d+)/g)) {
    const n = Number(m[1]);
    if (!existing.has(n)) fail(`${ch.path} references chapter ${n}, which does not exist`);
  }
}

// Gate 3: the code in a chapter is the code in book/tryit/, and it does
// what the chapter says.
for (const ch of chapters) {
  let fresh: string;
  try {
    fresh = sync(ch.text);
  } catch (err) {
    fail(`${ch.path}: ${(err as Error).message}`);
    continue;
  }
  if (withoutCounts(fresh) !== withoutCounts(ch.text)) fail(`${ch.path} is stale against book/tryit (run: bun run --cwd scripts sync)`);
  else if (fresh !== ch.text) warn(`${ch.path}: a size differs from trusted-lines at HEAD; the site build fills it in (to commit it: bun run --cwd scripts sync)`);
  const marked = markers(ch.text);
  for (const [kind, path] of marked) {
    if (kind !== "exercise") continue;
    const solution = path.replace(/\.ts$/, ".solution.ts");
    try {
      if (!read(path).includes("TODO")) fail(`${path} has no TODO marking where to type`);
      if (read(solution).includes("TODO")) fail(`${solution} still has a TODO in it`);
      const before = runFile(path);
      if (!before.includes("✗")) fail(`${path} does not start unsolved (no ✗ in its output)`);
      const after = runFile(solution);
      if (!after.includes("✓") || after.includes("✗")) fail(`${solution} does not solve the exercise`);
    } catch (err) {
      fail((err as Error).message);
    }
  }
  if (!MAP_CHAPTERS.has(ch.num)) {
    if (!marked.some(([k]) => k === "live")) fail(`${ch.path} has nothing to run`);
    if (!marked.some(([k]) => k === "exercise")) fail(`${ch.path} has no exercise`);
  }
}

// The sandbox type-checks in the browser with scripts/sandbox/typecheck.ts.
// Every snippet must be clean under it, or a reader sees errors in code
// they have not touched.
{
  const dir = "book/tryit/";
  const files: Record<string, string> = {};
  for (const name of readdirSync(dir)) if (name.endsWith(".ts")) files[`tryit/${name}`] = read(dir + name);
  for (const p of makeChecker(ts, collectLibs(readLib))(files)) fail(`${p.path}:${p.line}:${p.col} sandbox type error: ${p.message}`);
}

// The README gives a bound on the size of the kernel, not the size.
{
  const readme = read("README.md");
  try {
    if (readme.includes("<!-- count: ")) fail("README.md has an exact size; give a bound with <!-- under: key -->N<!-- /under -->");
    for (const msg of brokenBounds(readme)) fail(`README.md: ${msg}`);
  } catch (err) {
    fail(`README.md: ${(err as Error).message}`);
  }
}

// Gate 4: rule citations land on an entry of the kernel's appendix.
// An anchor is an explicit <a id="…"> or a heading's GitHub slug.
const slug = (heading: string): string =>
  heading
    .trim()
    .toLowerCase()
    .replace(/[^\p{L}\p{N}\s_-]/gu, "")
    .replace(/\s/g, "-");
const anchors = new Set<string>();
if (existsSync(RULES)) {
  const text = read(RULES);
  for (const m of text.matchAll(/<a (?:id|name)="([^"]+)"/g)) anchors.add(m[1] ?? "");
  for (const m of text.matchAll(/^#{1,6} (.+)$/gm)) anchors.add(slug(m[1] ?? ""));
}
let citations = 0;
for (const ch of chapters) {
  for (const m of ch.prose.matchAll(/\[R: ([^\]]+)\](\(([^)]*)\))?/g)) {
    citations++;
    const id = m[1] ?? "";
    const target = m[3];
    if (target === undefined) {
      fail(`${ch.path} citation [R: ${id}] is not linked to ${RULES}`);
      continue;
    }
    const [file, anchor] = target.split("#");
    if (file !== `../${RULES}`) fail(`${ch.path} citation [R: ${id}] links to "${target}", expected ../${RULES}#…`);
    else if (!existsSync(RULES)) fail(`${ch.path} cites [R: ${id}], but ${RULES} does not exist yet`);
    else if (anchor === undefined || !anchors.has(anchor)) fail(`${ch.path} citation [R: ${id}] links to #${anchor ?? ""}, which ${RULES} does not have`);
  }
}

// Gate 5: no forward references. Chapter titles are exempt: a title
// names its own subject. Rule citations are exempt too: they are
// footnotes, and their anchors spell out ids such as "delta5".
const titles = chapters.map((c) => `Chapter ${c.num} — ${c.title}`);
const withoutTitles = (s: string): string =>
  titles.reduce((acc, t) => acc.split(t).join(" "), s).replace(/\[R: [^\]]+\]\([^)]*\)/g, " ");
const terms = loadTerms();
let exempt = 0;
for (const [term, entry] of Object.entries(terms)) {
  // A term may name a planned chapter that is not written yet; it then
  // must not occur anywhere, which the loop below checks.
  if (entry.chapter < 1) fail(`term "${term}" names chapter ${entry.chapter}, which cannot exist`);
  if (entry.gate === false) {
    exempt++;
    if ((entry.gateNote ?? "").length < 20) fail(`term "${term}" opts out of the gate without a gateNote`);
    continue;
  }
  const re = new RegExp(`(?<![A-Za-z0-9])${term.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}`, "i");
  for (const ch of chapters) {
    if (re.test(withoutTitles(ch.joined))) {
      if (ch.num < entry.chapter) fail(`term "${term}" (defined in chapter ${entry.chapter}) first appears in ${ch.path}`);
      break;
    }
  }
}

// Gate 6: the notation card and the table of contents are fresh
// generations. mdBook treats SUMMARY.md as the truth, so a stale entry
// would build a stub page instead of failing.
const fresh = (path: string, want: string): void => {
  if (!existsSync(path)) fail(`${path} missing (run: bun run --cwd scripts gen)`);
  else if (read(path) !== want) fail(`${path} is stale (run: bun run --cwd scripts gen)`);
};
fresh("book/NOTATION.md", generateNotationCard(terms));
fresh("book/SUMMARY.md", generateSummary());

if (failures > 0) {
  console.error(`\n${failures} gate failure(s).`);
  process.exit(1);
}
console.log(
  `book gates: all green (${chapters.length} chapter(s), ${citations} rule citation(s), ` +
    `${Object.keys(terms).length} terms, ${exempt} gate-exempt` +
    `${warnings > 0 ? `, ${warnings} warning(s)` : ""})`,
);
