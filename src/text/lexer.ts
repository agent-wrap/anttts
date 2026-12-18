/**
 * The lexer of the core text format (antt-text lexer.rs). Untrusted: it only
 * turns text into tokens; the kernel checks everything again.
 */

export interface Span {
  readonly start: number;
  readonly end: number;
}

export type Tok =
  | { readonly t: "Ident"; readonly name: string }
  /** `x@k`: the name `x` past `k` nearer bindings of its spelling. */
  | { readonly t: "Marked"; readonly name: string; readonly past: number }
  /** `.f` written right after the token before it. */
  | { readonly t: "Proj"; readonly name: string }
  | { readonly t: "Num"; readonly n: number }
  /** `\nat 5`, without the backslash. */
  | { readonly t: "Lit"; readonly text: string }
  | { readonly t: "Reserved"; readonly word: string }
  | { readonly t: Punct }
  | { readonly t: Keyword };

export type Punct =
  | "(" | ")" | "{" | "}" | ":" | ";" | "," | "=" | "→" | "λ" | "." | "⊔" | "+" | "|" | "?"
  | "[" | "]" | "@" | "↦" | "∧" | "∨" | "⊤" | "⊥" | "⟨" | "⟩" | "*" | "×";

export type Keyword =
  | "𝕀" | "𝔽" | "Υ" | "Ext" | "PathP" | "Path" | "coe" | "fcoe" | "tcoe" | "hcom" | "V" | "vin"
  | "vproj" | "box" | "cap" | "in_s" | "out_s" | "Sub" | "let" | "in" | "the" | "Type" | "record"
  | "sealed" | "symbol" | "axiom";

const KEYWORDS: ReadonlySet<string> = new Set<Keyword>([
  "𝕀", "𝔽", "Υ", "Ext", "PathP", "Path", "coe", "fcoe", "tcoe", "hcom", "V", "vin", "vproj", "box",
  "cap", "in_s", "out_s", "Sub", "let", "in", "the", "Type", "record", "sealed", "symbol", "axiom",
]);
const RESERVED: ReadonlySet<string> = new Set(["data", "where", "elim", "com"]);

/** Whether a word made of identifier characters is no name: a keyword, a reserved word, `+` or `*`. */
export function isKeyword(word: string): boolean {
  return KEYWORDS.has(word) || RESERVED.has(word) || word === "+" || word === "*";
}

export const PUNCTUATION = "(){}:;,.=→λ×⊔?|[]@↦∧∨⊤⊥⟨⟩\"";

/** An error of the reader: its kind, its words, and where. */
export class ReadError extends Error {
  readonly kind: string;
  readonly at: number;
  definition: string | null;
  constructor(kind: string, message: string, at: number, definition: string | null = null) {
    super(message);
    this.kind = kind;
    this.at = at;
    this.definition = definition;
  }
}

export const parseError = (at: number, message: string): ReadError => new ReadError("Parse", message, at);

/**
 * True if `c` may not appear anywhere in a text: control characters other
 * than the newline, other white space, and characters a reader cannot see.
 * (The Rust reader uses a generated Unicode table; this uses the nearest
 * Unicode properties that JavaScript's regular expressions have.)
 */
export function isForbidden(c: string): boolean {
  const code = c.codePointAt(0) ?? 0;
  if (code < 0x80) return c !== "\n" && (code < 0x20 || code === 0x7f);
  return /[\p{Cc}\p{Cf}\p{Co}\p{Cn}\p{Zs}\p{Zl}\p{Zp}\p{Script=Hebrew}\p{Script=Arabic}\p{Script=Syriac}\p{Script=Thaana}\p{Script=Nko}]/u.test(c)
    && !(code >= 0x2135 && code <= 0x2138);
}

export function isIdentChar(c: string): boolean {
  return c !== " " && c !== "\n" && c !== "\\" && !isForbidden(c) && !PUNCTUATION.includes(c);
}

function forbiddenMessage(c: string): string {
  const code = (c.codePointAt(0) ?? 0).toString(16).toUpperCase().padStart(4, "0");
  if (c === "\t") return "tab character (U+0009): write spaces";
  if (c === "\r") return "carriage return (U+000D): use LF line endings";
  return `character U+${code} is not allowed in a text: it is invisible, or white space other than the space and the newline`;
}

/** Refuses the text at its first forbidden character. */
export function checkCharacters(src: string): void {
  let i = 0;
  for (const c of src) {
    if (isForbidden(c)) throw parseError(i, forbiddenMessage(c));
    i += c.length;
  }
}

/** The number that `word` is if it is all ASCII digits; `null` if it is not. Throws for a second spelling. */
function numberOf(word: string, at: number): number | null {
  if (word === "" || !/^[0-9]+$/.test(word)) return null;
  if (word.length > 1 && word.startsWith("0")) {
    throw parseError(at, `the number ${word} begins with a zero. For a name with these digits, write \`"${word}"\``);
  }
  const n = Number(word);
  if (n >= 2 ** 32) throw parseError(at, `the number ${word} is too large: a number is less than 4294967296`);
  return n;
}

/** Where the block comment that opens at `open` ends, or -1. */
function blockCommentEnd(src: string, open: number): number {
  let depth = 0;
  let i = open;
  while (i + 1 < src.length) {
    const two = src.slice(i, i + 2);
    if (two === "{-") depth += 1;
    else if (two === "-}" && depth === 1) return i + 2;
    else if (two === "-}") depth -= 1;
    else {
      i += 1;
      continue;
    }
    i += 2;
  }
  return -1;
}

type Piece =
  | "Space" | "Comment" | "UnclosedComment" | "Hole" | "Quoted" | "UnclosedQuote" | "Literal"
  | "Projection" | "Punctuation" | "StrayDot" | "Word" | "Other";

const charAt = (s: string, i: number): string => {
  const c = s.codePointAt(i);
  return c === undefined ? "" : String.fromCodePoint(c);
};

function run(s: string, from: number, keep: (c: string) => boolean): number {
  let i = from;
  while (i < s.length) {
    const c = charAt(s, i);
    if (!keep(c)) break;
    i += c.length;
  }
  return i - from;
}

/** The length of a quoted literal text at `i` (`"…"` with escapes), or -1. */
function quotedExtent(s: string, i: number): number {
  if (s[i] !== '"') return -1;
  let k = i + 1;
  while (k < s.length && s[k] !== '"' && s[k] !== "\n") k += s[k] === "\\" ? 2 : 1;
  return s[k] === '"' ? k + 1 - i : -1;
}

/** The piece of `src` that starts at `i`, and where it ends (lexer.rs `piece`). */
function piece(src: string, i: number): [Piece, number] {
  const c = charAt(src, i);
  const lineEnd = (): number => {
    const k = src.indexOf("\n", i);
    return k < 0 ? src.length : k;
  };
  if (c === " " || c === "\n") return ["Space", i + 1];
  if (src.startsWith("--", i)) return ["Comment", lineEnd()];
  if (src.startsWith("{-", i)) {
    const end = blockCommentEnd(src, i);
    return end < 0 ? ["UnclosedComment", src.length] : ["Comment", end];
  }
  if (c === "?") return ["Hole", i + 1 + run(src, i + 1, (d) => /^[0-9]$/.test(d))];
  if (c === '"') {
    let k = i + 1;
    while (k < src.length && src[k] !== '"' && src[k] !== "\n") k += 1;
    if (src[k] === '"') return ["Quoted", k + 1];
    return ["UnclosedQuote", k];
  }
  if (c === "\\") {
    const ext = run(src, i + 1, isIdentChar);
    const at = i + 1 + ext;
    if (ext > 0 && src[at] === " ") {
      const textAt = at + 1;
      const len = /^[0-9]/.test(src[textAt] ?? "") ? run(src, textAt, isIdentChar) : quotedExtent(src, textAt);
      if (len >= 0 && !(len === 0)) return ["Literal", textAt + len];
    }
    return ["Other", i + 1];
  }
  if (c === ".") {
    const prev = i > 0 ? src[i - 1] ?? "" : "";
    const touching = prev !== "" && !/\s/u.test(prev);
    const len = run(src, i + 1, isIdentChar);
    const after = src.slice(i + 1, i + 3);
    if (touching && len > 0) return ["Projection", i + 1 + len];
    if (touching && after.startsWith('"')) return ["Punctuation", i + 1];
    if (after === "" || after.startsWith(" ") || after.startsWith("\n")) return ["Punctuation", i + 1];
    if (after.startsWith("{-")) return ["Punctuation", i + 1];
    return ["StrayDot", i + 1];
  }
  if (isIdentChar(c)) return ["Word", i + run(src, i, isIdentChar)];
  if (PUNCTUATION.includes(c)) return ["Punctuation", i + c.length];
  return ["Other", i + c.length];
}

/** The name whose quoted pieces are `pieces` (names.rs `of_pieces`); throws at a bad escape. */
function ofPieces(pieces: string, at: number): string {
  const escaped = (c: string): boolean => c === '"' || c === "\\" || c === "\n" || isForbidden(c);
  let name = "";
  let k = 0;
  while (k < pieces.length) {
    const c = charAt(pieces, k);
    if (!escaped(c)) {
      name += c;
      k += c.length;
      continue;
    }
    if (c !== "\\") {
      throw parseError(at + k, `in a quoted name this character is written \`\\u{${(c.codePointAt(0) ?? 0).toString(16)}}\``);
    }
    const how = "an escape is `\\u{H}`, H the character's code in lower-case hexadecimal digits, one to six, with no leading zero";
    const m = /^\\u\{([^}]*)\}/.exec(pieces.slice(k));
    const digits = m?.[1];
    if (digits === undefined || digits === "" || digits.length > 6 || !/^[0-9a-f]+$/.test(digits)) {
      throw parseError(at + k, `this backslash begins no escape: in a quoted name ${how}`);
    }
    if (digits.length > 1 && digits.startsWith("0")) {
      throw parseError(at + k, `this escape has a leading zero: in a quoted name ${how}`);
    }
    const code = parseInt(digits, 16);
    if (code > 0x10ffff || (code >= 0xd800 && code <= 0xdfff)) {
      throw parseError(at + k, `this escape is the code of no character: in a quoted name ${how}`);
    }
    const ch = String.fromCodePoint(code);
    if (!escaped(ch)) {
      throw parseError(at + k, `\`${ch}\` stands for itself in a quoted name: only a character that cannot is escaped, so that a name has one spelling`);
    }
    name += ch;
    k += 4 + digits.length;
  }
  return name;
}

const PUNCTS: ReadonlySet<string> = new Set("(){}:;,=→λ⊔|[]@↦∧∨⊤⊥⟨⟩×.");

/** The tokens of `src[base, end)`, with their spans (offsets into `src`). */
export function lex(src: string, base: number, end: number): [Tok, Span][] {
  const text = src.slice(0, end);
  const out: [Tok, Span][] = [];
  let i = base;
  while (i < text.length) {
    const [kind, stop] = piece(text, i);
    const start = i;
    const word = text.slice(start, stop);
    const span = { start, end: stop };
    i = stop;
    switch (kind) {
      case "Space":
      case "Comment":
        continue;
      case "UnclosedComment":
        throw parseError(start, "unterminated block comment (comments nest: each `{-` inside one needs its own `-}`)");
      case "Hole":
        out.push([{ t: "?" }, span]);
        continue;
      case "UnclosedQuote":
        throw parseError(start, text.indexOf('"', start + 1) >= 0
          ? "a quoted name must end on the line it starts on"
          : "a quoted name is not closed before the end of the text");
      case "Quoted": {
        const name = ofPieces(word.slice(1, -1), start + 1);
        const last = out[out.length - 1];
        if (last !== undefined && last[0].t === "." && last[1].end === start) {
          out.pop();
          out.push([{ t: "Proj", name }, { start: start - 1, end: stop }]);
          continue;
        }
        out.push([{ t: "Ident", name }, span]);
        continue;
      }
      case "Literal":
        out.push([{ t: "Lit", text: word.slice(1) }, span]);
        continue;
      case "Projection":
        numberOf(word.slice(1), start + 1);
        out.push([{ t: "Proj", name: word.slice(1) }, span]);
        continue;
      case "StrayDot":
        throw parseError(start, "a dot must be followed by white space (it ends a binder's names: `λ x. t`) or, with no white space on either side, by a field's name (a projection: `t.f`)");
      case "Punctuation": {
        if (!PUNCTS.has(word)) throw parseError(start, `unexpected character \`${word}\``);
        out.push([{ t: word as Punct }, span]);
        continue;
      }
      case "Word": {
        const at = out[out.length - 1];
        const name = out[out.length - 2];
        if (/^[0-9]/.test(word) && at !== undefined && name !== undefined && at[0].t === "@" &&
            name[0].t === "Ident" && name[1].end === at[1].start && at[1].end === start) {
          if (!/^[1-9][0-9]*$/.test(word) || Number(word) >= 2 ** 32) {
            throw parseError(start, `after \`@\` a mark has a number from 1 to 4294967295, as one writes it, not \`${word}\` (an extension application is written with spaces: \`p @ r\`)`);
          }
          out.pop();
          out.pop();
          out.push([{ t: "Marked", name: name[0].name, past: Number(word) }, { start: name[1].start, end: stop }]);
          continue;
        }
        if (word === "+") out.push([{ t: "+" }, span]);
        else if (word === "*") out.push([{ t: "*" }, span]);
        else if (RESERVED.has(word)) out.push([{ t: "Reserved", word }, span]);
        else if (KEYWORDS.has(word)) out.push([{ t: word as Keyword }, span]);
        else {
          const n = numberOf(word, start);
          out.push([n === null ? { t: "Ident", name: word } : { t: "Num", n }, span]);
        }
        continue;
      }
      case "Other": {
        const c = charAt(text, start);
        throw parseError(start, c === "\\"
          ? "a backslash begins a native literal, `\\nat 5` or `\\string \"x\"` (with one space, on one line), or, in a quoted name, an escape, `\"a\\u{22}b\"`"
          : isForbidden(c) ? forbiddenMessage(c) : `unexpected character \`${c}\``);
      }
    }
  }
  return out;
}

/** Splits a text into declaration blocks: each starts at a piece that begins a line and is not white space or a comment. */
export function blocks(src: string): { start: number; end: number }[] {
  const starts: number[] = [];
  let i = 0;
  while (i < src.length) {
    const [kind, end] = piece(src, i);
    const trivia = kind === "Space" || kind === "Comment" || kind === "UnclosedComment";
    if (!trivia && (i === 0 || src[i - 1] === "\n")) starts.push(i);
    i = end;
  }
  return starts.map((s, k) => ({ start: s, end: starts[k + 1] ?? src.length }));
}

/** 1-based line and column (in characters) of an offset. */
export function lineCol(src: string, off: number): { line: number; col: number } {
  const before = src.slice(0, off);
  const line = before.split("\n").length;
  const lastNl = before.lastIndexOf("\n");
  return { line, col: [...before.slice(lastNl + 1)].length + 1 };
}

export function describe(tok: Tok): string {
  switch (tok.t) {
    case "Ident":
      return `identifier \`${tok.name}\``;
    case "Marked":
      return `marked name \`${tok.name}@${tok.past}\``;
    case "Proj":
      return `projection \`.${tok.name}\``;
    case "Num":
      return `number ${tok.n}`;
    case "Lit":
      return "native literal (as an argument it stands in parentheses)";
    case "Reserved":
      return `\`${tok.word}\``;
    default:
      return `\`${tok.t}\``;
  }
}
