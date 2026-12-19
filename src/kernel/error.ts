/**
 * Kernel errors. The kind is what fixtures pin (fixtures/README.md); the
 * message is prose for people. The names are those of `ErrorKind` in
 * crates/antt-terms/src/error.rs.
 */

export type ErrorKind =
  | "MetaInKernel"
  | "UnboundVariable"
  | "UnknownDefinition"
  | "LevelArity"
  | "LevelScope"
  | "LevelTooLarge"
  | "DuplicateDefinition"
  | "ExpectedType"
  | "ExpectedFunction"
  | "ExpectedRecord"
  | "InvalidRecordType"
  | "FieldMismatch"
  | "UnknownField"
  | "CannotInfer"
  | "TypeMismatch"
  | "NotYetSupported"
  | "InvalidSignature"
  | "UnknownData"
  | "ExpectedDataType"
  | "ConstructorArity"
  | "IndexMismatch"
  | "InvalidLiteral"
  | "Internal"
  | "ExpectedDimension"
  | "ExpectedCofibration"
  | "NotKan"
  | "BoundaryMismatch"
  | "ExpectedPath"
  | "ExtBoundaryScope"
  | "AnnotationMismatch"
  | "CofibrationNotEntailed"
  | "IllSorted"
  | "InvalidSeal"
  | "ExpectedVType"
  | "ExpectedComposite";

/** A refusal: the item is not admitted. */
export class KernelError extends Error {
  readonly kind: ErrorKind;
  constructor(kind: ErrorKind, message: string) {
    super(`${kind}: ${message}`);
    this.kind = kind;
  }
}

/** A limit was met: the kernel says neither yes nor no. */
export class LimitError extends Error {}

/** An attempt of conversion spent its steps (conv.ts `unfold`): it is given up, and that is no verdict. */
export class GiveUp extends Error {}

export function fail(kind: ErrorKind, message: string): never {
  throw new KernelError(kind, message);
}

/** A broken invariant of the kernel itself. */
export function internal(message: string): never {
  throw new KernelError("Internal", message);
}

export function want(condition: boolean, kind: ErrorKind, message: string): void {
  if (!condition) fail(kind, message);
}

/** `xs[k]`, which must exist. */
export function at<T>(xs: readonly T[], k: number): T {
  const x = xs[k];
  if (x === undefined) internal(`index ${k} is out of range (${xs.length})`);
  return x;
}
