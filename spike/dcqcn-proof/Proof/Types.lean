module
public import Proof.RawTypes
@[expose] public section

/-- core/src/num/error.rs:9 wraps a single IntErrorKind. Aeneas normally
    uses Unit here, but its extracted TryFrom body constructs PosOverflow.
    Use the actual field type in the generated namespace to retain the error. -/
abbrev dcqcn.core.num.error.TryFromIntError := dcqcn.core.num.error.IntErrorKind
