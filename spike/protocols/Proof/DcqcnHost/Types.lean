module
public import Proof.DcqcnHost.RawTypes
@[expose] public section

/-- core/src/num/error.rs:9 wraps a single IntErrorKind. Aeneas normally
    uses Unit here, but its extracted TryFrom body constructs PosOverflow.
    Use the actual field type in the generated namespace to retain the error. -/
abbrev RustDcqcnHost.core.num.error.TryFromIntError := RustDcqcnHost.core.num.error.IntErrorKind
