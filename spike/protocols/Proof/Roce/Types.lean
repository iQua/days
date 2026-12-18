module
public import Proof.Roce.RawTypes
@[expose] public section

/-- core/src/num/error.rs:9 wraps a single IntErrorKind. Aeneas normally
    uses Unit here, but its extracted TryFrom body constructs PosOverflow.
    Use the actual field type in the generated namespace to retain the error. -/
abbrev RustRoce.core.num.error.TryFromIntError := RustRoce.core.num.error.IntErrorKind
