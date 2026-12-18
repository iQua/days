module
public import Proof.Round.RawTypes
@[expose] public section

/-- The generated conversion returns the field of Rust's one-field error
    struct. Keep the field type in this namespace, as in the DCQCN proof. -/
abbrev RustRound.core.num.error.TryFromIntError := RustRound.core.num.error.IntErrorKind
