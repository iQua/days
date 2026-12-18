module
public import Proof.Time.RawTypes
@[expose] public section

/-- The generated conversion returns the field of Rust's one-field error
    struct. Keep the field type in this namespace, as in the DCQCN proof. -/
abbrev RustTime.core.num.error.TryFromIntError := RustTime.core.num.error.IntErrorKind
