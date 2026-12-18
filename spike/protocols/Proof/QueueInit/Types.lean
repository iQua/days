module
public import Proof.QueueInit.RawTypes
@[expose] public section

/-- The generated conversion returns the field of Rust's one-field error
    struct. Keep the field type in this namespace, as in the DCQCN proof. -/
abbrev RustQueueInit.core.num.error.TryFromIntError := RustQueueInit.core.num.error.IntErrorKind
