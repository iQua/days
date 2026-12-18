module
public import Proof.Scheduler.RawTypes
@[expose] public section

/-- The generated conversion returns the field of Rust's one-field error
    struct. Keep the field type in this namespace, as in the DCQCN proof. -/
abbrev RustScheduler.core.num.error.TryFromIntError := RustScheduler.core.num.error.IntErrorKind
