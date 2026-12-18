module
public import Proof.Time.RawTypes
@[expose] public section

/-- The pinned core/src/num/error.rs:9 wraps one IntErrorKind. Aeneas
    returns that field directly in the generated conversion. -/
abbrev RustTime.core.num.error.TryFromIntError := RustTime.core.num.error.IntErrorKind
