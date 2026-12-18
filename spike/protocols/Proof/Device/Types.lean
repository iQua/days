module
public import Proof.Device.RawTypes
@[expose] public section

/-- The generated conversion returns the field of Rust's one-field error
    struct. Keep the field type in this namespace, as in the DCQCN proof. -/
abbrev RustDevice.core.num.error.TryFromIntError := RustDevice.core.num.error.IntErrorKind
