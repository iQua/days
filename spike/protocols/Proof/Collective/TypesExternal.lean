module
public import Aeneas
@[expose] public section

/-- The issue ordinal's inner type in rust-src core/src/num/niche_types.rs:120.
    The owner and chunk computations never read the ordinal. -/
abbrev RustCollective.core.num.niche_types.NonZeroU32Inner :=
  { x : Aeneas.Std.U32 // x.val ≠ 0 }
