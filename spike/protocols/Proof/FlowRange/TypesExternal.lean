module
public import Aeneas
@[expose] public section

/-- Unused result type of Distribution::map. -/
abbrev distr.distribution.Map (_ _ _ _ : Type) := Unit

/-- The unused iterator result has one distribution and one generator.
    Keep the generator in Type, as required by Distribution.sample. -/
abbrev distr.distribution.Iter (D R : Type) (_ : Type) := D × R

/-- Only occurs in the unused random_bool field. -/
abbrev F64 := Float
