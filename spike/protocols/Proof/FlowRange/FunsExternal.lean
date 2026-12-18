module
public import Proof.FlowRange.Types
@[expose] public section

open Aeneas Aeneas.Std Result RustFlowRange

/- Unused fields of the generic dictionaries. All unavailable operations
   explicitly fail. The u32 path needs only random, sample and next_u32. -/

@[trait_default]
def distr.distribution.Distribution.sample_iter.default
    {D T R : Type} (_ : distr.distribution.Distribution D T) (_ : rand_core.Rng R)
    (_ : D) (_ : R) : Result (distr.distribution.Iter D R T) := fail .undef

@[trait_default]
def distr.distribution.Distribution.map.default
    {D T F S : Type} (_ : distr.distribution.Distribution D T)
    (_ : core.ops.function.Fn F T S) (_ : D) (_ : F) :
    Result (distr.distribution.Map D F T S) := fail .undef

@[trait_default]
def rng.RngExt.fill.default {R : Type} {T : Type} (_ : rng.RngExt R) (_ : rng.Fill T)
    (_ : R) (_ : Slice T) : Result (R × Slice T) := fail .undef

@[trait_default]
def rng.RngExt.sample_iter.default {R : Type} {T D : Type} (_ : rng.RngExt R)
    (_ : distr.distribution.Distribution D T) (_ : R) (_ : D) :
    Result (distr.distribution.Iter D R T) := fail .undef

@[trait_default]
def rng.RngExt.sample.default {R : Type} {T D : Type} (_ : rng.RngExt R)
    (_ : distr.distribution.Distribution D T) (_ : R) (_ : D) :
    Result (T × R) := fail .undef

@[trait_default]
def rng.RngExt.random_ratio.default {R : Type} (_ : rng.RngExt R)
    (_ : R) (_ _ : U32) : Result (Bool × R) := fail .undef

@[trait_default]
def rng.RngExt.random_bool.default {R : Type} (_ : rng.RngExt R)
    (_ : R) (_ : F64) : Result (Bool × R) := fail .undef

@[trait_default]
def rng.RngExt.random_range.default {R : Type} {T B S : Type} (_ : rng.RngExt R)
    (_ : distr.uniform.SampleUniform T S) (_ : distr.uniform.SampleRange B T)
    (_ : R) (_ : B) : Result (T × R) := fail .undef

@[trait_default]
def rng.RngExt.random_iter.default {R : Type} {T : Type} (_ : rng.RngExt R)
    (_ : distr.distribution.Distribution distr.StandardUniform T) (_ : R) :
    Result (distr.distribution.Iter distr.StandardUniform R T) := fail .undef
