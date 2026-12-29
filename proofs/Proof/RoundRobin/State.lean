import Proof.RoundRobin.Words

/-! Bindings for both scheduler variants. The choice of WFQ storage
is universally quantified. No operation on it enters an RR step. -/

namespace RoundProof

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open RustTime.model

def wrap (Fair : Type) (kind : RoundSpec.Kind) (q d : Vec U64) (u : U64) : SchedulerKind Fair :=
  match kind with
  | .drr => .DeficitRoundRobin ⟨q, d, u⟩
  | .wrr => .WeightedRoundRobin ⟨q, d, u⟩

def profile (kind : RoundSpec.Kind) (q d : Vec U64) (u : U64) : RoundSpec.State :=
  ⟨kind, values q, u.val, values d⟩

def Shape (q d : Vec U64) (u : U64) : Prop := Drr.WellFormed (values q) (values d) u.val

def drrState (s : DrrSchedulerState) : RoundSpec.State :=
  profile .drr s.quanta_bytes s.deficits_bytes s.current_class

def wrrState (s : WrrSchedulerState) : RoundSpec.State :=
  profile .wrr s.weights s.packets_sent_in_round s.current_class

private theorem zeros (q : Vec U64) :
    ∃ d, alloc.vec.from_elem_global core.clone.CloneU64 0#u64 q.len = ok d ∧
      values d = List.replicate (values q).length 0 := by
  obtain ⟨d, run, rows, _⟩ := Protocols.success
    (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 q.len rfl)
  refine ⟨d, run, ?_⟩
  rw [length_eq, values, rows, List.map_replicate]
  rfl

theorem drr_fresh (q : Vec U64) :
    ∃ s, DrrSchedulerState.new q = ok s ∧ drrState s = RoundSpec.fresh .drr (values q) := by
  obtain ⟨d, run, eq⟩ := zeros q
  let n := UScalar.cast .U64 q.len
  have last : (core.num.U64.saturating_sub n 1#u64).val = n.val - 1 := by
    have bound := U64.le_max n
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
      Nat.zero_max, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨q, d, core.num.U64.saturating_sub n 1#u64⟩, ?_, ?_⟩
  · simp only [DrrSchedulerState.new, run, bind_ok, lift, n]
  · simp only [drrState, profile, eq, RoundSpec.fresh, last, length_eq, n, widen]

theorem wrr_fresh (q : Vec U64) :
    ∃ s, WrrSchedulerState.new q = ok s ∧ wrrState s = RoundSpec.fresh .wrr (values q) := by
  obtain ⟨d, run, eq⟩ := zeros q
  refine ⟨⟨q, d, 0#u64⟩, ?_, ?_⟩
  · simp only [WrrSchedulerState.new, run, bind_ok]
  · simp only [wrrState, profile, eq, RoundSpec.fresh]; rfl

end RoundProof
