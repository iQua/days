import Proof.Round.Threads.Leader
import Proof.Round.Hpcc.Worker1

/-! # The coordinator of the run with HPCC

Lean evaluates `coordinate` for the replies of the two workers: two rounds, and the end. In each round the reply of worker 1 comes first. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live
open DispatchProof
open DispatchProof.Small DispatchProof.Accept
open RoundCase (lists v)
open ThreadCase (desk leads commands ceases leads_all seen bit₀ bit₁)

namespace DispatchProof.Accept.Hpcc.Whole

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

noncomputable def replies₂ : List ThreadCase.Reply := [.Finished report₁, .Finished report₀]
noncomputable def replies₁ : List ThreadCase.Reply := .Round reply₃ :: .Round reply₁ :: replies₂
noncomputable def replies₀ : List ThreadCase.Reply := .Round reply₂ :: .Round reply₀ :: replies₁
/-- All replies, in the order in which they come. -/
noncomputable abbrev replies : List ThreadCase.Reply := .Ready 0#usize (some 0#u64) :: .Ready 1#usize none :: replies₀

/-- The horizon of a round, for a least delay of 80 ns and the stop time 1499 ns. Worker 1 has no event. -/
theorem horizon (a : U64) (far : U128) (before : a.val < 1500) (is : far.val = min 1500 (a.val + 80)) :
    cpu.next_horizon (alloc.vec.Vec.deref ⟨lit [some a, none]⟩) (some 80#u64) 1500#u128 = ok (some (a, far)) := by
  obtain ⟨r, run, over, goes⟩ := HorizonProof.next_horizon_refines (alloc.vec.Vec.deref ⟨lit [some a, none]⟩) (some 80#u64) 1500#u128
  rw [run]
  rw [seen] at over goes
  cases r with
  | none => exact absurd (over.mp rfl a (by simp)) (by simpa using before)
  | some p =>
    obtain ⟨f, h⟩ := p
    obtain ⟨⟨mem, _⟩, hor⟩ := goes f h rfl
    have same : f = a := by simpa using mem
    subst same
    have : h = far := UScalar.eq_of_val_eq (by rw [hor, is]; simp [HorizonProof.horizonFrom]; omega)
    rw [this]

/-- No round starts at 2032 ns. -/
theorem no_horizon : cpu.next_horizon (alloc.vec.Vec.deref ⟨lit [some 2032#u64, none]⟩) (some 80#u64) 1500#u128 = ok none := by
  obtain ⟨r, run, over, _⟩ := HorizonProof.next_horizon_refines (alloc.vec.Vec.deref ⟨lit [some 2032#u64, none]⟩) (some 80#u64) 1500#u128
  rw [run, over.mpr]
  intro t mem
  rw [seen] at mem
  have : t = 2032#u64 := by simpa using mem
  rw [this]; decide

/-- The first worker of the set of both workers. -/
theorem bit₃ : (⟨BitVec.setWidth 32 (BitVec.ctz 3#64)⟩ : U32) = 0#u32 := by
  have : BitVec.setWidth 32 (BitVec.ctz 3#64) = 0#32 := by decide +kernel
  rw [this]; rfl

value led₀ := cpu.rounds.take_replies desk leads ⟨replies, [], []⟩ by runs [desk, leads]
value beat₀ := cpu.rounds.command_round desk led₀.2.1 led₀.2.2 0#u64 80#u64 by runs [desk, bit₀, bit₁, bit₃, led₀, replies₀, reply₀, reply₂]
value beat₁ := cpu.rounds.command_round desk beat₀.2.1 beat₀.2.2 1016#u64 1096#u64 by runs [desk, bit₀, bit₁, bit₃, beat₀, replies₁, reply₁, reply₃]
value done₀ := cpu.rounds.command_all desk beat₁.2.1 beat₁.2.2 none by runs [desk, beat₁]
value done₁ := cpu.rounds.take_replies desk done₀.2.1 done₀.2.2 by runs [desk, done₀, replies₂, report₀, report₁]

/-- **The coordinator runs**: it makes two rounds. -/
theorem runs₂ : cpu.rounds.coordinate desk leads ⟨replies, [], []⟩ (some 80#u64) 1500#u128 = ok (.Ok (), done₁.2.1, done₁.2.2) :=
  leads_all led₀_eq (commands (horizon 0#u64 80#u128 (by decide) rfl) (by rfl) beat₀_eq (commands (horizon 1016#u64 1096#u128 (by decide) rfl) (by rfl) beat₁_eq (ceases no_horizon))) done₀_eq done₁_eq

end DispatchProof.Accept.Hpcc.Whole
