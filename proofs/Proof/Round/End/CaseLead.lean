import Proof.Round.End.CaseRun

/-! # The coordinator of the Reno case, and the placement

Lean evaluates `coordinate` for the three replies of the one worker: one round, because the next event is at 1000 ns and the run stops at 499 ns. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start RoundProof
open DispatchProof.Small DispatchProof.Accept
open LocalCase (run_bind)
open ThreadCase (Wire Desk copy₁ copy₂ copy₃ far bit₀)
open scoped ThreadCase

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

/-- What the worker told the coordinator, and what it returned at the end. -/
def reply₀ : cpu.rounds.RoundReply := ⟨0#u32, 1#u32, 0#u64, some 1000#u64, .Inline 1#u64, 2#u64⟩
theorem told_round : took₂.2.2.said = [reply₀] := rfl
noncomputable def report₀ : cpu.rounds.Report (cpu.CpuLp L L) := ⟨0#usize, took₂.2.1.lps, ⟨1#u64, 2#u64, 1#u64, 2#u64, 0#u64, 5#u64, 0#u64, 1#u64, 1#u64, 1#u64, 0#u64, 0#u64⟩⟩
theorem told_last : report₀ = ⟨0#usize, took₂.2.1.lps, { took₂.2.1.counters with envelopes := took₂.2.1.outgoing.envelopes }⟩ := rfl
noncomputable def replies : List ThreadCase.Reply := [.Ready 0#usize (some 0#u64), .Round reply₀, .Finished report₀]

/-- The coordinator before the first reply. -/
def leads : cpu.rounds.Coordinator (cpu.CpuLp L L) := { ThreadCase.leads with least_ns := v [none], batches := v [0#u64], replied := v [false] }

abbrev desk := ThreadCase.desk
value led₀ := cpu.rounds.take_replies desk leads ⟨replies, [], []⟩ by runs [desk, ThreadCase.desk, leads, ThreadCase.leads, replies]
value beat₀ := cpu.rounds.command_round desk led₀.2.1 led₀.2.2 0#u64 1#u64 by runs [desk, ThreadCase.desk, bit₀, led₀, reply₀]
value done₀ := cpu.rounds.command_all desk beat₀.2.1 beat₀.2.2 none by runs [desk, ThreadCase.desk, beat₀]
value done₁ := cpu.rounds.take_replies desk done₀.2.1 done₀.2.2 by runs [desk, ThreadCase.desk, done₀, report₀]

/-- **The coordinator runs**: it makes one round. -/
theorem deref_is {A : Type} (s : Slice A) : alloc.vec.Vec.deref ⟨s⟩ = s := Slice.ext _ _ (Slice.from_val _ _)
theorem leads_run : cpu.rounds.coordinate desk leads ⟨replies, [], []⟩ (some 1#u64) 500#u128 = ok (.Ok (), done₁.2.1, done₁.2.2) :=
  ThreadCase.leads_all led₀_eq (ThreadCase.commands ((congrArg (cpu.next_horizon · _ _) (deref_is _)).trans first_horizon) (by rfl) beat₀_eq (ThreadCase.ceases ((congrArg (cpu.next_horizon · _ _) (deref_is _)).trans no_horizon))) done₀_eq done₁_eq

end DispatchProof.Accept.Reno.Whole
