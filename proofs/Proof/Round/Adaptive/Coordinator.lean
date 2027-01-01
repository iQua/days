import Proof.Round.Adaptive.Worker
import Proof.Round.End.CaseLead

/-! # Coordinator of the adaptive run

The first round starts at zero and ends at 101 ns. The next pending
event is at 150 ns, so the inclusive stop caps the second horizon at
201 ns. The completion at 250 ns cannot start another round. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof RoundProof
open DispatchProof.Small DispatchProof.Accept
open DispatchProof.Accept.Reno.Whole (v desk leads deref_is)
open ThreadCase (bit₀)
open scoped ThreadCase

namespace DispatchProof.Accept.Adaptive.Whole

attribute [local congr] lazy
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def reply₀ : cpu.rounds.RoundReply := ⟨0#u32, 1#u32, 0#u64, some 150#u64, .Inline 1#u64, 5#u64⟩
def reply₁ : cpu.rounds.RoundReply := ⟨0#u32, 1#u32, 1#u64, some 250#u64, .Inline 1#u64, 5#u64⟩
theorem told_rounds : took₄.2.2.said = [reply₀, reply₁] := rfl

noncomputable def report₀ : cpu.rounds.Report (cpu.CpuLp L L) :=
  ⟨0#usize, took₄.2.1.lps, ⟨2#u64, 10#u64, 4#u64, 5#u64, 1#u64, 12#u64, 0#u64, 2#u64, 2#u64, 2#u64, 0#u64, 0#u64⟩⟩
theorem told_last : report₀ = ⟨0#usize, took₄.2.1.lps,
    { took₄.2.1.counters with envelopes := took₄.2.1.outgoing.envelopes }⟩ := rfl

noncomputable def replies : List ThreadCase.Reply :=
  [.Ready 0#usize (some 0#u64), .Round reply₀, .Round reply₁, .Finished report₀]

value led₀ := cpu.rounds.take_replies desk leads ⟨replies, [], []⟩ by
  runs [desk, ThreadCase.desk, leads, ThreadCase.leads, replies]
value beat₀ := cpu.rounds.command_round desk led₀.2.1 led₀.2.2 0#u64 101#u64 by
  runs [desk, ThreadCase.desk, bit₀, led₀, reply₀]
value beat₁ := cpu.rounds.command_round desk beat₀.2.1 beat₀.2.2 150#u64 201#u64 by
  runs [desk, ThreadCase.desk, bit₀, beat₀, reply₁]
value done₀ := cpu.rounds.command_all desk beat₁.2.1 beat₁.2.2 none by
  runs [desk, ThreadCase.desk, beat₁]
value done₁ := cpu.rounds.take_replies desk done₀.2.1 done₀.2.2 by
  runs [desk, ThreadCase.desk, done₀, report₀]

theorem horizon (t : U64) (h : U128) (before : t.val < 201)
    (bound : HorizonProof.horizonFrom t.val (some 101#u64) 201 = h.val) :
    cpu.next_horizon (lit [some t]) (some 101#u64) 201#u128 = ok (some (t, h)) := by
  obtain ⟨r, run, none', some'⟩ := HorizonProof.next_horizon_refines (lit [some t]) (some 101#u64) 201#u128
  rw [lit_val _ rfl] at none' some'
  cases r with
  | none => exact absurd (none'.mp rfl t (List.mem_singleton.mpr rfl)) (Nat.not_le.mpr before)
  | some result =>
    obtain ⟨first, limit⟩ := result
    obtain ⟨least, is⟩ := some' first limit rfl
    have equal : first = t := by simpa using least.1
    subst first
    rw [run]
    exact congrArg (fun z => ok (some (t, z))) (UScalar.eq_of_val_eq (is.trans bound))

theorem no_horizon : cpu.next_horizon (lit [some 250#u64]) (some 101#u64) 201#u128 = ok none := by
  obtain ⟨r, run, none', _⟩ := HorizonProof.next_horizon_refines (lit [some 250#u64]) (some 101#u64) 201#u128
  rw [lit_val _ rfl] at none'
  rw [run, none'.mpr fun t mem => by rw [Option.some.inj (List.mem_singleton.mp mem)]; decide]

theorem leads_run : cpu.rounds.coordinate desk leads ⟨replies, [], []⟩ (some 101#u64) 201#u128 =
    ok (.Ok (), done₁.2.1, done₁.2.2) :=
  ThreadCase.leads_all led₀_eq
    (ThreadCase.commands ((congrArg (cpu.next_horizon · _ _) (deref_is _)).trans (horizon 0#u64 101#u128 (by decide) (by decide))) rfl beat₀_eq
      (ThreadCase.commands ((congrArg (cpu.next_horizon · _ _) (deref_is _)).trans (horizon 150#u64 201#u128 (by decide) (by decide))) rfl beat₁_eq
        (ThreadCase.ceases ((congrArg (cpu.next_horizon · _ _) (deref_is _)).trans no_horizon))))
    done₀_eq done₁_eq

end DispatchProof.Accept.Adaptive.Whole
