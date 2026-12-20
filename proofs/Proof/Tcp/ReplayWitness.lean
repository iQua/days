import Proof.Tcp.LaunchWitness

/-! The application to a nonempty prefix and the first actual ACK.
The proof starts with empty log state. The last equality is the executable
LeanGuard replay with the coverage observer enabled. -/

namespace TcpHostWitness

open Aeneas Aeneas.Std Result RustTime TcpProof Host Runtime
open LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 900000

def lookup : core.ops.function.FnOnce Unit event.FlowId Admit.Acks :=
  ⟨fun _ _ => ok emptyIndex⟩

theorem bound_applies (cc : Bool) :
    ∃ trig cap left answer,
      validate.tcp.triggers lookup stop (some 0#u64) (gen cc) () = ok trig ∧
      validate.tcp.capacity (sender cc) (gen cc).next_emission stop trig = ok cap ∧
      validate.tcp.remaining (sender cc).total_bytes (sender cc).next_sequence (sender cc).mss_bytes
        = ok left ∧ validate.tcp.attempt_bound left trig = ok answer ∧
      (cap = .Ok () → (sender cc).timer_generation.val + 1 ≤ word) ∧
      (∀ b ∈ attemptAnswer (sender cc) (gen cc).next_emission answer,
        (sample cc).launch.data.length ≤ b.val) := by
  exact Runtime.checked lookup () (gen cc) (sender cc) emptyIndex stop (some 0#u64) [] true _ _ _
    ⟨fun h => (by cases h),fun _ => rfl,fun _ no => by cases no⟩ (initial_valid cc)
    rfl rfl .nil (by simp [Admit.Within,stop]) (one_tick cc)

def Replayed (cc : Bool) : Prop :=
  ∃ note g r stats,
    scalar.tcp.feedback owner (arrival cc).key 0#u64 acknowledgement false (active cc) =
      ok (.Ok note,g) ∧ note.transition = some r ∧
    replayCanonicalRowsWithCoverage [observed r 1] {} =
      .ok (Guard.extend {} (observed r 1),stats)

theorem replay_applies (cc : Bool) : Replayed cc := by
  obtain ⟨a,t,n,call,_,step,_⟩ := feedback owner (arrival cc).key 0#u64 acknowledgement false
    (active cc) (running cc) rfl (running_valid cc) (by exact (by decide : 0 < word))
  let note := report owner (arrival cc).key 0#u64 (running cc) t a false false
  have progresses : (onAck (running cc) acknowledgement (arrival cc).key.time_ns).isSome = true := by
    cases cc <;> rfl
  have row := step.row
  rw [← row,Option.isSome_map] at progresses
  obtain ⟨i,eq⟩ := Option.isSome_iff_exists.mp progresses
  let r := entry owner (arrival cc).key 0#u64 (running cc) t i
  have logged : note.transition = some r := by simp only [note,report,eq,Option.map_some,r]
  have recd := feedback_recorded (running_valid cc) step r logged 1
    (by exact (by decide : 0 < 12726)) rfl
  have trace : Log.Trace (fun _ => none) none [(r,1)] (Log.save (fun _ => none) r) :=
    .cons recd (by
      change controlOf (running cc).control =
        Log.start (Guard.algorithm (controlOf (running cc).control)) t.mss_bytes.val
      rw [step.frame.mss]
      cases cc <;> rfl) (by simp) (.nil _ _)
  obtain ⟨⟨stats,run⟩,_⟩ := Log.fresh_replay trace {}
  exact ⟨note,_,r,stats,call,logged,run⟩

def Realized (cases : List Capture) : Prop :=
  cases = [sample false,sample true] ∧ ∀ cc, Replayed cc ∧
    Run stop (gen cc).next_emission [] (point (sender cc) true) (some 0#u64)
      (finish 0 (firstSend cc) true false) (sample cc).launch.data.length 1

theorem applies : Realized [reno,cubic] := ⟨rfl,fun cc => ⟨replay_applies cc,one_tick cc⟩⟩

end TcpHostWitness
