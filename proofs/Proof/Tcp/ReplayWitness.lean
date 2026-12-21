import Proof.Tcp.LaunchWitness
import Proof.Tcp.Prefix

/-! The application to a nonempty prefix and the first actual ACK.
The proof starts with empty log state. The last equality is the executable
LeanGuard replay with the coverage observer enabled. -/

namespace TcpHostWitness

open Aeneas Aeneas.Std Result RustTime TcpProof Host Runtime
open LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 900000

def lookup : core.ops.function.FnOnce Unit event.FlowId Admit.Acks :=
  ⟨fun _ _ => ok emptyIndex⟩

/-- All initial events are packet reservations. Other flows can follow
this event in any order compatible with the event table. -/
theorem bound_applies (cc : Bool) (rest : List event.Event)
    (order : Runtime.sorted (parent :: rest)) (size : (parent :: rest).length ≤ word) :
    ∃ trig cap left answer,
      scan stop none ((parent :: rest).map timestamp) = ok (some 0#u64) ∧
      validate.tcp.triggers lookup stop (some 0#u64) (gen cc) () = ok trig ∧
      validate.tcp.capacity (sender cc) (gen cc).next_emission stop trig = ok cap ∧
      validate.tcp.remaining (sender cc).total_bytes (sender cc).next_sequence (sender cc).mss_bytes
        = ok left ∧ validate.tcp.attempt_bound left trig = ok answer ∧
      (cap = .Ok () → (sender cc).timer_generation.val + 1 ≤ word) ∧
      (∀ b ∈ attemptAnswer (sender cc) (gen cc).next_emission answer,
        (sample cc).launch.data.length ≤ b.val) := by
  classical
  let table := fun k : event.EventKey =>
    (parent :: rest).find? (fun e => decide (e.key = k))
  let read : Runtime.Lookup Unit := ⟨fun _ k => ok (table k)⟩
  exact checked_prefix read () table (fun _ => rfl) lookup () stop 1000#u64 parent rest []
    order size (by simp) (by decide) [] (by simp) (by simp) .nil (by simp)
    (gen cc) (sender cc) emptyIndex true (initial_valid cc)
    (.scheduled rfl rfl (by cases cc <;> decide)) rfl rfl
    (by exact (by decide : 1 ≤ 3000000000 - 0 + 1)) (first_span cc)

def Replayed (cc : Bool) : Prop :=
  ∃ note g r stats,
    scalar.tcp.feedback false owner (arrival cc).key 0#u64 acknowledgement false (active cc) =
      ok (.Ok note,g) ∧ note.transition = some r ∧
    replayCanonicalRowsWithCoverage [observed r 1] {} =
      .ok (Guard.extend {} (observed r 1),stats)

theorem replay_applies (cc : Bool) : Replayed cc := by
  obtain ⟨a,t,n,call,_,step,_⟩ := feedback owner (arrival cc).key 0#u64 acknowledgement false
    (active cc) (running cc) rfl (running_valid cc) (by exact (by decide : 0 < word))
  rw [ordinary_mode] at call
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
