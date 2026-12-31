import Proof.Dispatch.Sizes
import Proof.Bbr.Host

/-! # BBR never changes the segment size of its flow

`Flow` goes through the functions of `executor/src/bbr.rs` as a value, and only its window and its recovery flag change. Each theorem reads
a successful call and needs no other premise. -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open Sizes (Holds)

variable {self self' : bbr.Bbr} {flow flow' : bbr.Flow} {sample sample' : bbr.Sample} {now found first last index : U64}
  {ps ps' : bbr.packets.Packets} {again : Bool}

theorem restored (run : bbr.Bbr.restore_cwnd self flow = ok flow') : flow'.smss = flow.smss := by
  have all : Holds (bbr.Bbr.restore_cwnd self flow) fun r => r.smss = flow.smss := by
    unfold bbr.Bbr.restore_cwnd; unwind; rfl
  exact all _ run

theorem bounded (run : bbr.Bbr.bound_cwnd_for_model self flow = ok flow') : flow'.smss = flow.smss := by
  have all : Holds (bbr.Bbr.bound_cwnd_for_model self flow) fun r => r.smss = flow.smss := by
    unfold bbr.Bbr.bound_cwnd_for_model
    refine Sizes.Holds.bind fun x run => ?_
    have same : x.1 = flow := by
      split at run <;> first
        | (cases Completion.same run; rfl)
        | (obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run; rfl)
    unwind
    exact (congrArg bbr.Flow.smss same :)
  exact all _ run

theorem windowed (run : bbr.Bbr.set_cwnd self flow sample = ok flow') : flow'.smss = flow.smss := by
  have all : Holds (bbr.Bbr.set_cwnd self flow sample) fun r => r.smss = flow.smss := by
    unfold bbr.Bbr.set_cwnd
    refine Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ =>
      Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.pair (Sizes.Holds.bind fun _ _ => ?_)
    intro r run
    have same := bounded run
    exact same
  exact all _ run

theorem probed (run : bbr.Bbr.check_probe_rtt_done self flow now = ok (self', flow')) : flow'.smss = flow.smss := by
  have all : Holds (bbr.Bbr.check_probe_rtt_done self flow now) fun r => r.2.smss = flow.smss := by
    unfold bbr.Bbr.check_probe_rtt_done
    unwind
    all_goals first | rfl | exact restored ‹_›
  exact all _ run

theorem handled (run : bbr.Bbr.handle_probe_rtt self flow now = ok (self', flow')) : flow'.smss = flow.smss := by
  have all : Holds (bbr.Bbr.handle_probe_rtt self flow now) fun r => r.2.smss = flow.smss := by
    unfold bbr.Bbr.handle_probe_rtt
    unwind
    all_goals first | rfl | exact fun _ run => probed run
  exact all _ run

theorem checked (run : bbr.Bbr.check_probe_rtt self flow sample now = ok (self', flow')) : flow'.smss = flow.smss := by
  have all : Holds (bbr.Bbr.check_probe_rtt self flow sample now) fun r => r.2.smss = flow.smss := by
    unfold bbr.Bbr.check_probe_rtt
    refine Sizes.Holds.bind fun _ _ => Sizes.Holds.pair (Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.pair
      (Sizes.Holds.bind fun x run => Sizes.Holds.pair ?_))
    have same : x.2.smss = flow.smss := by
      split at run
      · exact handled run
      · cases Completion.same run; rfl
    unwind
    all_goals exact same
  exact all _ run

theorem restarted (run : bbr.Bbr.handle_restart_from_idle self flow now = ok (self', flow')) : flow'.smss = flow.smss := by
  have all : Holds (bbr.Bbr.handle_restart_from_idle self flow now) fun r => r.2.smss = flow.smss := by
    unfold bbr.Bbr.handle_restart_from_idle
    unwind
    all_goals first | rfl | exact fun _ run => probed run
  exact all _ run

theorem timed_out (run : bbr.Bbr.on_timeout self flow ps first last now = ok (self', flow', ps')) : flow'.smss = flow.smss := by
  have all : Holds (bbr.Bbr.on_timeout self flow ps first last now) fun r => r.2.1.smss = flow.smss := by
    unfold bbr.Bbr.on_timeout; unwind; rfl
  exact all _ run

theorem sent (run : bbr.Bbr.send self flow ps first index again now = ok (self', flow', ps')) : flow'.smss = flow.smss := by
  unfold bbr.Bbr.send at run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨⟨s1, f1⟩, restart, run⟩ := Completion.bound run
  have all : ∀ {m : Result (bbr.Bbr × bbr.Flow × bbr.packets.Packets)}, m = ok (self', flow', ps') → Holds m (fun r => r.2.1 = f1) → flow' = f1 :=
    fun eq h => h _ eq
  rw [all run (by unwind; all_goals rfl)]
  exact restarted restart

theorem noted {row row' : sack.bbr.BbrSender} (run : sack.bbr.note_sent row flow index again now = ok (row', flow')) :
    flow'.smss = flow.smss ∧ row' = { row with state := row'.state, «end» := row'.end, packets := row'.packets } := by
  unfold sack.bbr.note_sent at run
  obtain ⟨⟨_, _, _⟩, send, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  cases Completion.same run
  exact ⟨sent send, rfl⟩

theorem updated (run : bbr.Bbr.update_on_ack self flow sample found now = ok (self', flow', sample')) : flow'.smss = flow.smss := by
  unfold bbr.Bbr.update_on_ack at run
  obtain ⟨⟨s1, x1⟩, _, run⟩ := Completion.bound run
  obtain ⟨⟨s2, f1⟩, model, run⟩ := Completion.bound run
  have first' : f1.smss = flow.smss := by
    unfold bbr.Bbr.update_model_and_state at model
    obtain ⟨_, _, model⟩ := Completion.bound model
    obtain ⟨_, _, model⟩ := Completion.bound model
    obtain ⟨_, _, model⟩ := Completion.bound model
    obtain ⟨_, _, model⟩ := Completion.bound model
    obtain ⟨_, _, model⟩ := Completion.bound model
    obtain ⟨_, _, model⟩ := Completion.bound model
    obtain ⟨_, _, model⟩ := Completion.bound model
    obtain ⟨_, _, model⟩ := Completion.bound model
    obtain ⟨⟨_, _⟩, probe, model⟩ := Completion.bound model
    obtain ⟨_, _, model⟩ := Completion.bound model
    obtain ⟨_, _, model⟩ := Completion.bound model
    cases Completion.same model
    exact checked probe
  obtain ⟨⟨s3, f2, x2⟩, pick, run⟩ := Completion.bound run
  have second : f2 = f1 := by
    split at pick
    · obtain ⟨⟨_, _⟩, inner, pick⟩ := Completion.bound pick
      cases Completion.same pick
      split at inner
      · obtain ⟨_, _, inner⟩ := Completion.bound inner; cases Completion.same inner; rfl
      · cases Completion.same inner; rfl
    · cases Completion.same pick; rfl
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨f3, window, run⟩ := Completion.bound run
  cases Completion.same run
  exact (windowed window).trans ((congrArg bbr.Flow.smss second).trans first')

end DispatchProof.BbrCall
