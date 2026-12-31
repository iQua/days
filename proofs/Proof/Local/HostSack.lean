import Proof.Local.HostLedger
import Proof.Local.SwitchArrival
import Proof.Dispatch.OnSpec.SackStep

/-! # TCP with SACK at a host

A SACK sender keeps a scoreboard, and its host keeps the blocks of the acknowledgments that arrive or leave. Both engines
read the same host, so a step of a sender or of a receiver gives both the same result. The packets of a step belong to the
flow of the sender. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-- Each packet belongs to a flow that starts at `n`. -/
def Planned (n : Node) (o : State × State) (ps : List Packet) : Prop := ∀ p ∈ ps, owns o.1.image n p.flow = true

theorem attempts_own {src out gen tcp next ps y} (run : scalar.sack.attempts src out gen tcp next = ok (.Ok ps, y)) : Flowed src.flow ps.val := fun p mem => by
  have A := OnSpec.Sack.attempts_spec run
  obtain ⟨i, long, here⟩ := List.getElem_of_mem mem
  obtain ⟨q, at', c⟩ := A.packet i _ (List.getElem?_eq_getElem (A.length ▸ long))
  rw [List.getElem?_eq_getElem long] at at'
  cases at'
  exact here ▸ c.2.1

/-- A step of a SACK sender leaves the queue of its host as it was, and its packets belong to the flow of the sender. -/
theorem sack_step_own {src} {host host' : image.HostState} {position input step} (run : scalar.sack.step src host position input = ok (.Ok step, host')) :
    host'.queue = host.queue ∧ Flowed src.flow step.plan.packets.val := by
  have both : Agree (Step fun a _ x _ => x.queue = host.queue ∧ Flowed src.flow a.plan.packets.val)
      (scalar.sack.step src host position input) (scalar.sack.step src host position input) := by
    unfold scalar.sack.step
    walk <;> exact attempts_own ‹_›
  exact both _ _ run run _ _ rfl rfl

@[agree] theorem sack_host_agree (T : Twin n A o g l) : Agree (Both Eq) (scalar.sack.TransitionState.sack_host g n) (scalar.sack.TransitionState.sack_host l n) := by
  unfold scalar.sack.TransitionState.sack_host
  walk

@[agree] theorem sack_endpoint_agree {flow sender} (T : Twin n A o g l) :
    Agree (Both Eq) (scalar.sack.TransitionState.sack_endpoint g n flow sender) (scalar.sack.TransitionState.sack_endpoint l n flow sender) := by
  unfold scalar.sack.TransitionState.sack_endpoint
  walk

@[agree] theorem source_position_agree {flow} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ (∀ p, a = some p → owns o.1.image n flow = true) ∧ Twin n A o x y ∧ x.packets = g.packets ∧ y.packets = l.packets)
      (scalar.TransitionState.source_position g n flow) (scalar.TransitionState.source_position l n flow) := by
  unfold scalar.TransitionState.source_position
  walk
  · subst_vars; exact owned T ‹_› ‹_›
  · listed

theorem named {α E : Type} {r : Option α} {e : E} {a : α} (run : core.option.Option.ok_or r e = ok (.Ok a)) : r = some a := by
  cases r <;> cases same run; rfl

@[agree] theorem sack_step_agree {flow now input} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Planned n o (alloc.vec.Vec.deref a.plan.packets).val ∧ Twin n A o x y)
      (scalar.sack.TransitionState.sack_step g n flow now input) (scalar.sack.TransitionState.sack_step l n flow now input) := by
  unfold scalar.sack.TransitionState.sack_step
  walk
  · have own := ‹∀ p, _ = some p → owns _ _ _ = true›
    have s := sack_step_own ‹scalar.sack.step _ _ _ _ = _›
    exact fun q mem => s.2 q (by simpa using mem) ▸ own _ (named ‹core.option.Option.ok_or _ _ = ok (.Ok _)›)
  · exact (sack_step_own ‹scalar.sack.step _ _ _ _ = _›).1

/-- Who does not wait at a host does not wait there after the host is stored with the same queue. -/
theorem kept_out {s s' : image.HostState} {i i' : stage_index.HostStageSlot} {b : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore} {y : State} {q : Nat}
    (F : HostArm.Entered l.hosts 0#usize s i b) (out : q ∉ waiting l) (put : y.hosts = b (some (s', i'))) (line : s'.queue = s.queue) : q ∉ waiting y := by
  rw [waiting_entered F] at out
  unfold waiting
  rw [put, show seats _ 0 = _ from (seat_stored F _ _ 0).trans (ite_eq_left rfl)]
  show q ∉ s'.queue.contents.map (·.val)
  rw [line]; exact out

@[agree] theorem put_sack_agree {id row} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Twin n A o x y ∧ ∀ q, q ∉ waiting l → q ∉ waiting y) (scalar.sack.TransitionState.put_sack g n id row) (scalar.sack.TransitionState.put_sack l n id row) := by
  unfold scalar.sack.TransitionState.put_sack scalar.sack.TransitionState.live_sack image.HostState.falcon_mut
  walk <;> try first | exact kept_out (by assumption) (by assumption) rfl (by rfl) | exact ‹_ ∉ waiting _›
  refine .put (u := ?_) (c := ?_) (i := ?_) (u' := ?_) ?_ ?_ ?_
  pick_goal 6; assumption
  pick_goal 2; rfl
  exact still_waits rfl (by simp only [*]; rfl)

@[agree] theorem attach_sack_agree {ack : Packet} {blocks} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => (Twin n A o x.1 y.1 ∧ ∀ q, q ∉ waiting l → q ∉ waiting y.1) ∧ x.2 = y.2) (scalar.sack.TransitionState.attach_sack g n ack blocks) (scalar.sack.TransitionState.attach_sack l n ack blocks) := by
  unfold scalar.sack.TransitionState.attach_sack
  walk
  exact ‹∀ q, q ∉ waiting _ → q ∉ waiting _› _ ‹_›

@[agree] theorem sack_receive_agree {p : Packet} {h} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ ∀ q, q ∉ waiting l → q ∉ waiting y) (scalar.sack.TransitionState.sack_receive g n p h) (scalar.sack.TransitionState.sack_receive l n p h) := by
  unfold scalar.sack.TransitionState.sack_receive
  walk
  · listed
  · exact kept_out (by assumption) ‹_› rfl (by rfl)

end LocalProof
