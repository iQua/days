import Proof.Dispatch.FalconWindowLoss
import Proof.Dispatch.FalconWindowReply
import Proof.Dispatch.FalconFeedback

/-! # The last Falcon reply leaves no live deadline -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

open HostArm (FalconCovered Finishes)

variable {s s' : falcon.FalconSender} {reply : falcon.FalconReply} {table : swift.SwiftScaleTable}
  {out : falcon.FalconReplyOutcome} {spray : Bool} {now : U64}

theorem Bounded.finished (h : Bounded s k) (done : FalconCovered s) : falcon.due_ns s = ok none := by
  have end' : s.window.next.val ≤ s.window.base.val := h.sent.trans done
  have quiet : falcon.probe_due_ns s = ok none := by
    have no : ¬s.window.base < s.window.next := Nat.not_lt_of_ge end'
    cases recovery : s.config.recovery <;> simp [falcon.probe_due_ns, recovery, no]
  obtain ⟨v, b, ps, e, inv⟩ := h.window
  rw [e.next, inv.nextEq, e.base, inv.baseEq] at end'
  obtain ⟨n, raw, first⟩ := success (earliest_departure_spec inv)
  have stopped : n = NOT_IN_FLIGHT := by
    rcases (first 0 (by omega)).2 with eq | ⟨_, _, lt, _⟩
    · exact UScalar.eq_of_val_eq (eq.trans not_in_flight_val.symm)
    · omega
  rw [← e.earliest, stopped] at raw
  unfold falcon.due_ns
  split
  · rfl
  simp [raw, uncurry, quiet]

theorem Bounded.extended (h : Bounded s k) (finite : now.val < never) {bitmap own rtt}
    (run : falcon.after_extended_ack s bitmap own rtt now = ok s') : Bounded s' k := by
  unfold falcon.after_extended_ack at run
  cases mode : s.config.recovery <;> rw [mode] at run
  case Distance =>
    obtain ⟨⟨w, _⟩, find, run⟩ := ran run
    have eq : w = s.window := by
      split at find
      · cases same find; rfl
      obtain ⟨_, _, find⟩ := ran find
      cases same find; rfl
    subst w
    obtain ⟨n, sub, run⟩ := ran run
    exact h.lose (by have := CardProof.less sub; omega) run
  case RackTlp =>
    obtain ⟨_, _, run⟩ := ran run
    obtain ⟨_, _, run⟩ := ran run
    obtain ⟨_, _, run⟩ := ran run
    obtain ⟨_, lost, run⟩ := ran run
    cases same run
    have done := h.overdue finite lost
    exact ⟨done.window, done.capacity, done.room, done.sent, done.packets⟩

theorem Bounded.control (h : Bounded s k) {event : falcon_cc.FalconReplyEvent}
    (finite : event.now_ns.val < never)
    (step : falcon.control_reply s table reply event = ok s') : Bounded s' k := by
  unfold falcon.control_reply at step
  obtain ⟨q, cc, step⟩ := ran step
  obtain ⟨last, _, step⟩ := ran step
  obtain ⟨_, _, step⟩ := ran step
  obtain ⟨pto, _, step⟩ := ran step
  obtain ⟨cap, maxEq⟩ := h.capacity.reply cc
  have ready : Bounded { s with control := q, rack_xmit_ns := last, tlp_pto_ns := pto } k := by
    refine ⟨h.window, cap, ?_, h.sent, h.packets⟩
    change min _ (min q.max_cwnd_packets.val _) ≤ _
    rw [maxEq]; exact h.room
  cases kind : reply.kind <;> rw [kind] at step
  case Ack | Nack => cases same step; exact ready
  case ExtendedAck =>
    obtain ⟨_, _, step⟩ := ran step
    exact ready.extended finite step

theorem Bounded.replied (h : Bounded s k) (step : falcon.on_reply s table reply now spray = ok (.Ok out, s')) :
    Bounded s' k ∧ (out.completed = true → FalconCovered s') := by
  have valid : Sizes.Holds (falcon.on_reply s table reply now spray) fun x =>
      Bounded x.2 k ∧ (∀ o, x.1 = .Ok o → o.completed = true → FalconCovered x.2) := by
    unfold falcon.on_reply
    refine Sizes.Holds.bind fun l check => ?_
    have size : l.val = SwiftSpec.maxSwiftTimeNs := by rw [same (check.symm.trans max_time)]; rfl
    refine Sizes.Holds.either (fun _ => .pure ⟨h, fun _ => nofun⟩) fun before => ?_
    have finite := finite_time (now := now) (by rw [← size]; exact Nat.le_of_not_lt before)
    refine Sizes.Holds.bind fun _ _ => Sizes.Holds.either (fun _ => ?_) (fun _ => .pure ⟨h, fun _ => nofun⟩)
    refine Sizes.Holds.bind fun _ _ => Sizes.Holds.either (fun _ => ?_) (fun _ => .pure ⟨h, fun _ => nofun⟩)
    refine Sizes.Holds.either (fun _ => .pure ⟨h, fun _ => nofun⟩) fun _ => ?_
    refine Sizes.Holds.bind fun base _ => Sizes.Holds.bind fun rtt _ => Sizes.Holds.bind fun ok' fit =>
      Sizes.Holds.either (fun yes => ?_) (fun _ => .pure ⟨h, fun _ => nofun⟩)
    subst ok'
    refine Sizes.Holds.either (fun _ => .pure ⟨h, by rintro _ h; cases h; exact nofun⟩) fun _ => ?_
    refine Sizes.Holds.either (fun _ => .pure ⟨h, by rintro _ h; cases h; exact nofun⟩) fun _ => ?_
    have ready : Bounded {s with last_activity_ns := now, probed := false} k :=
      ⟨h.window, h.capacity, h.room, h.sent, h.packets⟩
    refine Sizes.Holds.either (fun _ => .pure ⟨ready, by rintro _ h; cases h; exact nofun⟩) fun older => ?_
    refine Sizes.Holds.bind fun x ack => Sizes.Holds.pair ?_
    obtain ⟨good, eq⟩ := ready.ack (Nat.le_of_not_lt older) fit ack
    refine Sizes.Holds.either (fun done => .pure ⟨good, fun _ _ _ => ?_⟩) fun _ => ?_
    · change FalconCovered x.2
      unfold FalconCovered; rw [eq]; exact done
    refine Sizes.Holds.bind fun _ _ => Sizes.Holds.pair (Sizes.Holds.bind fun _ _ =>
      Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ =>
      Sizes.Holds.bind fun _ ctrl => .pure ⟨good.control finite ctrl, ?_⟩)
    rintro _ eq
    cases eq
    exact nofun
  exact ⟨(valid _ step).1, (valid _ step).2 _ rfl⟩

theorem Bounded.finishes (h : Bounded s k) (now : U64) : Finishes s now := by
  intro _ _ _ _ _ call done
  obtain ⟨good, covers⟩ := h.replied call
  exact ⟨covers done, good.finished (covers done)⟩

end DispatchProof.Window
