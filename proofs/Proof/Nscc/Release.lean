import Proof.Nscc.Holds
import Proof.Selective.Lookup
import Proof.Selective.Release

/-!
# A stage with NSCC starts

The event that starts the stage of a pair with NSCC gives it the first tick, as for any selective sender, and a new state of the
controller with the time of the event. From then on the pair is a sender that starts at this time.
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce_selective
open SelectiveProof (selectiveSenderState conf controlOf rowsOf TimerOk Fresh)
open RoceProof (Ready)
open CardProof (ran Kept)

variable {g g' : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} {n : nscc.NsccSender} {bytes : Nat}

/-- **A stage that starts makes its pair the sender of the specification that starts now.** `found`: the table of the host has the pair
with its controller. `rings` and `zeros`: the two rings have never been used, as `NsccSender::new` makes them. The controllers of all
other flows stay. Of the generator, only the first turn and the mark of a set tick change, so its configuration stays. -/
theorem release_refines {h : HostSelectiveRoceState} {pairs' : Option HostSelectiveRoceState} {host : NodeId} {now count due : U64}
    {child : Option scalar.ChildEmission} {back} (kind : g.kind = .Roce r) (checked : SelectiveProof.StateOk g r s)
    (timer : TimerOk r s count due) (ready : Ready r) (fresh : Fresh g r s) (mode : r.congestion_control = .Nscc)
    (window : r.window_bytes = 0#u64) (line : r.controller.current_rate_bps.val = n.config.link_bps.val)
    (good : Good n.config bytes) (mtu : n.config.mtu_bytes = r.pacer.mtu_bytes)
    (rings : n.resent.length = s.acked.length ∧ n.resent_often.length = s.acked.length) (zeros : ∀ w ∈ n.resent_often.val, w = 0#u64)
    (found : scalar.selective.find_sender_mut (some h) g.flow = ok (some (s, some n), back))
    (run : scalar.stage.start_roce g (some h) host now = ok (child, g', pairs')) :
    ∃ r' n' h', g'.kind = .Roce r' ∧
      r' = { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } ∧ pairs' = some h' ∧ controlOf h' g.flow = some n' ∧ n'.config = n.config ∧
      (∀ f, f ≠ g.flow → controlOf h' f = controlOf h f) ∧
      (∀ f, SelectiveProof.receivedOf h' f = SelectiveProof.receivedOf h f) ∧
      Holds g' r' s n' bytes 0 (NsccSpec.initSender (configOf n.config) now.val false) ∧
      child = some ⟨host, .PacingTimer, r.pacing_timer_payload, now⟩ := by
  obtain ⟨r', kind', stands, view, same, -, child_⟩ := SelectiveProof.release_refines kind checked timer ready fresh run
  obtain ⟨h₁, i, same_, -, -, -, -, change⟩ := SelectiveProof.find_sender_spec found
  obtain rfl := Option.some.inj same_
  obtain ⟨state, new, value⟩ := state_new_refines good.admitted.valid now
  obtain ⟨h', put, kept⟩ := change s (some { n with state }) rfl
  simp only [scalar.stage.start_roce, kind, found, new, bind_ok, uncurry_apply_pair] at run
  have run := CardProof.same run
  simp only [Prod.mk.injEq] at run
  obtain ⟨-, rfl, rfl⟩ := run
  obtain rfl : { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } = r' := by
    simpa using kind'
  have begun : Stands _ _ s { n with state } bytes 0 _ := start_refines (g := { g with
      next_emission := ⟨.Scheduled, now, r.pacing_timer_payload⟩
      kind := .Roce { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } })
    (r := { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true }) (s := s) (n := { n with state })
    now good stands.inv new mtu fresh.una fresh.high rings.1 rings.2 zeros
  rw [view] at begun
  refine ⟨_, _, h', rfl, rfl, put, kept.control, rfl, kept.others, kept.received, ⟨rfl, begun, by decide, stands.cursor, stands.ready, mode,
    window, line, ?_, stands.outstanding, stands.unacknowledged⟩, child_⟩
  have live : s.una_ord.val < SelectiveSpec.totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    have some_ := checked.paced.total
    have mtu := checked.paced.mtu
    rw [fresh.una]
    exact Nat.div_pos (by omega) mtu
  have next : ∀ c, SelectiveSpec.isComplete c (SelectiveSpec.initialSender now.val false) = false →
      NsccSpec.need c (configOf n.config) (NsccSpec.initSender (configOf n.config) now.val false) = .rest ∨
        NsccSpec.need c (configOf n.config) (NsccSpec.initSender (configOf n.config) now.val false) = .send := by
    intro c more
    unfold NsccSpec.need
    dsimp only
    rw [ite_eq_right (by rw [show (NsccSpec.initSender (configOf n.config) now.val false).recovery =
      SelectiveSpec.initialSender now.val false from rfl, more]; exact Bool.false_ne_true), ite_eq_right (c := (NsccSpec.initSender (configOf n.config) now.val false).recovery.exhausted = true)
      Bool.false_ne_true]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases next (conf { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } s)
    (decide_eq_false (Nat.not_le.mpr (by rw [fresh.una] at live; exact live))) with h | h <;>
    · change Kept (NsccSpec.need _ _ (NsccSpec.initSender (configOf n.config) now.val false)) ⟨.Scheduled, now, _⟩ true
      rw [h]
      exact ⟨by simp [CardProof.pacerOf, CardProof.statusOf, LeanGuard.Days.Turn.Pacer.status],
        by simp [CardProof.pacerOf, LeanGuard.Days.Turn.Pacer.Fits]⟩

end NsccProof
