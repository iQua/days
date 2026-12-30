import Proof.Roce.Release
import Proof.Selective.State

/-!
# A selective sender whose stage has not started

The validator asks that a sender of a stage that waits has sent nothing, has a fresh controller, and has neither a tick nor a
timeout. The event that starts the stage sets its first tick, and from then on it is a sender that starts at this time.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.validate SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (rate Ready rejectL)
open CardProof (ran pacerOf statusOf Kept)

/-- A sender whose stage has not started: it has sent nothing and has no tick. -/
structure Fresh (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) : Prop where
  queue : RoceProof.Fresh g r
  una : s.una_ord.val = 0
  high : s.high_ord.val = 0
  repairs : s.pending_repair_count.val = 0
  cursor : s.repair_cursor.val = 0
  generation : s.timer_generation.val = 0
  timer : s.active_timer_generation.val = 0
  retries : s.retry_count.val = 0
  live : s.exhausted = false
  first : s.first_send_time_ns = none

variable {g g' : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState}

theorem unreleased_spec (run : selective.unreleased g r s = ok (.Ok ())) : Fresh g r s := by
  obtain ⟨d, hd, config, value⟩ := RoceProof.pristine_refines r.controller.config
  obtain ⟨b, hb, vb⟩ := RoceProof.controller_diff r.controller d
  unfold selective.unreleased at run
  simp only [hd, hb, CardProof.status_ne, bind_ok, rejectL, CardProof.statusOf_inj, ne_eq, decide_eq_true_eq, not_not, bne_iff_ne,
    UScalar.eq_equiv, show (0#u64).val = 0 from rfl, show (0#u32).val = 0 from rfl, Bool.not_eq_true] at run
  simp only [vb, value, config, and_true] at run
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, una, high, repairs, cursor, generation, timer, retries, live, first, -⟩ := run
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, una, high, repairs, cursor, generation, timer, retries, live, by
    cases sent : s.first_send_time_ns with
    | none => rfl
    | some _ => simp [sent, core.option.Option.is_some] at first⟩

/-- An empty window holds no packet. -/
theorem empty_set {words : Slice U64} (inv : RingInv words 0 0) : sliceSet words 0 0 = [] := by
  apply sortedNodup_ext (sliceSet_sorted _ _ _) rfl
  intro x
  rw [mem_sliceSet _ _ _ _ inv.1]
  simp [mem]

/-- **A stage that starts makes its sender the sender of the specification that starts now.** The tables of selective recovery
(`pairs`) are those of the host. The row of the pair keeps its recovery state; a pair with NSCC gets a new controller. -/
theorem release_refines {host : event.NodeId} {now count due : U64} {pairs pairs' : Option HostSelectiveRoceState}
    {child : Option scalar.ChildEmission} (kind : g.kind = .Roce r)
    (checked : StateOk g r s) (timer : TimerOk r s count due) (ready : Ready r) (fresh : Fresh g r s)
    (run : scalar.stage.start_roce g pairs host now = ok (child, g', pairs')) :
    ∃ r', g'.kind = .Roce r' ∧ Stands g' r' s ∧ selectiveSenderState g' r' s = initialSender now.val false ∧
      conf r' s = conf r s ∧ rate r' = rate r ∧ child = some ⟨host, .PacingTimer, r.pacing_timer_payload, now⟩ := by
  simp only [scalar.stage.start_roce, kind] at run
  obtain ⟨⟨found, back⟩, -, run⟩ := CardProof.ran run
  have run : child = some ⟨host, .PacingTimer, r.pacing_timer_payload, now⟩ ∧ g' = { g with
      next_emission := ⟨.Scheduled, now, r.pacing_timer_payload⟩
      kind := .Roce { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } } := by
    simp only [uncurry_apply_pair] at run
    rcases found with _ | ⟨_, _ | _⟩ <;> simp only [uncurry_apply_pair] at run
    · cases CardProof.same run; exact ⟨rfl, rfl⟩
    · cases CardProof.same run; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, run⟩ := CardProof.ran run
      cases CardProof.same run; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := run
  obtain ⟨inv, cursor⟩ := checked.inv timer
  have acked : sliceSet s.acked 0 0 = [] := empty_set (by
    have := inv.facts.ackedRing
    rw [fresh.una, fresh.high] at this
    exact this)
  have repairs : sliceSet s.pending_repairs 0 0 = [] := empty_set (by
    have := inv.facts.repairRing
    rw [fresh.una, fresh.high] at this
    exact this)
  have view : selectiveSenderState { g with
      next_emission := ⟨.Scheduled, now, r.pacing_timer_payload⟩
      kind := .Roce { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } }
      { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } s = initialSender now.val false := by
    simp [selectiveSenderState, initialSender, pacerOf, fresh.una, fresh.high, fresh.generation, fresh.timer, fresh.retries,
      fresh.live, fresh.first, acked, repairs]
  refine ⟨_, rfl, ⟨rfl, facts_iff.mpr {inv.facts with}, cursor, ?_, ?_, checked.outstanding, checked.unacknowledged⟩, view, rfl, rfl, rfl⟩
  · exact ready.follows rfl rfl rfl ready.alpha ready.dormant ready.fixed
  · rw [view]
    have more : 0 < totalPackets (conf r s).sender.mtuBytes (conf r s).sender.totalBytes := by
      have some_ := checked.paced.total
      have mtu := checked.paced.mtu
      change 0 < (r.pacer.total_bytes.val + r.pacer.mtu_bytes.val - 1) / r.pacer.mtu_bytes.val
      exact Nat.div_pos (by omega) mtu
    have some_ := need_live (c := conf r s) (rate_ := rate r) (x := initialSender now.val false)
      (decide_eq_false (Nat.not_le.mpr more)) rfl
    change Kept (need (conf r s) (rate r) (initialSender now.val false)) ⟨.Scheduled, now, r.pacing_timer_payload⟩ true
    rcases some_ with h | h <;> rw [h] <;>
      exact ⟨by simp [pacerOf, statusOf, LeanGuard.Days.Turn.Pacer.status], by simp [pacerOf, LeanGuard.Days.Turn.Pacer.Fits]⟩

end SelectiveProof
