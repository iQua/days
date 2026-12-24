import Proof.Selective.Record

/-!
# The tick of a sender with selective recovery

`host::pair::selective_tick` runs when the tick of a sender comes. It is `onTick` of the specification: the sender waits at the
card, or it sets another tick, or it rests. No packet leaves with a tick.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate Ready Advanced phase_one_spec)
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s : RoceSelectiveSenderState}

/-- A sender is at its end if every packet is acknowledged, or if its retries are used up. Its controller then stands still. -/
def ended (r : RoceGenerator) (s : RoceSelectiveSenderState) : Bool :=
  decide (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s.una_ord.val) || s.exhausted

theorem complete_spec (h : SenderInv g r s) : is_complete r s =
    ok (decide (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s.una_ord.val)) := is_complete_refines (ackSize := 0) h

/-- **What a tick does.** The controller first runs its timers up to and including the present. -/
structure Ticks (context : scalar.host.pair.Context) (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState)
    (tick : Option U64) (g' : FlowGeneratorState) (r' : RoceGenerator) (rows : scalar.host.RoceRows) : Prop where
  controller : Advanced context.parent context.flow context.full (ended r s) r.controller r'.controller rows.controller
  state : selectiveSenderState g' r' s = onTick (conf r s) (rate r') context.parent.key.time_ns.val context.stop_time_ns.val
    (selectiveSenderState g r s)
  tick : tick.map (·.val) = (selectiveSenderState g' r' s).pacer.due
  moved : Moved g r s g' r' s
  row : Rowed context.full rows.sender fun x => Shows x context.parent.key context.node context.flow .Tick context.class
    g r s g' r' s none none none none none

/-- `card::release`, and a controller of the same configuration. -/
theorem released {d : dcqcn.DcqcnController} (inv : SenderInv g r s) (fixed : d.config = r.controller.config) :
    let g₁ := { g with next_emission := { g.next_emission with status := .Blocked } }
    let r₁ := { r with controller := d, pacer_armed := false }
    SenderInv g₁ r₁ s ∧ { selectiveSenderState g₁ r₁ s with pacer := CardProof.pacerOf false g₁.next_emission r₁.pacer_armed } =
        { selectiveSenderState g r s with pacer := .resting } ∧
      (∀ ack, selectiveConfig r₁ s ack = selectiveConfig r s ack) ∧ rate r₁ = d.current_rate_bps.val ∧
      g₁.next_emission.status ≠ .Finished ∧ (r₁.pacer_armed = true → g₁.next_emission.status = .Scheduled) := by
  refine ⟨facts_iff.mpr {inv.facts with rate := by rw [fixed]; exact inv.facts.rate}, rfl, fun ack => ?_, rfl, by simp, by simp⟩
  simp [selectiveConfig, senderConfig, fixed]

/-- **`selective_tick` is `onTick`**, and the sender stands. `none_`: the step gets no row of a sender (`host::pair::tick` starts with
none). -/
theorem tick_spec {context : scalar.host.pair.Context} {rows rows' : scalar.host.RoceRows} {tick : Option U64} (stands : Stands g r s)
    (none_ : rows.sender = none)
    (run : scalar.host.pair.selective_tick context g r s rows = ok (.Ok tick, g', r', rows')) :
    Stands g' r' s ∧ Ticks context g r s tick g' r' rows' := by
  unfold scalar.host.pair.selective_tick scalar.card.release at run
  obtain ⟨before, seen, run⟩ := ran run
  have seen := seen_spec stands seen
  simp only [bind_ok, uncurry_apply_pair] at run
  have complete : is_complete { r with pacer_armed := false } s =
      ok (decide (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s.una_ord.val)) :=
    complete_spec (g := g) (facts_iff.mpr {stands.inv.facts with})
  rw [complete] at run
  simp only [bind_ok] at run
  obtain ⟨⟨s₁, frozen⟩, choice, run⟩ := ran run
  have choice : s₁ = s ∧ frozen = ended r s := by
    unfold ended
    split at choice <;> cases CardProof.same choice <;> rename_i done
    · exact ⟨rfl, by rw [done]; rfl⟩
    · exact ⟨rfl, by rw [Bool.eq_false_iff.mpr done]; rfl⟩
  obtain ⟨rfl, rfl⟩ := choice
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨row, d⟩, phase, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨res, g₂, r₂⟩, decided, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as found
  have advanced := phase_one_spec stands.ready phase
  obtain ⟨inv, state, cfg, pace, live⟩ := released stands.inv advanced.config
  have ready : Ready { r with controller := d, pacer_armed := false } :=
    stands.ready.advance advanced (congrArg (fun c : Config => c.sender) (cfg 0)) rfl
  obtain ⟨stands', after, timer, settled⟩ := Stands.settled (was := false) inv stands.cursor ready (by simp) (fun _ _ => live) decided
  have same : r₂.controller = d := by rw [settled.sender]
  have ends : tick = found ∧ g' = g₂ ∧ r' = r₂ ∧ rows'.controller = row ∧
      Rowed context.full rows'.sender fun x => Shows x context.parent.key context.node context.flow .Tick context.class
        g r s₁ g₂ r₂ s₁ none none none none none := by
    cases full : context.full <;> simp only [full, Bool.false_eq_true, ite_true, ite_false] at seen
    · subst seen
      cases CardProof.same run
      exact ⟨rfl, rfl, rfl, rfl, none_⟩
    · obtain ⟨v, rfl, view⟩ := seen
      obtain ⟨w, made, run⟩ := ran run
      obtain ⟨m, wrote, run⟩ := ran run
      cases CardProof.same run
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      obtain ⟨x, rfl, shows⟩ := written_spec (row := m) stands' view (by rw [made, bind_ok]; exact wrote)
      exact ⟨x, rfl, shows⟩
  obtain ⟨rfl, rfl, rfl, line, shown⟩ := ends
  refine ⟨stands', ⟨?_, ?_, ?_, ⟨?_, by rw [same]; exact advanced.config, ?_, ⟨rfl, rfl, rfl⟩, settled.departure⟩, shown⟩⟩
  · rw [same, line]; exact advanced
  · rw [after, state, show conf _ s₁ = conf r s₁ from cfg _, pace, onTick, rate, same]
  · rw [timer, state]; rfl
  · rw [settled.sender]
  · rw [settled.generator]

end SelectiveProof
