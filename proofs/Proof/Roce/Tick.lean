import Proof.Roce.Stands
import Proof.Roce.Record

/-!
# The tick of a sender with Go-back-N

`host::pair::go_back_n_tick` runs when the tick of a sender comes. It is `onTick` of the specification: the sender waits at the
card, or it sets another tick, or it rests. No packet leaves with a tick.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image LeanGuard.Days LeanGuard.Days.Roce
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator}

/-- **What a tick does.** The controller first runs its timers up to and including the present. -/
structure Ticks (context : scalar.host.pair.Context) (g : FlowGeneratorState) (r : RoceGenerator) (tick : Option U64)
    (g' : FlowGeneratorState) (r' : RoceGenerator) (rows : scalar.host.RoceRows) : Prop where
  controller : Advanced context.parent context.flow context.full (decide (r.pacer.total_bytes.val ≤ r.snd_una.val))
    r.controller r'.controller rows.controller
  state : senderState g' r' = onTick (senderConfig r) (rate r') context.parent.key.time_ns.val context.stop_time_ns.val
    (senderState g r)
  tick : tick.map (·.val) = (senderState g' r').pacer.due
  moved : Moved g r g' r'
  row : Rowed context.full rows.sender fun x => Shows x context.parent.key context.node context.flow .Tick context.class
    g r g' r' none none none

/-- `card::release` -/
theorem released (g : FlowGeneratorState) (r : RoceGenerator) (d : dcqcn.DcqcnController) (fixed : d.config = r.controller.config) :
    let g₁ := { g with next_emission := { g.next_emission with status := .Blocked } }
    let r₁ := { r with controller := d, pacer_armed := false }
    senderState g₁ r₁ = { senderState g r with pacer := .resting } ∧ senderConfig r₁ = senderConfig r ∧ rate r₁ = d.current_rate_bps.val ∧
      g₁.next_emission.status ≠ .Finished ∧ (r₁.pacer_armed = true → g₁.next_emission.status = .Scheduled) := by
  refine ⟨by simp [senderState, CardProof.pacerOf], ?_, rfl, by simp, by simp⟩
  simp [senderConfig, fixed]

/-- **`go_back_n_tick` is `onTick`**, and the sender stands. -/
theorem tick_spec {context : scalar.host.pair.Context} {rows rows' : scalar.host.RoceRows} {tick : Option U64} (stands : Stands g r)
    (run : scalar.host.pair.go_back_n_tick context g r rows = ok (.Ok tick, g', r', rows')) :
    Stands g' r' ∧ Ticks context g r tick g' r' rows' := by
  unfold scalar.host.pair.go_back_n_tick scalar.card.release at run
  obtain ⟨before, seen, run⟩ := ran run
  simp only [bind_ok] at run
  obtain ⟨⟨row, d⟩, phase, run⟩ := ran run
  obtain ⟨⟨res, g₂, r₂⟩, decided, run⟩ := ran run
  pass run as found
  obtain ⟨line, written, run⟩ := ran run
  cases CardProof.same run
  have advanced := phase_one_spec stands.ready phase
  obtain ⟨state, cfg, pace, live⟩ := released g r d advanced.config
  have order := stands.order
  have ready : Ready { r with controller := d, pacer_armed := false } := stands.ready.advance advanced cfg rfl
  obtain ⟨stands', after, timer, settled⟩ := Stands.settled (by rw [state, cfg]; exact ⟨order.mtu, order.una, order.high,
    order.total, order.left, order.cursor, order.right, order.count⟩) ready (fun _ => live) decided
  have same : r'.controller = d := by rw [settled.sender]
  refine ⟨stands', ⟨?_, ?_, ?_, ⟨?_, by rw [same]; exact advanced.config, ?_, settled.departure, fun q => ?_⟩, record_spec seen written⟩⟩
  · rw [same]
    simpa only [ge_iff_le, UScalar.le_equiv] using advanced
  · rw [after, state, cfg, pace, onTick, rate, same]
  · rw [timer, state]; rfl
  · rw [settled.sender]
  · rw [settled.generator]
  · rw [settled.sender, settled.generator]
    exact q

end RoceProof
