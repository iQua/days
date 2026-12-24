import Proof.Roce.Tick

/-!
# The timeout of a sender with Go-back-N

`qp::timeout` takes the sender back to its first byte that is not acknowledged. It is `onTimeout` of the specification.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image LeanGuard.Days LeanGuard.Days.Roce
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator}

/-- `qp::live_timeout`: the timer of a timeout counts only at the present deadline of the sender. -/
theorem live_timeout_spec (g : FlowGeneratorState) (r : RoceGenerator) (parent : Event) :
    scalar.qp.live_timeout g r parent = ok (RoceSpec.liveTimeout (senderState g r) r.pacing_timer_payload.val
      parent.payload.val parent.key.time_ns.val) := by
  have none_ : r.rto_ns != 0#u64 ↔ r.rto_ns.val ≠ 0 := by simp [UScalar.eq_equiv]
  unfold scalar.qp.live_timeout RoceSpec.liveTimeout
  by_cases armed : r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val
  · have deadline : (senderState g r).rtoDeadlineNs = some r.rto_deadline_ns.val := ite_eq_left armed
    rw [ite_eq_left (none_.mpr armed.1), ite_eq_left (show r.snd_una < g.bytes_emitted from armed.2), deadline]
    by_cases due : r.rto_deadline_ns = parent.key.time_ns
    · simp [due, PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, UScalar.eq_equiv]
    · have : r.rto_deadline_ns.val ≠ parent.key.time_ns.val := fun h => due (UScalar.eq_of_val_eq h)
      simp [due, this]
  · have deadline : (senderState g r).rtoDeadlineNs = none := ite_eq_right armed
    rw [deadline]
    split
    · rename_i on
      rw [ite_eq_right (show ¬r.snd_una < g.bytes_emitted from fun h => armed ⟨none_.mp on, h⟩)]
      simp
    · simp

/-- **What a timeout does.** `deadline` is the next one. -/
structure Expires (parent : Event) (flow : FlowId) (full : Bool) (stop : U64) (g : FlowGeneratorState) (r : RoceGenerator)
    (row : Option dcqcn.DcqcnTransitionRecord) (deadline : U64) (tick : Option U64) (g' : FlowGeneratorState) (r' : RoceGenerator) :
    Prop where
  controller : Advanced parent flow full false r.controller r'.controller row
  state : senderState g' r' = onTimeout (senderConfig r) (rate r') parent.key.time_ns.val stop.val (senderState g r)
  deadline : deadline.val = parent.key.time_ns.val + r.rto_ns.val ∧ (senderState g' r').rtoDeadlineNs = some deadline.val
  tick : tick.map (·.val) = (senderState g r).pacer.scheduled (senderState g' r').pacer
  moved : Moved g r g' r'

/-- **`phase_one` and `qp::timeout` are `onTimeout`**, and the sender stands. `live` is the test that the handler makes before
them. -/
theorem timeout_spec {parent : Event} {flow : FlowId} {full : Bool} {stop : U64} {row : Option dcqcn.DcqcnTransitionRecord}
    {d : dcqcn.DcqcnController} {deadline : U64} {tick : Option U64} (stands : Stands g r)
    (live : scalar.qp.live_timeout g r parent = ok true)
    (phase : scalar.pfc.host.phase_one parent flow full false r.controller = ok (row, d))
    (run : scalar.qp.timeout g { r with controller := d } flow parent.key.time_ns stop = ok (.Ok (deadline, tick), g', r')) :
    Stands g' r' ∧ Expires parent flow full stop g r row deadline tick g' r' := by
  unfold scalar.qp.timeout at run
  sum run as due value
  obtain ⟨⟨res, g₂, r₂⟩, decided, run⟩ := ran run
  pass run as found
  cases CardProof.same run
  have advanced := phase_one_spec stands.ready phase
  have order := stands.order
  have cfg : senderConfig { r with controller := d, next_psn := r.snd_una, rto_deadline_ns := deadline } = senderConfig r := by
    simp [senderConfig, advanced.config]
  have ready : Ready { r with controller := d, next_psn := r.snd_una, rto_deadline_ns := deadline } :=
    stands.ready.advance advanced cfg rfl
  have armed : r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val := by
    rw [live_timeout_spec, ok.injEq] at live
    simp only [RoceSpec.liveTimeout, Bool.and_eq_true, decide_eq_true_eq] at live
    by_contra no
    have : (senderState g r).rtoDeadlineNs = none := ite_eq_right no
    simp [this] at live
  have state : senderState g { r with controller := d, next_psn := r.snd_una, rto_deadline_ns := deadline } =
      { senderState g r with
        nextPsn := (senderState g r).sndUna
        rtoDeadlineNs := some (parent.key.time_ns.val + (senderConfig r).rtoNs) } := by
    simp only [senderState, armed, not_false_eq_true, ne_eq, and_self, ite_true, value]
    rfl
  obtain ⟨stands', after, timer, settled⟩ := Stands.settled (by
    rw [state, cfg]
    exact ⟨order.mtu, le_rfl, order.una.trans order.high, order.total, order.left, order.left, order.right, order.count⟩) ready
    stands.live decided
  have same : r'.controller = d := by rw [settled.sender]
  refine ⟨stands', ⟨by rw [same]; exact advanced, ?_, ⟨value, ?_⟩, ?_, ⟨?_, by rw [same]; exact advanced.config, ?_, settled.departure, fun _ => ?_⟩⟩⟩
  · rw [after, state, cfg, onTimeout, rate, rate, same]
  · rw [after, state, value]; rfl
  · rw [timer, state]
  · rw [settled.sender]
  · rw [settled.generator]
  · rw [settled.sender, settled.generator]
    exact quiet_live armed.1 armed.2

end RoceProof
