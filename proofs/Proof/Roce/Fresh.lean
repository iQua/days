import Proof.Roce.Decision

/-! Genuine feedback from the counted arrival through the updated
controller. A NACK at UNA rewinds even when it advances no bytes. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

theorem floorOk.coherent {g : FlowGeneratorState} {r : RoceGenerator} (h : floorOk g r) :
    r.pacer_armed = true → r.window_parked = false := by
  intro armed
  apply Bool.eq_false_iff.mpr
  intro window
  exact Bool.false_ne_true ((h window).1.symm.trans armed)

theorem final_restart (g : FlowGeneratorState) (r : RoceGenerator)
    (h : RoceAckHeader) (nack : Bool) (now stop : U64) (d : DcqcnController)
    (floor : floorOk g r) (maximum : variableOk r) (fixed : d.config = r.controller.config)
    (hf : freshAck (senderState g r) h.acknowledgment.val nack)
    (fits : feedbackFits g r h nack now)
    {t : Option U64} {j : FlowGeneratorState} {a : RoceGenerator}
    (run : restart_roce_pacer g (controlled (updated g r h.acknowledgment nack now) d)
      now stop true = ok (.Ok t, j, a)) :
    Reacted g r h nack now stop d j a t := by
  let z := controlled (updated g r h.acknowledgment nack now) d
  have cfg : senderConfig z = senderConfig r := same_config r d fixed
  have vm : variableOk z := by
    intro var
    change 0 < d.config.maximum_rate_bps.val
    rw [fixed]
    exact maximum var
  have safe : z.window_parked = false → gridFits z now := fits.2 hf
  obtain ⟨t', j', a', second, m⟩ :=
    restart_feedback_refines g z now stop (feedback_domain g z now vm safe)
  change restart_roce_pacer g z now stop true = ok (.Ok t, j, a) at run
  have keep := restart_retains g z now stop (can_keep_updated g r h.acknowledgment nack now floor)
    safe run
  rw [second, ok.injEq] at run
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at run
  rcases run with ⟨rfl, rfl, rfl⟩
  have eq := fresh_intended g r h nack now stop d fixed hf fits.1
  refine ⟨m.writes, m.config.trans cfg, m.control, m.token, ?_, keep, ?_, ?_, ?_, ?_⟩
  · rw [m.acknowledged]
    exact cursor_una r h.acknowledgment nack
  · rw [eq]
    exact m.view
  · rw [eq]
    exact m.scheduled
  · rw [eq, clockAnswer, ite_eq_left ((fresh_at g r h nack).mpr hf)]
    intro q asked
    have ht := fresh_query g z now stop d.current_rate_bps.val (controllerDue d) q asked
    change q = feedbackTime g r now at ht
    rw [ht, decide_eq_true_eq]
  · rw [eq]
    rfl

theorem fresh_refines (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (h : RoceAckHeader) (nack : Bool) (now stop : U64) (d : DcqcnController)
    (floor : floorOk g r) (maximum : variableOk r)
    (bound : h.acknowledgment.val ≤ g.bytes_emitted.val)
    (hf : freshAck (senderState g r) h.acknowledgment.val nack)
    (fits : feedbackFits g r h nack now) (fixed : d.config = r.controller.config)
    (update : frontier r h < r.pacer.total_bytes.val → EchoUpdate r d (feed r h)) :
    ∃ j a t u b k, BeforeEcho g r p h nack now stop j a t ∧
      retest j a t d (feed r h) now stop = ok (k, u, b) ∧ Reacted g r h nack now stop d u b k := by
  let z := updated g r h.acknowledgment nack now
  have grid : z.window_parked = false → gridFits z now := fits.2 hf
  have una : z.snd_una.val = frontier r h := cursor_una r h.acknowledgment nack
  have change : canRestart z → EchoUpdate z d (feed r h) := by
    intro start
    have live : frontier r h < r.pacer.total_bytes.val := by rw [← una]; exact start.2.2
    have x := update live
    exact ⟨x.fixed, x.rate, x.inactive, x.monotone⟩
  obtain ⟨t, j, a, run, m⟩ :=
    restart_feedback_refines g z now stop (feedback_domain g z now maximum grid)
  obtain ⟨unique, ⟨k, u, b⟩, again, final⟩ :=
    restart_retest g z d (feed r h) now stop grid change run
  have call : reaction g r h.acknowledgment nack now stop = ok (.Ok t, j, a) := by
    rw [reaction, ite_eq_left ((fresh_at g r h nack).mpr hf)]
    exact run
  have step := acknowledge_refines g r p h.acknowledgment nack now stop
    floor.coherent bound fits.1 call
  refine ⟨j, a, t, u, b, k, ⟨step, m.control, ?_, ?_, unique⟩, again, ?_⟩
  · rw [m.acknowledged, una]
  · rw [enabled, m.config]
    rfl
  · exact final_restart g r h nack now stop d floor maximum fixed hf fits final

end RoceProof
