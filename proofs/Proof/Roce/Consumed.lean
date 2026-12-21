import Proof.Roce.Record

/-! The phase-one local copy has already consumed the pacing token.
LeanGuard consumes it inside onTick. The old pacer and departure play
no part in the decision after that consumption. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState pacerFor status)

def withPacer (s : SenderState) (p : Pacer) (tick : Option Nat) : SenderState :=
  {s with pacer := p, nextTickNs := tick}

theorem paid_pacer (c : SenderConfig) (s : SenderState) (rate now : Nat) (p : Pacer)
    (tick : Option Nat) :
    pay c rate now (withPacer s p tick) =
      Prod.map (fun x => withPacer x p tick) id (pay c rate now s) := by
  unfold pay withPacer
  dsimp only
  split_ifs <;> rfl

theorem tick_consumes (c : SenderConfig) (s : SenderState) (rate now due stop : Nat)
    (p : Pacer) (tick : Option Nat) :
    RoceSpec.tick c (withPacer s p tick) rate now due stop false =
      RoceSpec.tick c s rate now due stop false := by
  simp only [RoceSpec.tick, Bool.false_eq_true, ite_false, tick_parts, paid_pacer]
  change (if s.nextPsn < c.totalBytes ∧ windowBound c rate s then _ else _) = _
  split
  · rfl
  · cases pay c rate now s
    rfl

def consumed (r : RoceGenerator) (ctrl : DcqcnController) :=
  {r with controller := ctrl, pacer_armed := false}

theorem consumed_config (r : RoceGenerator) (ctrl : DcqcnController)
    (same : ctrl.config = r.controller.config) : senderConfig (consumed r ctrl) = senderConfig r := by
  simp [senderConfig, consumed, same]

theorem consumed_sequence {g : FlowGeneratorState} {r : RoceGenerator} (ctrl : DcqcnController)
    (h : Sequence g r) : Sequence g (consumed r ctrl) :=
  ⟨h.mtu, h.una, h.high, h.total, h.count⟩

theorem consumed_tick (g : FlowGeneratorState) (r : RoceGenerator) (ctrl : DcqcnController)
    (now stop : U64) (same : ctrl.config = r.controller.config) :
    openTick g (consumed r ctrl) now stop =
      RoceSpec.tick (senderConfig r) (senderState g r) ctrl.current_rate_bps.val now.val
        (controllerDue ctrl) stop.val false := by
  rw [openTick, consumed_config r ctrl same]
  exact tick_consumes (senderConfig r) (senderState g r) _ _ _ _
    (senderState g (consumed r ctrl)).pacer (senderState g (consumed r ctrl)).nextTickNs

theorem StateOk.no_floor {g : FlowGeneratorState} {r : RoceGenerator}
    (h : StateOk g r) (armed : r.pacer_armed = true) : r.window_parked = false := by
  apply Bool.eq_false_iff.mpr
  intro parked
  have hf := h.floor parked
  simp [RoceSpec.parked, senderState, pacerFor, armed] at hf

end RoceProof
