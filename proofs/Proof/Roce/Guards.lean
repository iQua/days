import Proof.Roce.Action

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (frozen)

def record (node : NodeId) (parent : Event) (p : PacketDescriptor) (full : Bool)
    (r : RoceGenerator) (h : RoceAckHeader) (d : DcqcnController) (k : DcqcnAdvance) :
    Option DcqcnTransitionRecord :=
  if full && (feed r h || freeze r h || (0 < (counts k).increaseFires + (counts k).decreaseCuts)) then
    some ⟨parent.key, node, p.flow, if feed r h then .Feedback else .Advance, parent.key.time_ns,
      k, freeze r h, r.controller, d⟩
  else none

private theorem test_mode (a : RoceGenerator) :
    RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq
      a.congestion_control .Dcqcn = ok (enabled a) := by
  cases ha : a.congestion_control <;> simp [enabled, senderConfig, ha,
    RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq,
    RoceCongestionControl.read_discriminant]

theorem freeze_test (r : RoceGenerator) (h : RoceAckHeader)
    (j : FlowGeneratorState) (a : RoceGenerator)
    (una : a.snd_una.val = frontier r h) (mode : enabled a = enabled r) :
    (if r.snd_una < r.pacer.total_bytes then do
      let b ← if a.snd_una >= r.pacer.total_bytes then
        RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq
          a.congestion_control .Dcqcn else ok false
      ok (j, a, b)
    else ok (j, a, false)) = ok (j, a, freeze r h) := by
  simp only [freeze, test_mode a, mode, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, una]
  split_ifs <;> simp_all

theorem feed_test (r : RoceGenerator) (h : RoceAckHeader) (a : RoceGenerator)
    (una : a.snd_una.val = frontier r h) (mode : enabled a = enabled r) :
    (if h.ce_echo then do
      let b ← if a.snd_una < r.pacer.total_bytes then
        RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq
          a.congestion_control .Dcqcn else ok false
      ok (a, b)
    else ok (a, false)) = ok (a, feed r h) := by
  simp only [feed, test_mode a, mode, UScalar.lt_equiv, una]
  split_ifs <;> simp_all

theorem guard_recheck (j : FlowGeneratorState) (a : RoceGenerator) (t : qp.Timers)
    (now stop : U64) (d : DcqcnController) (u : FlowGeneratorState) (b : RoceGenerator)
    (k : Option U64) (unique : a.window_parked = true → t.tick_ns = none)
    (run : retest j a t.tick_ns d true now stop = ok (k, u, b)) :
    (do
      let empty := core.option.Option.is_none t.tick_ns
      massert ((¬ a.variable_window) || ((¬ a.window_parked) || empty))
      if a.variable_window then
        if a.window_parked then do
          let (o, gen, rg) ← recheck_window_park_due j {a with controller := d} now stop
          ok (gen, rg, {t with tick_ns := o})
        else ok (j, {a with controller := d}, t)
      else ok (j, {a with controller := d}, t)) = ok (u, b, {t with tick_ns := k}) := by
  cases h : a.variable_window <;> cases w : a.window_parked <;>
    simp [retest, controlled, h, w] at run <;> simp [massert]
  all_goals first
    | simp [← run.1, run.2.1, run.2.2]
    | simp [unique w, run]

end RoceProof
