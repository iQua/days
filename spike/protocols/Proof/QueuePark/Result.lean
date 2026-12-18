import Proof.QueuePark.Membership
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace QueueParkProof

open Aeneas Aeneas.Std Result
open RustQueuePark.image
open LeanGuard.Shared.Witness LeanGuard.Days LeanGuard.Days.LinkReplay
open LeanGuard.Days.MechanismEventLog.EcmpLog (Network RunFlow)
open private LeanGuard.Days.LinkReplay.Pacer LeanGuard.Days.LinkReplay.Pacer.mk
  LeanGuard.Days.LinkReplay.Pacer.armed LeanGuard.Days.LinkReplay.Pacer.unfinished
  LeanGuard.Days.LinkReplay.park from LeanGuard.Days.LinkReplay

abbrev PacerRows := Std.HashMap (Nat × Nat) (LeanGuard.Days.LinkReplay.Pacer × Nat)

private theorem paused_tick (ps : Pauses) (net : Network) (state : PacerRows)
    (step stop line : Nat) (e : Event) (pkt : Packet) (child : List Event) (f : RunFlow)
    (held : Pause) (token anchor interval : Nat) (remaining : Bool)
    (timer : e.kind = "pacing_timer") (kind : pkt.kind = "roce_pacing_timer")
    (flow : lookup net.flows pkt.flow "paced flow" = .ok f) (source : f.source = e.target)
    (pause : ps.getD (e.target, f.priority) {} = held) (paused : held.controllers ≠ [])
    (nodup : held.parked.Nodup) (silent : child.any (·.kind == "pacing_timer") = false)
    (pacer : lookup state (step, pkt.flow) "paused pacer" = .ok
      (LeanGuard.Days.LinkReplay.Pacer.mk token anchor false remaining, interval)) :
    ∃ after, LeanGuard.Days.LinkReplay.park ps net state step stop line e pkt child [] = .ok after ∧
      (pkt.flow ∈ (after.getD (e.target, f.priority) {}).parked ↔ remaining = true) := by
  have nonempty : held.controllers.isEmpty = false := by simpa using paused
  rw [LeanGuard.Days.LinkReplay.park]
  simp [kind, timer, flow, source, pause, nonempty, silent, pacer, LeanGuard.Shared.require,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases remaining <;> simp [List.mem_mergeSort, nodup.not_mem_erase]

/-- After a paused RoCE tick, the actual LinkReplay monitor parks this flow
    exactly when the reconstructed Rust index holds its generator position.
    The pacer row supplies the same remaining-work predicate as LinkReplay.pacers.
    This comparison is for an active pair with no independent window block. -/
theorem replay_park_tick_refines (im : SimulationImage) (s : HostState) (p : HostPfcState)
    (width : System.Platform.numBits = 64) (rows : Rows)
    (done : RustQueuePark.validate.expected_pause_parked im s p = ok rows)
    (pos : Nat) (g : FlowGeneratorState) (r : RoceGenerator) (d : FlowDescriptor)
    (found : s.generators.val[pos]? = some g) (roce : g.kind = .Roce r)
    (active : (stage s pos).any (fun st => !st.activated) = false)
    (descriptor : lookupFlow im g.flow = some d) (mode : p.credit = none)
    (unarmed : r.pacer_armed = false) (window : r.window_parked = false)
    (ps : Pauses) (net : Network) (state : PacerRows) (step stop line : Nat)
    (e : Event) (pkt : Packet) (child : List Event) (f : RunFlow) (held : Pause)
    (controllers : List U64) (token anchor interval : Nat)
    (timer : e.kind = "pacing_timer") (kind : pkt.kind = "roce_pacing_timer")
    (id : pkt.flow = g.flow.val) (flow : lookup net.flows pkt.flow "paced flow" = .ok f)
    (source : f.source = e.target) (priority : d.priority.val = f.priority)
    (pause : ps.getD (e.target, f.priority) {} = held) (paused : held.controllers ≠ [])
    (nodup : held.parked.Nodup) (silent : child.any (·.kind == "pacing_timer") = false)
    (valid : p.paused_by_controller.val[f.priority]? = some controllers)
    (same : controllers.map (·.val) = held.controllers)
    (pacer : lookup state (step, pkt.flow) "paused pacer" = .ok
      (LeanGuard.Days.LinkReplay.Pacer.mk token anchor r.pacer_armed
        (unfinished g.next_emission.status r), interval)) :
    ∃ after, LeanGuard.Days.LinkReplay.park ps net state step stop line e pkt child [] = .ok after ∧
      (pos ∈ contents rows f.priority ↔ g.flow.val ∈ (after.getD (e.target, f.priority) {}).parked) := by
  rw [unarmed] at pacer
  obtain ⟨after, applied, parked⟩ := paused_tick ps net state step stop line e pkt child f held
    token anchor interval _ timer kind flow source pause paused nodup silent pacer
  refine ⟨after, applied, ?_⟩
  have range : f.priority < 8 := by
    have h := List.getElem?_eq_some_iff.mp valid
    have len : p.paused_by_controller.val.length = 8 := p.paused_by_controller.property
    rw [← len]
    exact h.choose
  rw [← id, parked, parked_at_iff im s p width f.priority pos range rows done g found]
  have heldNonempty : controllers ≠ [] := by
    intro h
    exact paused (by rw [← same, h]; rfl)
  simp only [decision, roce, active, descriptor, priority, parkClass, blocked, mode, valid]
  simp [range, heldNonempty, unarmed, window, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The credit branch computes an exact byte comparison for the next RoCE
    segment. A malformed zero unit matters only for a nonzero packet. -/
theorem credit_parked_iff (im : SimulationImage) (s : HostState) (p : HostPfcState)
    (width : System.Platform.numBits = 64) (rows : Rows)
    (done : RustQueuePark.validate.expected_pause_parked im s p = ok rows)
    (pos : Nat) (g : FlowGeneratorState) (r : RoceGenerator) (d : FlowDescriptor)
    (found : s.generators.val[pos]? = some g) (roce : g.kind = .Roce r)
    (active : (stage s pos).any (fun st => !st.activated) = false)
    (descriptor : lookupFlow im g.flow = some d) (valid : d.priority.val < 8)
    (c : CreditEgressState) (cfg : Roce.SenderConfig) (mode : p.credit = some c)
    (mtu : cfg.mtuBytes = r.pacer.mtu_bytes.val) (total : cfg.totalBytes = r.pacer.total_bytes.val)
    (unit : Roce.packetSize cfg r.next_psn.val ≠ 0 → c.unit_bytes.val ≠ 0) :
    pos ∈ contents rows d.priority.val ↔
      c.unit_bytes.val * c.available_credits.val < Roce.packetSize cfg r.next_psn.val ∧
      r.pacer_armed = false ∧ r.window_parked = false ∧ unfinished g.next_emission.status r = true := by
  rw [parked_at_iff im s p width d.priority.val pos valid rows done g found]
  simp only [decision, roce, active, descriptor, Bool.false_eq_true, _root_.ite_false]
  rw [credit_decision_refines p r _ _ c cfg mode valid mtu total unit]
  simp [and_assoc]

end QueueParkProof
