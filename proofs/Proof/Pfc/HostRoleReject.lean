import Proof.Pfc.HostRoleTick

/-! Error prefixes of a host tick. Neither an invalid generator
emission nor an unavailable flow can write a sender or class index. -/

namespace PfcControl.HostRole

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days Reception

variable {C W F : Type} {controllers : pfc.reception.Controllers C}
  {ops : pfc.reception.Parked W} {table : Host.Generators} {i : Usize}
  {g : FlowGeneratorState} {r : RoceGenerator} {parent : Event}
  {flows : FlowRead F} {image : F} {e : ExecutionError}

private theorem mismatch (a b : PayloadId) :
    core.cmp.PartialEq.ne.trait_default PayloadId.Insts.CoreCmpPartialEqPayloadId a b =
      ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, UScalar.eq_equiv]

/-- The event must name an armed RoCE tick with the exact timer
payload and departure instant, even before any class lookup. -/
theorem unexpected_tick (slot : table.items.val[i.val]? = some g)
    (invalid : ∀ r, g.kind = .Roce r → ¬ Armed parent g r)
    (controllers : pfc.reception.Controllers C) (ops : pfc.reception.Parked W)
    (flows : FlowRead F) (image : F) (id : FlowId) (link : Option (pfc.host.Link C W))
    (full : Bool) :
    pfc.host.tick controllers ops flows parent id i table link image full =
      ok (.Err (.UnexpectedGeneratorEmission parent.target id parent.payload),
        table, fun t => t, link) := by
  obtain ⟨get, _, _⟩ := Host.at_index table.items i g slot
  cases table
  simp only [pfc.host.tick, get, bind_ok]
  cases kind : g.kind <;> try rfl
  rename_i r
  by_cases on : r.pacer_armed = true
  · by_cases token : r.pacing_timer_payload = parent.payload
    · have time : g.next_emission.departure_time_ns ≠ parent.key.time_ns :=
        fun eq => invalid r kind ⟨on, token, eq⟩
      simp only [on, ↓reduceIte, mismatch, token, ne_eq, not_true_eq_false, decide_false,
        bind_ok, Bool.false_eq_true, bne_iff_ne.mpr time]
    · simp [on, mismatch, token]
  · simp [on]

/-- A failed data-class lookup returns the original table and link.
The disarm and controller advance are still local to the failed step. -/
theorem missing_tick_flow (slot : table.items.val[i.val]? = some g)
    (kind : g.kind = .Roce r) (armed : Armed parent g r)
    (valid : frozen r = false → Host.WhenDue r.controller (Dcqcn.later parent.key.time_ns.val 1))
    (lookup : flows.call image g.flow = ok (.Err e))
    (controllers : pfc.reception.Controllers C) (ops : pfc.reception.Parked W)
    (link : pfc.host.Link C W) (full : Bool) :
    pfc.host.tick controllers ops flows parent g.flow i table (some link) image full =
      ok (.Err e, table, fun t => t, some link) := by
  obtain ⟨get, _, _⟩ := Host.at_index table.items i g slot
  obtain ⟨_, snapshot, _⟩ := snapshot_refines full g r
  obtain ⟨_, _, advance, _⟩ := phase_one_refines parent g.flow full (frozen r) r.controller valid
  unfold frozen at advance
  cases table
  simp [pfc.host.tick, get, kind, armed.tick, mismatch, armed.token, armed.time,
    snapshot, ge_iff_le, UScalar.le_equiv, advance, lookup,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end PfcControl.HostRole
