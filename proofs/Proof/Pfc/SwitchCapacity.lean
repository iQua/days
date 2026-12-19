import Proof.Pfc.SwitchEffects
import Proof.Pfc.ForecastIssue

/-! Relate the cursor and clock reserved at image validation to the
actual vector returned by publication. The prefix accounts separately
for ordinary children and the number of controller requests. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open EventProof (Children wire)
open SwitchRole

variable {T : Type} {table : T → Threshold.Inventory} {ctx ctx' : T} {lanes : ChannelMap}
  {parent : Event} {nodes seq next : U64} {before after : Children} {status : Status}
  {edge : Option Threshold.Request} {s : Suffix}

/-- Separate the resource questions from the semantic equality of
the children. This also applies to a silent occupancy change. -/
theorem Publication.succeeds
    (pub : Publication table ctx ctx' lanes parent nodes seq next before after status edge s)
    (fit : ∀ r ∈ edge, (delivery lanes parent nodes seq r).canIssue
      (fun id => (table ctx id).isSome))
    (space : seq.val + edge.toList.length +
      (s.events (wire parent false) (seq.val + edge.toList.length)).length ≤ maxWord) :
    status = .Ok () := by
  obtain ⟨control, mid, part, view, verdict⟩ := pub
  have sent : control = .Ok () := by
    cases edge with
    | none => exact view.2.2.2
    | some r => exact (Threshold.DeliveryView.success_iff view).mpr (fit r rfl)
  subst control
  have cursor := view.sent.1
  rw [← cursor] at space
  exact verdict.verdict.trans (ite_eq_left space)

open Validated Validated.Forecast
open RustTime.validate RustTime.validate.pfc.reserve

/-- The signal prefix ends at this edge. The ordinary-work premise
counts through the suffix, so the last slot accounted here covers both
children of a service, or the possible wake after admission. -/
theorem Publication.validated
    {signals past : Signals} {a z : Origins} {b w : Charges} {xs : List Ingress}
    (pass : Pass signals a b xs z w) (valid : Forecast.Healthy xs)
    {channels : Slice RemoteChannel} {charges : Slice ControlWork} {events : Slice Event}
    {stop service timers : U64} {base : Nat}
    (aligned : channels.val.length = charges.val.length)
    (slots : ∀ i, i < channels.val.length → charges.val[i]? = some (w i))
    (ordered : Chronological events.val)
    (clock : time channels charges events stop service timers = ok (.Ok ()))
    (start : base ≤ stop.val ∨ ∃ e ∈ events.val, base ≤ e.key.time_ns.val)
    {node : NodeDescriptor} {initial : U64} {maximum : Option U64}
    {owned : Slice U64} {transmissions emissions : U128}
    (cursor : origin node nodes initial maximum owned (transmissions, emissions) (z node.id.val) =
      ok (.Ok ()))
    (switch : node.kind = .Switch) (nodeId : node.id.val < nodes.val)
    (target : parent.target = node.id)
    {m : PfcIngressState} {r : Threshold.Request}
    (route : Threshold.Routed channels parent r (lanes r))
    (reverse : r.channel = m.control_channel_index.val)
    (extra : Prefix xs past signals (node.id, m))
    (elapsed : parent.key.time_ns.val ≤ base + service.val + spent past xs 0 channels.val + timers.val)
    {i : Nat} (slot : seq.val = initial.val + i)
    (ordinary : i + (s.events (wire parent false) (seq.val + 1)).length ≤
      3 * transmissions.val + emissions.val + onIndex byNode past node.id.val xs)
    {packets : List PacketDescriptor}
    (read : owned.val.map UScalar.val = bucket packets node.id.val nodes.val)
    (existing : Provenance packets node.id nodes initial i (table ctx))
    (pub : Publication table ctx ctx' lanes parent nodes seq next before after status (some r) s) :
    status = .Ok () ∧
      Appended before after (children (wire parent false) seq.val
        (some (delivery lanes parent nodes seq r)) s) ∧
      ∃ child header, after.val[before.val.length]? = some child ∧
        Threshold.Transmission (table ctx') child header (delivery lanes parent nodes seq r) := by
  have gain : onIndex byNode past node.id.val xs < onIndex byNode signals node.id.val xs :=
    extra.grows byNode
  have issued := pass.can_issue valid aligned slots ordered clock start cursor switch nodeId
    target route reverse extra elapsed (Nat.le_of_add_right_le ordinary) read existing
  have success : status = .Ok () := by
    refine pub.succeeds ?_ ?_
    · intro request mem
      have same : r = request := Option.some.inj mem
      subst request
      unfold delivery
      rw [slot]
      exact issued
    · let k := (s.events (wire parent false) (seq.val + 1)).length
      obtain ⟨room, _⟩ := pass.switch_capacity valid cursor switch nodeId (by omega)
        (i + k) (by unfold k; omega)
      change seq.val + 1 + k ≤ maxWord
      unfold maxWord
      omega
  subst status
  exact ⟨rfl, pub.success.1, pub.success.2.2 r rfl⟩

/-- With no controller request, all issued children belong to the
ordinary schedule. The same checked reservation bounds its suffix.
No lookup, packet freshness or clock premise is necessary. -/
theorem Publication.silent
    {signals : Signals} {a z : Origins} {b w : Charges} {xs : List Ingress}
    (pass : Pass signals a b xs z w) (valid : Forecast.Healthy xs)
    {node : NodeDescriptor} {initial : U64} {maximum : Option U64}
    {owned : Slice U64} {transmissions emissions : U128}
    (cursor : origin node nodes initial maximum owned (transmissions, emissions) (z node.id.val) =
      ok (.Ok ()))
    {i : Nat} (slot : seq.val = initial.val + i)
    (ordinary : i + (s.events (wire parent false) seq.val).length ≤
      3 * transmissions.val + emissions.val + onIndex byNode signals node.id.val xs)
    (pub : Publication table ctx ctx' lanes parent nodes seq next before after status none s) :
    status = .Ok () ∧ ctx' = ctx ∧ Appended before after (s.events (wire parent false) seq.val) := by
  have success : status = .Ok () := by
    refine pub.succeeds (by simp) ?_
    let k := i + (s.events (wire parent false) seq.val).length
    change seq.val + 0 + (s.events (wire parent false) (seq.val + 0)).length ≤ maxWord
    rw [Nat.add_zero]
    have bounded : initial.val + k ≤ maxWord := by
      by_cases zero : k = 0
      · rw [zero, Nat.add_zero]
        have word : initial.val < 2 ^ 64 := initial.hmax
        unfold maxWord
        omega
      have room := (pass.totals valid node.id.val).1
      have last := ((origin_valid cursor).2.2 (k - 1) (by unfold k at *; omega)).1
      unfold maxWord
      omega
    unfold k at bounded
    omega
  subst status
  obtain ⟨_, _, _, kept, _⟩ := id pub
  exact ⟨rfl, kept.1, pub.success.1⟩

open LeanGuard.Days.LinkReplay (Monitor)

variable {ms ms' : Meters} {link : Option LinkId} {p : Usize} {bound : p.val < 8}
  {actual : Threshold.Signals} {u : Threshold.Update} {m n : Monitor}
  {trigger : Threshold.Trigger} {packets frames : Nat}

/-- Count the actual plans returned by the extracted role. The
forecast charges one frame precisely when a plan is present. -/
theorem Pressure.count (step : Pressure ms ms' link p bound actual u) :
    emitted u = actual.1.isSome.toNat := by
  rw [emitted, ← step.output.frame]
  simp

theorem Pressure.arrival_history {ε : Type} {policy : Except ε LeanGuard.Days.Semantics.Aqm.Action} {a : Threshold.Arrival}
    (step : Pressure ms ms' link p bound actual a.update)
    (before : cell ms link p bound = some m) (after : cell ms' link p bound = some n)
    (arrive : Threshold.arrive trigger (cell ms link p bound) policy = .ok a)
    (rest : History n packets frames) :
    History m (packets + 1) (actual.1.isSome.toNat + frames) := by
  rw [before] at arrive
  rw [← step.count]
  exact .arrival arrive (step.output.state.symm.trans after) rest

theorem Pressure.service_history
    (step : Pressure ms ms' link p bound actual u)
    (before : cell ms link p bound = some m) (after : cell ms' link p bound = some n)
    (drain : Threshold.drain trigger (cell ms link p bound) = some u)
    (rest : History n packets frames) :
    History m packets (actual.1.isSome.toNat + frames) := by
  rw [before] at drain
  rw [← step.count]
  exact .service drain (step.output.state.symm.trans after) rest

end PfcControl.Switch
