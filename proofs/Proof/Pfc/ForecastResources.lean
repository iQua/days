import Proof.Pfc.ForecastPass
import Proof.Pfc.ValidatedPayload
import Proof.Pfc.ValidatedTime

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.reserve

variable {signals : Signals} {a z : Origins} {b w : Charges} {xs : List Ingress}

/-- Sum the full reverse delay once per actual signal. -/
def spent (signals : Signals) (xs : List Ingress) : Nat → List RemoteChannel → Nat
  | _, [] => 0
  | i, c :: cs =>
    c.min_delay_ns.val * onIndex byLane signals i xs + spent signals xs (i + 1) cs

private theorem spend_le (pass : Pass signals a b xs z w) (valid : Healthy xs)
    (channels : List RemoteChannel) (i : Nat) (charges : List ControlWork)
    (slots : ∀ j, j < channels.length → charges[j]? = some (w (i + j))) :
    spent signals xs i channels ≤ reverseTime channels charges := by
  induction channels generalizing i charges with
  | nil => simp [spent, reverseTime]
  | cons c tail ih =>
    have hd := slots 0 (by simp)
    cases charges with
    | nil => simp at hd
    | cons cw rest =>
      simp only [List.getElem?_cons_zero, Nat.add_zero, Option.some.injEq] at hd
      subst cw
      have rows (j) (hj : j < tail.length) : rest[j]? = some (w (i + 1 + j)) := by
        rw [show i + 1 + j = i + (j + 1) by omega]
        exact slots (j + 1) (by simp [hj])
      rw [spent]
      simp only [reverseTime, List.zip_cons_cons, List.map_cons, List.sum_cons]
      apply Nat.add_le_add _ (ih _ _ rows)
      exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (pass.totals valid i).2)

/-- Whatever the ingress histories, charging the full cost of every
actual control cannot exhaust the horizon checked by the validator. -/
theorem Pass.time_capacity (pass : Pass signals a b xs z w) (valid : Healthy xs)
    {channels : Slice RemoteChannel} {charges : Slice ControlWork} {events : Slice Event}
    {stop service timers : U64} {atTime : Nat}
    (aligned : channels.val.length = charges.val.length)
    (slots : ∀ i, i < channels.val.length → charges.val[i]? = some (w i))
    (ordered : Chronological events.val)
    (run : time channels charges events stop service timers = ok (.Ok ()))
    (base : atTime ≤ stop.val ∨ ∃ e ∈ events.val, atTime ≤ e.key.time_ns.val) :
    atTime + service.val + spent signals xs 0 channels.val + timers.val < 2^64 := by
  have horizon := time_valid aligned ordered run base
  have incurred := spend_le pass valid channels.val 0 charges.val (by simpa)
  omega

/-- For each possible location of an emitted control after ordinary
service children and other controls, the switch has a successor cursor
and a fresh node-strided payload, decoded back to this very slot. -/
theorem Pass.switch_capacity (pass : Pass signals a b xs z w) (valid : Healthy xs)
    {node : NodeDescriptor} {nodes next : U64} {maximum : Option U64}
    {owned : Slice U64} {transmissions emissions : U128}
    (run : origin node nodes next maximum owned (transmissions, emissions) (z node.id.val) =
      ok (.Ok ()))
    (switch : node.kind = .Switch) (nodeId : node.id.val < nodes.val)
    (issues : onIndex byNode signals node.id.val xs ≠ 0)
    (i : Nat)
    (inside : i < 3 * transmissions.val + emissions.val + onIndex byNode signals node.id.val xs) :
    next.val + i + 1 < 2^64 ∧
    ∃ seq id, seq.val = next.val + i ∧
      PayloadId.from_node_sequence node.id nodes seq = ok (some id) ∧
      id.val % nodes.val = node.id.val ∧ id.val / nodes.val = seq.val ∧
      ∀ old ∈ owned.val, old.val ≠ seq.val := by
  have allocated := (pass.totals valid node.id.val).1
  exact ⟨((origin_valid run).2.2 i (by omega)).1,
    switch_fresh run switch nodeId (by omega) i (by omega)⟩

end PfcControl.Validated.Forecast
