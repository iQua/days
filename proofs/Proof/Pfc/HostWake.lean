import Proof.Pfc.HostWakeLanes

/-! A caller-level bound for the extra host service attempts caused
by control frames. T11 supplies chronological execution and channel
delivery. The ordinary host and transport rows own the count of packet
opportunities and the separate timer credits. -/

namespace PfcControl.HostWake

open Aeneas Aeneas.Std Result RustTime.image RustTime.validate RustTime.validate.control
open RustTime.validate.pfc.reserve
open Validated Validated.Forecast

variable {xs : List Item} {n : Nat}

theorem Tally.zero (tally : Tally xs n) (idle : ∀ x ∈ xs, x.input.waiting = []) :
    n = 0 := by
  induction tally with
  | done => rfl
  | skip _ ih => exact ih fun x hx => idle x (.tail _ hx)
  | miss lost => exact (lost.occupied (idle _ (.head _))).elim

/-- The actual host pass budgets every wasted control wake, including
the lazy zero-transmission case. The caller supplies service inventory,
not a matching, priority projection, idle-lane discount or wake count. -/
theorem Tally.reserved {table : Table} {raw : List Command}
    {signals : Signals} {installed : List Ingress} {routes : Nat → Lane}
    {a z : Origins} {b w : Charges}
    {I S : Type} {actions : Actions S} {log : Log actions} {index : Index I} {ctx : I}
    {start finish : S} {R T H : Type} {next : Receivers R} {it : R}
    {load : Cached T} {cache : T} {ops : History H} {cur : Option H}
    {nodes : Slice NodeDescriptor} {channels : Slice RemoteChannel} {work : Slice ControlWork}
    {node : NodeDescriptor} {target : Nat} {initial : Slice (U128 × U128)}
    {roce : Roce} {queued tx events remaining used : U128}
    {sending : List SenderCounts} {receiving : List ReceiverCounts}
    (schedule : Schedule routes channels.val.length xs)
    (delivered : Delivered target channels.val signals installed table raw xs)
    (pass : Pass signals a b installed z w) (healthy : Healthy installed)
    (journal : Journal log index ctx table start finish raw)
    (reads : match cur with
      | none => ∀ k, log.atKey finish k = none
      | some h => ∀ k row, ops.call h k = ok row → row.val = bits (log.atKey finish k))
    (valid : ∀ c ∈ channels.val, c.target.val < nodes.val.length)
    (aligned : work.val.length = channels.val.length)
    (slots : ∀ i, i < channels.val.length → work.val[i]? = some (w i))
    (atNode : nodes.val[target]? = some node) (isHost : node.kind = .Host)
    (zero : initial.val[target]? = some (0#u128, 0#u128))
    (lazyRead : CachedWakes load cache target ops cur nodes channels work initial)
    (sent : senders sending ⟨0#u128, 0#u128, 0#u128⟩ = ok roce)
    (enum : Enumerates next it receiving)
    (run : host next load roce it queued tx events cache = ok (remaining, used))
    (marked : Item → Bool)
    (selection : ∀ front x tail, xs = front ++ x :: tail → marked x → Missed x tail)
    (ordinary : ∀ x ∈ xs, x.input.waiting.length ≤
      tx.val - (residentData sending + residentReplies receiving - queued.val)) :
    let n := (xs.filter marked).length
    let other := tx.val - pacedData sending - residentReplies receiving
    (remaining.val = 0 → n = 0) ∧
      events.val + ((if remaining.val = 0 then 0 else other) + n - timerSlots sending) ≤
        used.val := by
  have tally := Tally.of_log xs marked selection
  have races := tally.sweep schedule delivered pass healthy journal aligned slots
  obtain ⟨unused, budget⟩ := host_valid (journal.racers reads) valid aligned atNode isHost
    zero lazyRead sent enum run
  have none : remaining.val = 0 → (xs.filter marked).length = 0 := by
    intro empty
    apply tally.zero
    intro x hx
    have count := ordinary x hx
    rw [← unused, empty] at count
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero count)
  refine ⟨none, ?_⟩
  rw [budget]
  split <;> omega

end PfcControl.HostWake
