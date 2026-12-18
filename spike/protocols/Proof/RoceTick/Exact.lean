import Proof.RoceTick.Pending

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

private theorem starts_ordered {stop latest : Nat} {rows : List SenderRow} {horizon : Option Nat}
    (pass : checkSenderRows (some stop) horizon rows [] (some []) latest = .ok ())
    (ticks : ∀ w ∈ rows, w.kind = .tick) : rows.IsChain (fun w x => w.key < x.key) := by
  unfold checkSenderRows at pass
  obtain ⟨⟨⟩, ready, _⟩ := after_ok pass
  exact (key_order_iff _ ticks).mp ready

/-- With tick-only local executions on any number of hosts, the only
    remaining checks are global key order and absence of a pending event
    at or before the stop (or strictly before a prefix horizon). -/
theorem History.sender_iff {d : Network} {z : World} {rows : List SenderRow}
    {hosts : Nat → Counters} (steps : History d (start hosts) rows z)
    (count : 0 < d.count.val) (latest : Nat) :
    checkSenderRows (some d.stop.val) d.horizon rows [] (some []) latest = .ok () ↔
      rows.IsChain (fun w x => w.key < x.key) ∧ Ends d z := by
  constructor
  · intro pass
    obtain ⟨p, run, align, valid⟩ := steps.replay count (Aligned.starting d hosts)
    have ticks := fun w mem => (valid w mem).1
    have ordered := starts_ordered pass ticks
    have bounds : Envelope d.stop.val d.horizon (owner d) rows :=
      ⟨ordered, ticks, fun w mem => (valid w mem).2.1, fun w mem => (valid w mem).2.2.1,
        fun t ht w mem => (valid w mem).2.2.2 t ht⟩
    rw [replay_result bounds run align.given align.idle] at pass
    exact ⟨ordered, (align.end_iff _).mp pass⟩
  · exact fun ⟨ordered, ending⟩ => steps.sender count ordered ending latest

private theorem trace_sender {stop : Nat} {rows : List SenderRow} {horizon : Option Nat}
    (pass : checkTrace (some stop) horizon rows [] [] (some []) = .ok ()) :
    checkSenderRows (some stop) horizon rows [] (some []) 0 = .ok () := by
  unfold checkTrace at pass
  have run : (checkSenderRows (some stop) horizon rows [] (some []) 0 >>=
      fun _ => checkCrossRole rows []) = .ok () := by
    cases horizon <;> exact pass
  obtain ⟨⟨⟩, passed, _⟩ := after_ok run
  exact passed

theorem History.trace_iff {d : Network} {z : World} {rows : List SenderRow}
    {hosts : Nat → Counters} (steps : History d (start hosts) rows z)
    (count : 0 < d.count.val) :
    checkTrace (some d.stop.val) d.horizon rows [] [] (some []) = .ok () ↔
      rows.IsChain (fun w x => w.key < x.key) ∧ Ends d z :=
  ⟨fun ok => (steps.sender_iff count 0).mp (trace_sender ok),
    fun ⟨ordered, ending⟩ => steps.trace count ordered ending⟩

end RoceTickProof
