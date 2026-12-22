import Proof.Dispatch.Host
import Proof.Fel.LiveWitness
import Proof.Pfc.PhysicalQueue
import Proof.Pfc.PortStateOrdered

/-! # FIFO at consecutive cuts of the TCP loss fingerprint case

The two full Scalar snapshots bracket all sixteen simultaneous
completions and the ready events they issue. Check the first port's
actual FIFO, counters, service children and link including the distinction
between physical target 16 and route-selected LP 19.
-/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime EventProof ServiceProof
open PfcControl PhysicalQueue Reception FelProof.Witness

structure Snapshot where
  busy : Option Nat
  queue : List Nat
  ready : Bool
  cursor : Nat
  departed : Nat
  count : Nat
  bytes : Nat
  trace : List (List Nat)
  pending : List (List Nat)
  deriving DecidableEq, Repr

structure Capture where
  target : Nat
  slot : Nat
  link : List Nat
  size : Nat
  channel : List Nat
  descriptors : List (List Nat)
  before : Snapshot
  after : Snapshot
  deriving DecidableEq, Repr

def parent := rawTx 0
def ready := (DispatchProof.Host.wake parent 5#u64).event
def line : image.LinkDescriptor :=
  { id := 0#u64, source := 0#u64, target := 16#u64,
    rate_bps := 100000000000#u64, propagation_ns := 1000#u64 }
def send : Service := ⟨ready, line, 96#u64, 19#u64, 1460#u64, 6#u64, 0, false⟩

def nextTx (i : Nat) : DaysExecutor.Event := ⟨⟨234, 1, i, 6⟩, i, .txComplete, 96+i, false⟩
def nextArrival (i : Nat) : DaysExecutor.Event :=
  ⟨⟨1234, 0, i, 7⟩, routes[i]?.getD 0, .remoteArrival, 96+i, false⟩

def following := (List.range 16).map nextTx ++ (List.range 16).map remote ++
  (List.range 16).map nextArrival ++ (List.range 16).map FelProof.Witness.timeout

def capture : Capture :=
  ⟨0, 0, [line.id.val, line.source.val, line.target.val, line.rate_bps.val, line.propagation_ns.val],
   send.bytes.val, [0, 19, 0, 1001], [[0, 0, 1460], [96, 0, 1460]],
   ⟨some 0, [96], false, 5, 0, 0, 0, [], pending.map fields⟩,
   ⟨some 96, [], false, 8, 1, 16, 23360, (List.range 16).map fun i => [i, 117],
    following.map fields⟩⟩

def waiting : Slice event.PayloadId := Slice.from [96#u64] (by scalar_tac)
def blank : Children := alloc.vec.Vec.from [] (by simp)

/-- Reserve and issue the next phase with the completed payload, while
    the next packet, 96, is still waiting. -/
theorem completion :
    capture.before.pending.head? = some (fields (wire parent false)) ∧
    capture.before.queue = waiting.val.map UScalar.val ∧
    capture.before.busy = some parent.payload.val ∧
    model.resolve_transition .Host parent.kind = ok (some .HostTxComplete) ∧
    scalar.pfc.host.complete ops OrderedSet.ops read kinds parent waiting (some parent.payload)
      false 0#u64 none [] [] = ok (.Ok true, none, true, 1#u64) ∧
    ∃ out, scalar.pfc.host.Completion.issue true parent (.Ok ()) 5#u64 blank =
      ok (.Ok (), 6#u64, out) ∧ out.val = [ready] ∧
      Batch parent 5#u64 blank [Host.wake parent 5#u64] 6#u64 out := by
  obtain ⟨selected, next, reserve, reserved, count, last, out, spec, call, req, total,
      issued, batch⟩ := DispatchProof.Host.complete OrderedSet.ops read kinds
    waiting parent false 0#u64 5#u64 blank [] [] [⟨96, 1460, false, false⟩]
    (PhysicalQueue.model waiting).head rfl rfl rfl
    (by scalar_tac) (by scalar_tac) (by simp [blank]; scalar_tac)
  have expected : QueueSpec.Port.complete
      ⟨[⟨96, 1460, false, false⟩], some ⟨0, 0, false, false⟩, false, 0, 0⟩
      (fun _ => true) 0 = some (⟨[⟨96, 1460, false, false⟩], none, true, 0, 1⟩, true) := rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (spec.symm.trans expected))
  have eq : count = 1#u64 := (UScalar.eq_equiv ..).mpr total
  have flag : reserved = true := req
  obtain ⟨_, cursor, rows⟩ := batch_result batch
  have seq : last = 6#u64 := (UScalar.eq_equiv ..).mpr cursor
  subst count reserved last
  exact ⟨rfl, rfl, rfl, selected, call, out, issued, rows, batch⟩

/-- At ready, the FIFO head is selected again. The outgoing pair
    occupies exactly the two observed positions in the post-cut list. -/
theorem service_pair :
    model.resolve_transition .Host ready.kind = ok (some .HostTxReady) ∧
    (∃ rest, scalar.pfc.host.ready ops OrderedSet.ops read kinds ready.target line.id
        waiting none true none none [] [] = ok (.Ok (some (line.id, send.payload)),
          rest, some send.payload, false, none) ∧ rest.val = []) ∧
    ∃ out, Sent send blank 234#u64 1234#u64 7#u64 8#u64 out ∧
      scalar.pfc.egress.Suffix.emit (.Service send.payload 234#u64 1234#u64 (.Ok send.target))
        ready 6#u64 blank = ok (.Ok (), 8#u64, out) ∧
      capture.after.busy = some send.payload.val ∧ capture.after.cursor = 8 ∧
      (out.val.map (fun a => fields (wire a false))) =
        [capture.after.pending[0]!, capture.after.pending[32]!] := by
  have pop : QueueRole.Pops ops contents waiting :=
    ⟨Slice.from [] (by simp), by simp [ops, waiting, contents], rfl⟩
  obtain ⟨rest, call, remains⟩ := QueueRole.ready_plain (ctrl := OrderedSet.ops)
    (read := read) (classes := kinds) waiting pop ready.target line.id none true [] []
  refine ⟨rfl, ⟨rest, call, remains rfl⟩, ?_⟩
  obtain ⟨d, a, n, last, out, sent⟩ := (sent_iff send blank rfl).mpr
    ⟨by decide, by decide, by change 1234 ≤ U64.max; scalar_tac,
      by change 6 + 2 ≤ U64.max; scalar_tac, by change 0 + 2 ≤ Usize.max; scalar_tac⟩
  obtain ⟨due, atPeer, successor, spent, rows⟩ := sent_result sent
  have done : d = 234#u64 := (UScalar.eq_equiv ..).mpr due
  subst d
  have arrives : a = 1234#u64 := (UScalar.eq_equiv ..).mpr atPeer
  have cursor : n = 7#u64 := (UScalar.eq_equiv ..).mpr successor
  have finalSeq : last = 8#u64 := (UScalar.eq_equiv ..).mpr spent
  subst a n last
  refine ⟨out, sent, service_suffix sent, rfl, rfl, ?_⟩
  rw [rows]
  rfl

end DispatchProof.Tcp
