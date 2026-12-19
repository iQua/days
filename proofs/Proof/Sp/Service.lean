import Proof.Sp.Select
import Proof.Queue.Role

/-! Non-preemption, ordinary head service and reservation at completion. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open PfcControl PfcControl.Switch PfcControl.SwitchRole PfcControl.HostRole

variable {K Q C P F I T : Type} {ops : pfc.host.Queue Q}
  {ctrl : pfc.reception.Controllers C} {sets : Reception.Sets C}
  {read : Reception.PacketRead P} {flows : Reception.FlowRead F} {packets : P} {image : F}
  {lanes : pfc.order.Lane K} {contents : K → List U64}
  {lookup : OrderRead I K} {slot : I} {values : Q → List PayloadId} {q : Q}
  {b : pfc.egress.Buffer K} {cursor : U64} {m : Pfc.PauseMask}
  {xs history : List Entry} {hop : Hop} {t : Slice U64}

/-- The ready payload is unconstrained. A busy queue refuses the claim
before any packet can enter service. -/
theorem claim_refines (e : Event) (link : LinkId) (busy : Option PayloadId)
    (pending : Bool) (m : Pfc.PauseMask) (xs : List Entry) (hop : Hop) (cursor : U64) :
    let p := port m (xs.map (traffic hop)) busy pending cursor
    let status := if busy.isSome then
      (.Err (.SwitchAlreadyTransmitting e.target link) : Switch.Status) else .Ok ()
    pfc.egress.claim e link busy pending = ok (status, false) ∧
      (busy.isSome → ∀ choice, service p choice = service p none) := by
  obtain ⟨run, empty, busy⟩ :=
    PfcControl.Switch.claim_refines e link busy pending m (xs.map (traffic hop)) cursor
  exact ⟨run, fun h choice => (busy h choice).symm.trans empty⟩

theorem no_monitor (rep : SpSpec.Represents (level t) xs history) :
    xs.head? = SpSpec.select (level t) (fun _ => true) history ∧
      SpSpec.Represents (level t) xs.tail
        (SpSpec.remaining (level t) (fun _ => true) history) := by
  have first := rep.first fun _ => true
  have pop := rep.pop fun _ => true
  cases xs <;> exact ⟨first, pop⟩

def queuePacket (x : Entry) := QueueRole.packetOf x.2

/-- With an idle, attached, nonempty SP queue, the head is the winner.
The byte count and service slot come from the same extracted pop. -/
theorem serve_plain {work : QueueRole.Check T} {ctx : T} {x : Entry}
    (rep : SpSpec.Represents (level t) (x :: xs) history) (q : Q)
    (deque : QueueRole.Pops ops values q) (same : values q = ids (x :: xs))
    (node : NodeId) (bytes drops : U64)
    (depth : bytes.val = (QueueRole.portOf ((x :: xs).map queuePacket) none false drops).depth)
    (check : work.call_once ctx x.2.id = ok (.Ok ())) :
    SpSpec.select (level t) (fun _ => true) history = some x ∧
      SpSpec.Represents (level t) xs (SpSpec.remaining (level t) (fun _ => true) history) ∧
      (∀ line, LeanGuard.Days.Sp.Semantics.bestQueued line (history.map (project t)) =
        .ok (project t x)) ∧
      ∃ rest bytes', queue.head ops work node q none bytes x.2.size_bytes ctx =
        ok (.Ok x.2.id, rest, some x.2.id, bytes') ∧ values rest = ids xs ∧
        bytes'.val = (xs.map fun p => p.2.size_bytes.val).sum := by
  obtain ⟨first, pop⟩ := no_monitor rep
  refine ⟨first.symm, pop, ?_, ?_⟩
  · have hit : (x :: xs).find? (fun _ => true) = some x := rfl
    simpa using rep.best hit (project t) (fun _ => rfl)
  obtain ⟨out, busy, bytes', rest, call, wait, step⟩ :=
    QueueRole.head_refines q deque node none bytes x.2.size_bytes (.Ok ())
      (fun id h => by simpa [show id = x.2.id by simpa [same, ids] using h.symm] using check)
  have aligned : (values q).map UScalar.val =
      (queuePacket x :: xs.map queuePacket).map QueueSpec.Packet.payload := by
    simp [same, ids, queuePacket, QueueRole.packetOf, Function.comp_def]
  obtain ⟨port', _, waiting, _, debit, id, served, eq, service⟩ :=
    QueueRole.served_agrees (queuePacket x) (xs.map queuePacket) aligned depth rfl step
  have payload : id = x.2.id := UScalar.eq_of_val_eq eq
  refine ⟨rest, bytes', by rwa [served, service, payload] at call, by rw [wait, same]; rfl, ?_⟩
  rw [debit, QueueSpec.Port.depth, waiting]
  simp [queuePacket, QueueRole.packetOf, Function.comp_def]

private theorem next_token (rep : SpSpec.Represents (level t) xs history) (m : Pfc.PauseMask)
    (hop : Hop) (busy : Option PayloadId) (pending : Bool) (cursor : U64) :
    SwitchRole.completion (port m (xs.map (traffic hop)) busy pending cursor) =
      if pending then none
      else (SpSpec.select (level t) (allowed m) history).map fun p => p.2.id.val := by
  rw [← rep.first]
  simp only [SwitchRole.completion, port, Host.eligible, List.find?_map, Option.map_map]
  rfl

/-- A completion commits exactly the busy payload. The completion-time
mask controls a possible wake. The start theorem accepts any later mask. -/
theorem finish_monitored {finish : Finish T} {ctx : T}
    (rep : SpSpec.Represents (level t) xs history)
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (deque : Deque ops values q) (ds : Descriptors read flows packets image (values q) xs)
    (counts : Reception.Counts ctrl sets m) (rings : Storage.Rings lanes contents)
    (get : lookup.call_once slot () = ok b.order)
    (e : Event) (busy : Option PayloadId) (pending : Bool) (departed : U64)
    (work : busy = some e.payload → finish.call_once ctx () = ok (.Ok ())) :
    ∃ hit reads result,
      pfc.order.first lanes ops ctrl lookup read flows e.target q sets slot packets image =
        ok (.Ok (hit, reads)) ∧
      pfc.egress.complete finish e (hit.map Prod.snd) busy pending departed ctx = ok result ∧
      CompletionView e (port m (xs.map (traffic hop)) busy pending cursor)
        busy departed (.Ok ()) result ∧
      SwitchRole.completion (port m (xs.map (traffic hop)) busy pending cursor) =
        if pending then none
        else (SpSpec.select (level t) (allowed m) history).map fun p => p.2.id.val := by
  obtain ⟨hit, reads, result, scan, run, view⟩ :=
    release_refines pre deque ds counts rings get e busy pending departed (.Ok ()) work
  exact ⟨hit, reads, result, scan, run, view, next_token rep _ _ _ _ _⟩

theorem finish_plain {finish : Finish T} {ctx : T}
    (rep : SpSpec.Represents (level t) xs history) (hop : Hop)
    (e : Event) (busy : Option PayloadId) (pending : Bool) (cursor departed : U64)
    (work : busy = some e.payload → finish.call_once ctx () = ok (.Ok ())) :
    ∃ result, pfc.egress.complete finish e (ids xs).head? busy pending departed ctx = ok result ∧
      CompletionView e (port {} (xs.map (traffic hop)) busy pending cursor)
        busy departed (.Ok ()) result ∧
      (ids xs).head? = (SpSpec.select (level t) (fun _ => true) history).map (fun x => x.2.id) := by
  have same : (xs.map (traffic hop)).head?.map Traffic.payload =
      (ids xs).head?.map UScalar.val := by cases xs <;> rfl
  obtain ⟨result, run, view⟩ :=
    QueueRole.complete_unmonitored _ _ same e busy pending cursor departed (.Ok ()) work
  refine ⟨result, run, view, ?_⟩
  rw [← (no_monitor rep).1, ids, List.head?_map]

theorem complete_state (t : Slice U64) (line rate time : Nat) (p : Entry) :
    (LeanGuard.Days.Scheduler.State.sp (table t)).complete line rate time (packet p.2) = .ok (.sp (table t)) := rfl

end SpProof
