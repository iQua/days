import Proof.Queue.Host
import Proof.Queue.Monitored
import DaysExecutor.Image

/-! The unmonitored FIFO arrival in the specification's terms. After a
successful `scalar::queue::arrive`, the waiting payloads, the byte counter,
the drop count and the ready request are those of `Port.accept` and
`Port.wake` on the corresponding specification port. -/

namespace QueueRole

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open QueueSpec QueueProof EcnProof

/-- The specification's port for the step's waiting packets and counters. -/
def portOf (xs : List QueueSpec.Packet) (busy : Option PayloadId) (pending : Bool)
    (drops : U64) : QueueSpec.Port :=
  ⟨xs, busy.map fun id => ⟨id.val, 0, false, false⟩, pending, drops.val, 0⟩

theorem accept_depth (p : QueueSpec.Port) (x : QueueSpec.Packet) (a : QueueSpec.Action)
    (k : kept a = true) : (p.accept x a).depth = p.depth + x.bytes := by
  cases a <;> simp_all [kept, QueueSpec.Port.accept, QueueSpec.Port.depth, QueueSpec.Packet.after]

theorem accept_payloads (p : QueueSpec.Port) (x : QueueSpec.Packet) (a : QueueSpec.Action) :
    (p.accept x a).waiting.map QueueSpec.Packet.payload =
      if kept a then p.waiting.map QueueSpec.Packet.payload ++ [x.payload]
      else p.waiting.map QueueSpec.Packet.payload := by
  cases a <;> simp [kept, QueueSpec.Port.accept, QueueSpec.Packet.after]

theorem accept_dropped (p : QueueSpec.Port) (x : QueueSpec.Packet) (a : QueueSpec.Action) :
    (p.accept x a).dropped = if kept a then p.dropped else p.dropped + 1 := by
  cases a <;> simp [kept, QueueSpec.Port.accept]

/-- A successful unmonitored FIFO arrival is the specification's
admission: tail insertion, the charge, the drop count and the request. -/
theorem arrived_agrees {e : Event} {pending : Bool} {drops bytes : U64} {attached : Bool}
    {busy : Option PayloadId} {ids : List PayloadId} {xs : List QueueSpec.Packet}
    {x : QueueSpec.Packet} {a : QueueSpec.Action} {o : pfc.egress.Admission}
    {bytes' drops' : U64} {pending' : Bool} {ids' : List PayloadId}
    (same : ids.map UScalar.val = xs.map QueueSpec.Packet.payload)
    (id : x.payload = e.payload.val) (depth : bytes.val = (portOf xs busy pending drops).depth)
    (arrived : Arrived e pending drops bytes x.bytes attached busy ids .Tail (some a)
      (.Ok o, bytes', pending', drops', ids')) :
    let p := portOf xs busy pending drops
    ids'.map UScalar.val = (p.accept x a).waiting.map QueueSpec.Packet.payload ∧
      bytes'.val = (p.accept x a).depth ∧ drops'.val = (p.accept x a).dropped ∧
      pending' = (pending || p.wake attached (fun _ => true) x a) ∧
      o.token.isSome = p.wake attached (fun _ => true) x a ∧ o.choice = some (answer a) := by
  intro p
  rw [accept_payloads, accept_dropped]
  unfold Arrived at arrived
  cases k : kept a with
  | true =>
    simp only [k, ite_true] at arrived
    obtain ⟨charged, hc, eq⟩ := arrived
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
    refine ⟨by simp [placed, same, id, p, portOf], by rw [hc, accept_depth p x a k, depth], rfl, ?_, ?_, rfl⟩
    · simp [QueueSpec.Port.wake, k, p, portOf]
    · by_cases w : (attached && busy.isNone && !pending) = true <;>
        simp [QueueSpec.Port.wake, k, p, portOf, w]
  | false =>
    simp only [k, Bool.false_eq_true, ite_false] at arrived
    split at arrived
    · obtain ⟨counted, hc, eq⟩ := arrived
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
      refine ⟨by simp [same, p, portOf], by
          rw [depth]; cases a <;> simp_all [kept, QueueSpec.Port.accept, p, portOf, QueueSpec.Port.depth], by
        simp [hc, p, portOf], by simp [QueueSpec.Port.wake, k], by
        simp [QueueSpec.Port.wake, k], rfl⟩
    · simp at arrived

end QueueRole

namespace QueueRole

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open QueueSpec QueueProof EcnProof

/-- Without a PFC veto, the specification's arrival on a port whose
waiting count and bytes are the step's inputs has the step's decision. -/
theorem arrival_decision (pol : model.DropMarkPolicy) (cap count bytes seed slot : U64)
    (pkt : PacketDescriptor) (e : Event) (p : QueueSpec.Port)
    (length : count.val = p.waiting.length) (depth : bytes.val = p.depth) :
    QueueSpec.arrival (policyOf pol cap) p (packetOf pkt)
        (variate seed.val e.target.val slot.val e.payload.val) false =
      (decision pol cap count bytes pkt seed e slot).map fun a =>
        (p.accept (packetOf pkt) a, a, aqmRow (policyOf pol cap) p.depth (packetOf pkt) a) := by
  simp [QueueSpec.arrival, decision, length, depth]

/-- Head service at an idle port whose counter holds the waiting bytes is
the specification's service with every waiter eligible: the head enters
service, leaves the waiting list and its bytes leave the counter. -/
theorem served_agrees {node : NodeId} {ids : List PayloadId} {bytes size : U64}
    {out : core.result.Result PayloadId ExecutionError} {busy' : Option PayloadId} {bytes' : U64}
    {pending : Bool} {drops : U64} (x : QueueSpec.Packet) (rest : List QueueSpec.Packet)
    (same : ids.map UScalar.val = (x :: rest).map QueueSpec.Packet.payload)
    (depth : bytes.val = (portOf (x :: rest) none pending drops).depth)
    (sized : size.val = x.bytes)
    (served : Served node ids none bytes size (.Ok ()) (out, busy', bytes')) :
    let p := portOf (x :: rest) none pending drops
    ∃ p', p.serve (fun _ => true) = some (p', some x) ∧ p'.waiting = rest ∧ p'.busy = some x ∧
      bytes'.val = p'.depth ∧ ∃ id, out = .Ok id ∧ id.val = x.payload ∧ busy' = some id := by
  intro p
  obtain ⟨id, ids', rfl⟩ : ∃ id ids', ids = id :: ids' := by
    cases ids with
    | nil => simp at same
    | cons id ids' => exact ⟨id, ids', rfl⟩
  simp only [List.map_cons, List.cons.injEq] at same
  have total : bytes.val = x.bytes + (rest.map QueueSpec.Packet.bytes).sum := by
    simpa [portOf, QueueSpec.Port.depth] using depth
  have fits : size.val ≤ bytes.val := by omega
  simp only [Served, List.head?_cons, fits, ite_true] at served
  obtain ⟨left, hl, eq⟩ := served
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  refine ⟨⟨rest, some x, false, drops.val, 0⟩, ?_, rfl, rfl, ?_, id, rfl, same.1, rfl⟩
  · simp [p, portOf, QueueSpec.Port.serve, QueueSpec.first]
  · simp only [QueueSpec.Port.depth]; omega

/-- The host's plain ready step is the same service. -/
theorem ready_agrees {xs : List QueueSpec.Packet} {ids : List PayloadId} {pending : Bool}
    {drops : U64} (same : ids.map UScalar.val = xs.map QueueSpec.Packet.payload) :
    let p := portOf xs none pending drops
    (p.serve (fun _ => true)).map (fun r => (r.2.map QueueSpec.Packet.payload,
        r.1.waiting.map QueueSpec.Packet.payload, r.1.ready)) =
      some (ids.head?.map UScalar.val, ids.tail.map UScalar.val, false) := by
  intro p
  cases xs with
  | nil =>
    cases ids with
    | nil => simp [p, portOf, QueueSpec.Port.serve, QueueSpec.first]
    | cons _ _ => simp at same
  | cons x rest =>
    cases ids with
    | nil => simp at same
    | cons id ids' =>
      simp only [List.map_cons, List.cons.injEq] at same
      simp [p, portOf, QueueSpec.Port.serve, QueueSpec.first, same]

/-- The host's plain completion is the specification's: idle server, a
counted departure, and a request when a packet waits and none is pending. -/
theorem completed_agrees {e : Event} {xs : List QueueSpec.Packet} {ids : List PayloadId}
    {pending : Bool} {departed : U64} {drops : U64} {out : core.result.Result pfc.host.Completion ExecutionError}
    {busy' : Option PayloadId} {pending' : Bool} {departed' : U64}
    (same : ids.map UScalar.val = xs.map QueueSpec.Packet.payload)
    (fits : departed.val + 1 ≤ U64.max)
    (completed : Completed e ids (some e.payload) pending departed (out, busy', pending', departed')) :
    let p : QueueSpec.Port :=
      ⟨xs, some ⟨e.payload.val, 0, false, false⟩, pending, drops.val, departed.val⟩
    ∃ q raise, p.complete (fun _ => true) e.payload.val = some (q, raise) ∧
      out = .Ok raise ∧ busy' = none ∧ pending' = q.ready ∧ departed'.val = q.departed := by
  intro p
  simp only [Completed, ite_true, fits] at completed
  obtain ⟨next, hn, eq⟩ := completed
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  have head : (ids.head?.isSome) = (QueueSpec.first (fun _ => true) xs).isSome := by
    cases xs with
    | nil => cases ids <;> simp_all [QueueSpec.first]
    | cons x rest => cases ids <;> simp_all [QueueSpec.first]
  let raise := (QueueSpec.first (fun _ => true) xs).isSome && !pending
  refine ⟨{ p with busy := none, departed := p.departed + 1, ready := p.ready || raise }, raise,
    by simp [QueueSpec.Port.complete, p, raise], ?_, rfl, ?_, ?_⟩
  · simp [head, raise]
  · simp [head, raise, p]
  · simp [hn, p]

theorem ceil_div (n r : Nat) (h : 0 < r) : (n + r - 1) / r = DaysExecutor.ceilDiv n r := by
  unfold DaysExecutor.ceilDiv
  have hn := Nat.div_add_mod n r
  have hm := Nat.mod_lt n h
  generalize n / r = q at hn ⊢
  generalize n % r = m at hn hm ⊢
  split_ifs with zero
  · have eq : n + r - 1 = (r - 1) + r * q := by generalize r * q = t at hn ⊢; omega
    rw [eq, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_zero]
  · have eq : n + r - 1 = (m - 1) + r * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; generalize r * q = t at hn ⊢; omega
    rw [eq, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- The specification's service times are the Days link formula, which
`TimeProof.link_arrival_time_ns_refines` proves for the shipped
`link_arrival_time_ns`; the completion is that arrival less propagation. -/
theorem service_times (now bytes rate prop : Nat) (h : 0 < rate) :
    serviceTimes now bytes rate prop =
      (now + DaysExecutor.serializationTimeNs bytes rate,
        now + DaysExecutor.serializationTimeNs bytes rate + prop) := by
  simp [serviceTimes, DaysExecutor.serializationTimeNs, ceil_div _ _ h]

end QueueRole
