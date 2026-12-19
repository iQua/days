import Proof.Queue.Host
import Proof.Queue.Monitored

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
