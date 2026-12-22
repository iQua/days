import Proof.Pfc.OrderView
import Proof.Pfc.SwitchGate
import Proof.Pfc.HostRoleQueue

/-! Selection re-reads the controller sets on each attempt. Even a
previously issued token gives no authority to bypass the current mask. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics Reception Storage HostRole
open RustTime.scalar.pfc.order (Lane PfcClassOrder)

/-- The PFC class of a packet of a flow, by the packet's kind. -/
abbrev KindRead (F : Type) :=
  core.ops.function.Fn F (FlowId × PacketKind) (core.result.Result Usize ExecutionError)

/-- The class lookup agrees with each queued packet's flow descriptor. -/
def Classified {F : Type} (classes : KindRead F) (image : F) (xs : Packets) : Prop :=
  ∀ x ∈ xs, classes.call image (x.2.flow, x.2.kind) = (do
    let c ← x.1.packet_priority x.2.kind
    ok (.Ok (core.convert.num.FromUsizeU8.from c)))

variable {K Q C P F : Type}
  {ops : pfc.host.Queue Q} {ctrl : pfc.reception.Controllers C}
  {read : PacketRead P} {flows : FlowRead F} {classes : KindRead F} {packets : P} {image : F}
  {values : Q → List PayloadId} {q : Q} {sets : Sets C} {mask : Pfc.PauseMask} {xs : Packets}
  {lanes : Lane K} {contents : K → List U64} {order : Option (PfcClassOrder K)}

def Stored {K : Type} (contents : K → List U64) (order : Option (PfcClassOrder K))
    (xs : Packets) : Prop :=
  ∀ v ∈ order, ∃ es cursor, Table contents v es cursor ∧ es.map Prod.snd = xs.map waiter

/-- The class lookup that reads the flow descriptor, as the switch arms do. -/
def classOf {F : Type} (flows : FlowRead F) : KindRead F :=
  let call (image : F) (arg : FlowId × PacketKind) : Result (core.result.Result Usize ExecutionError) := do
    let r ← flows.call image arg.1
    match r with
    | core.result.Result.Ok f =>
      let c ← f.packet_priority arg.2
      ok (.Ok (core.convert.num.FromUsizeU8.from c))
    | core.result.Result.Err e => ok (.Err e)
  { FnMutInst :=
      { FnOnceInst := { call_once := call }
        call_mut := fun image arg => do
          let r ← call image arg
          ok (r, image) }
    call := call }

theorem classified {ids : List PayloadId} (ds : Descriptors read flows packets image ids xs) :
    Classified (classOf flows) image xs := by
  intro x hx
  simp [classOf, ds.flow x hx]

private theorem paused (queue : Deque ops values q)
    (ds : Descriptors read flows packets image (values q) xs)
    (labels : Classified classes image xs)
    (counts : Counts ctrl sets mask) (rings : Rings lanes contents)
    (stored : Stored contents order xs) (node : NodeId) :
    ∃ hit reads, pfc.order.paused lanes ops ctrl read classes node q sets order packets image =
      ok (.Ok (hit, reads)) ∧ First mask (xs.map waiter) 0 hit ∧ (order.isSome → reads.val = 0) := by
  obtain ⟨left, right, load, ids⟩ := queue.slices
  let classifier :=
    pfc.order.paused.closure.Insts.CoreOpsFunctionFnTuplePayloadIdResultUsizeExecutionError
      lanes ops ctrl read classes
  have res : Resident classifier (packets, image) left right xs := by
    refine ⟨ids.trans ds.ids_match, ?_, ds.classes, ?_⟩
    · simpa [ds.ids_match] using queue.fits
    · intro x hx
      change (do
        let r ← read.call packets x.2.id
        _) = _
      have label := labels x hx
      simp [ds.packet x hx, core.result.Result.Insts.CoreOpsTry.branch, label]
  obtain ⟨waiting, assemble, indexed, view⟩ := queue_view rings order res.rows
    (by have := queue.fits; rw [ds.ids_match] at this; simpa using this) stored
  obtain ⟨bits, build, mask_ok⟩ := mask_refines counts
  obtain ⟨hit, reads, call, choice, cost⟩ := waiting_refines view mask_ok node
  refine ⟨hit, reads, ?_, choice, indexed ▸ cost⟩
  simp only [pfc.order.paused, load, bind_ok, uncurry, assemble, build]
  exact call

theorem first_refines (queue : Deque ops values q)
    (ds : Descriptors read flows packets image (values q) xs)
    (labels : Classified classes image xs)
    (counts : Counts ctrl sets mask) (rings : Rings lanes contents)
    (stored : Stored contents order xs) (node : NodeId) :
    ∃ hit reads, pfc.order.first lanes ops ctrl read classes node q sets order packets image =
      ok (.Ok (hit, reads)) ∧ First mask (xs.map waiter) 0 hit ∧ (order.isSome → reads.val = 0) := by
  simp only [pfc.order.first, queue.head, bind_ok]
  cases h : (values q).head? with
  | none =>
    have empty := List.head?_eq_none_iff.mp h
    rw [ds.ids_match, List.map_eq_nil_iff] at empty
    exact ⟨_, _, rfl, by simp [First, empty], fun _ => rfl⟩
  | some head =>
    obtain ⟨blocked, test, clear⟩ := any_paused_refines counts
    simp only [test, bind_ok]
    cases blocked with
    | true => exact paused queue ds labels counts rings stored node
    | false =>
      refine ⟨_, _, rfl, ?_, fun _ => rfl⟩
      cases xs with
      | nil => simp [ds.ids_match] at h
      | cons x xs =>
        have head_id : x.2.id = head := by simpa [ds.ids_match] using h
        have ⟨a, b⟩ := ds.classes x (by simp)
        have bound : (waiter x).priority < 8 := by
          obtain ⟨c, _, eq, _, which⟩ := Admission.packet_priority_refines x.1 x.2.kind
          change Admission.packetClass x.1 x.2.kind < 8
          rw [← eq]
          rcases which with rfl | rfl <;> assumption
        have eligible := clear.mp rfl _ bound
        simp [First, eligible, ← head_id, show (waiter x).payload = x.2.id.val from rfl]

end PfcControl.Switch
