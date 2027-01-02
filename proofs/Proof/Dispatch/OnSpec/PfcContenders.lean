import Proof.Dispatch.OnSpec.PfcData

/-! # Reading the first open waiter

The clock invariant identifies every resident by payload. Thus the
discipline can scan descriptors, even though the completion must wake
a payload in the original, physical queue. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm SwitchReady
open AdaptivePfcSpec (State)
open RailSpec (Node)
open PfcControl.SwitchRole (Traffic)

variable {q : image.SwitchQueueState} {via : HostArm.Paths} {v : View}
    {st : State} {n : Node} {t : Nat}

def Identified (v : View) : Prop :=
  v.privateState.waiting.map (fun x => x.map fun y => y.2.id.val) = v.serviceQueue.map some

theorem identified (port : OnSpec.Port t v) (len : v.privateState.waiting.length = v.serviceQueue.length) :
    Identified v := by
  have names := port.clock.named
  rw [RoleState.wireCopies, List.map_append, List.map_append] at names
  exact (List.append_inj names (by simp [len])).1

def queued (via : HostArm.Paths) (net : image.SimulationImage) (q : image.SwitchQueueState)
    (d : image.PacketDescriptor) : Traffic :=
  traffic via net q (d.id.val, some (none, d))

private theorem of_descriptors (via : HostArm.Paths) (net : image.SimulationImage) (q : image.SwitchQueueState) :
    ∀ {seen : List Seen} {ids : List Nat},
    seen.map (fun x => x.map fun y => y.2.id.val) = ids.map some →
    (ids.zip seen).map (traffic via net q) = (descriptors seen).map (queued via net q)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | none :: _, _ :: _, h => by simp at h
  | some (_, d) :: seen, id :: ids, h => by
    simp only [List.map_cons, Option.map_some, List.cons.injEq, Option.some.injEq] at h
    rw [List.zip_cons_cons, List.map_cons, of_descriptors via net q h.2, ← h.1]
    rfl

theorem Reads.contenders (read : Reads st via n q v) (one : v.privateState.rest.queues = [q])
    (names : Identified v) :
    st.contenders n = ((descriptors v.privateState.waiting).filter (unpaused v.privateState.rest)).map
      (queued via v.privateState.rest.net q) := by
  rw [AdaptivePfcSpec.State.contenders, read.traffic, read.controllers, waiting, copies,
    of_descriptors via _ q names, List.filter_map]
  simp only [Function.comp_def, queued, opens_traffic one]

theorem Reads.token (read : Reads st via n q v) (one : v.privateState.rest.queues = [q])
    (names : Identified v) (off : onCredit v.privateState.rest = false) :
    SwitchArm.wakes v.privateState.rest v.serviceQueue v.privateState.waiting =
      (st.contenders n).head?.map Traffic.payload := by
  rw [read.contenders one names, List.head?_map, Option.map_map, List.head?_filter]
  simp only [onCredit, one] at off
  have empty : creditOf q.pfc = none := by simpa using off
  rw [show unpaused v.privateState.rest = fun d => unpaused v.privateState.rest d from rfl]
  simp only [SwitchArm.wakes, one, unpaused, empty]
  cases which : pfcOf q.pfc with
  | none =>
    rw [← (descriptors_named names).1, List.head?_map]
    cases descriptors v.privateState.waiting <;> rfl
  | some p => rfl

theorem Reads.eligible (read : Reads st via n q v) :
    (QueueSpec.first (fun x => (st.contenders n).any fun t => t.payload == x.payload)
      (st.base.port n).waiting).isSome = (st.contenders n).head?.isSome := by
  have found (p : QueueSpec.Packet → Bool) (xs) : (QueueSpec.first p xs).isSome = xs.any p := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases eq : p x <;> simp [QueueSpec.first, eq, ih]
  rw [found, read.port]
  cases out : st.contenders n with
  | nil => simp
  | cons a ts =>
    have mem := (List.mem_filter.mp (show a ∈ st.contenders n by simp [out])).1
    rw [read.traffic, waiting] at mem
    obtain ⟨c, here, rfl⟩ := List.mem_map.mp mem
    simp only [List.any_eq_true, List.head?_cons, Option.isSome_some]
    exact ⟨_, List.mem_map_of_mem (f := packet q v.marked) here, _, List.mem_cons_self, by simp [Pause.traffic, packet]⟩

end DispatchProof.OnSpec.Adaptive.Pause
