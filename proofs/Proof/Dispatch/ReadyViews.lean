import Proof.Dispatch.ReadyInput
import Proof.Dispatch.ReadyWrite
import Proof.Dispatch.ArrivalAt

/-! # Clocks and service order after a ready token -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

variable {bits : SentBits} {hpcc sprayed trim : Bool} {policy : Policy} {x y : Rust}
  {node : image.NodeDescriptor} {a : Raw} {blank out : alloc.vec.Vec event.Event}
  {slot j : Nat} {R N L K : Row Kept} {p : PortRow} {good : Kept → Prop} {now : Nat}

theorem Installed.wires (M : Installed bits x y slot j R N p L K)
    (same : HostArm.wiresOf K.rest.queues = HostArm.wiresOf L.rest.queues) :
    HostArm.wiresOf N.rest.queues = HostArm.wiresOf R.rest.queues := by
  rw [M.input] at same
  rw [M.rest]
  exact wires_putPort same

theorem Installed.perPort {t u : Table} (M : Installed bits x y slot j R N p L K)
    (prev : PerPort good now t R)
    (seen : ∀ id ∈ R.queue, (u id).map Resident.seen = (t id).map Resident.seen)
    (service : ∀ id ∈ R.committed, u.serving id = t.serving id)
    {later : U64} (cur : K.cursor = later.val) (le : R.cursor ≤ later.val)
    (stable : ∀ k a b, good k → good { k with arrived := a, dropped := b })
    (step : InStep good now K.cursor K.rest (K.queue ++ K.busy.toList)
      (K.queue.map fun id => (u id).map Resident.seen) (K.busy.toList.map u.serving)) :
    PerPort good now u N := by
  intro i w at'
  have inside := (List.getElem?_eq_some_iff.mp M.found).1
  rw [M.cursor]
  rw [M.ports] at at'
  by_cases eq : j = i
  · subst i
    rw [List.getElem?_set_self inside] at at'
    cases at'
    rw [M.output]; exact step
  rw [List.getElem?_set_ne eq] at at'
  have prior := prev i w at'
  have kept : waitingView u w = waitingView t w :=
    List.map_congr_left fun id h => seen id (port_mem at' h)
  have busy : w.busy.toList.map u.serving = w.busy.toList.map t.serving := by
    refine List.map_congr_left fun id h => service id ?_
    rw [Row.committed_eq]
    exact PortRow.committed_iff.mpr ⟨_, List.mem_of_getElem? at', by simpa using h⟩
  rw [putPort_other inside M.ports M.rest (List.getElem?_eq_some_iff.mp at').1 eq, kept, busy, cur]
  have lines := prior.lined.later le
  exact ⟨stable _ _ _ prior.configured,
    ⟨prior.clock.named, prior.clock.valid, prior.clock.tagged, prior.clock.counted⟩,
    prior.past, ⟨lines.classes, lines.order, lines.controls⟩⟩

theorem Installed.localStep (M : Installed bits x y slot j R N p L K)
    (prev : PerPort good now ((hostStorage bits).table x) R) (free : L.busy = none) :
    InStep good now L.cursor L.rest L.queue (seenIn x L.queue) [] := by
  rw [M.input] at free ⊢
  change p.busy = none at free
  have prior := prev _ _ M.found
  rw [free, Option.toList_none, List.append_nil, List.map_nil] at prior
  exact prior

theorem Installed.unique (M : Installed bits x y slot j R N p L K) (nodup : R.wire.Nodup) :
    L.queue.Nodup := by
  rw [M.input]; exact queue_unique (List.nodup_append.mp nodup).1 M.found

theorem ReadyAt.outputs (T : ReadyAt bits hpcc sprayed trim policy x y node a blank out slot j R N p L K)
    (starts : Starts (counting hpcc policy) good)
    (prev : PerPort good now ((hostStorage bits).table x) R)
    (unique : R.wire.Nodup)
    (stable : ∀ k a b, good k → good { k with arrived := a, dropped := b })
    (old : ∀ id ∈ R.wire, ¬Added policy x y node a L id)
    (clean : ∀ id, saved x.packets id = 0#u32)
    {later : U64} (cur : K.cursor = later.val) (le : L.cursor ≤ later.val)
    (enough : K.busy ≠ none → L.cursor + 2 ≤ later.val) :
    PerPort good now ((hostStorage bits).table y) N ∧
    HostArm.wiresOf N.rest.queues = HostArm.wiresOf R.rest.queues := by
  have M := T.moved
  have step := M.localStep prev T.free
  have clock := step.clock
  rw [List.append_nil] at clock
  have seen := fun id (mem : id ∈ R.wire) => T.seen (old id mem)
  have views : (L.queue.map fun id => ((hostStorage bits).table y id).map Resident.seen) =
      seenIn x L.queue := List.map_congr_left fun id mem => seen id (List.mem_append_left _ (M.waits mem))
  have clear := fun id => serving_clear bits (HostArm.hosts bits) id ((congrFun T.lengths id).trans (clean id))
  have busy : ∀ id ∈ R.committed, ((hostStorage bits).table y).serving id =
      ((hostStorage bits).table x).serving id := by
    intro id mem
    rw [clear, serving_clear _ _ _ (clean id)]
    exact seen id (List.mem_append_right _ mem)
  refine ⟨M.perPort prev (fun id mem => seen id (List.mem_append_left _ mem)) busy cur
    (by rw [M.input] at le; exact le) stable ?_, M.wires ?_⟩
  · cases T with
    | idle _ free _ after =>
      rw [after]
      change InStep _ _ L.cursor L.rest (L.queue ++ L.busy.toList)
        (L.queue.map _) (L.busy.toList.map _)
      rw [free, Option.toList_none, List.append_nil, List.map_nil, views]
      exact step
    | @serve i payload e link target arrival departure first cursor last way mid frame _ free picks at' fits after stored =>
      have le' := enough (by rw [after]; exact nofun)
      have atSeen : (seenIn x L.queue)[i]? = some (some (resident e).seen) := by
        rw [seenIn, List.getElem?_map, at', Option.map_some, stored]; rfl
      have served : ((hostStorage bits).table y).serving payload.val = some (resident e).seen := by
        rw [clear, seen payload.val (List.mem_append_left _ (M.waits (List.mem_of_getElem? at')))]
        change ((packets x _).map _).map _ = _
        rw [stored]; rfl
      rw [cur, after]
      change InStep _ _ _ ((counting hpcc policy).start L.rest (seenIn x L.queue) i a)
        (L.queue.eraseIdx i ++ [payload.val]) ((L.queue.eraseIdx i).map _) ([payload.val].map _)
      simp only [List.map_singleton,
        served, ← List.eraseIdx_map, views]
      obtain ⟨same', less⟩ := starts.order (parent := a) step.configured step.lined.controls picks
      exact ⟨starts.keeps step.configured, clock_served clock (starts.clock step.configured) at' atSeen,
        fun wfq which => step.past wfq ((starts.clock step.configured).symm.trans which),
        starts.classes step.configured step.lined (M.unique unique) clock.named picks fits le',
        step.lined.order.leave less (same' _), starts.mixed step.configured step.lined.controls⟩
  · cases T with
    | idle _ _ _ after => rw [after]; rfl
    | serve _ _ _ _ _ after => rw [after]; exact starts.wires step.configured

end DispatchProof.SwitchReady
