import Proof.Dispatch.OnSpec.PfcLaunch

/-! # The physical copy selected by the discipline

Both queues read their copy at the same position. Uniqueness of
payloads turns the base queue's search by payload into removal at
that position, even for a winner behind a paused packet. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady
open AdaptivePfcSpec (State)
open PfcControl.SwitchRole (Traffic)
open RailSpec (Node)

def Transmission.copy (b : Transmission) : Nat × Seen :=
  (b.service.payload.val, some (b.time, b.descriptor))

def Transmission.item (b : Transmission) (via : HostArm.Paths) (v : View)
    (q : image.SwitchQueueState) : Traffic := traffic via v.privateState.rest.net q b.copy

def Transmission.base (b : Transmission) (v : View) (q : image.SwitchQueueState) :=
  packet q v.marked b.copy

variable {H M A Y : Type} {r : Setting H M A Y}
    {v w : View} {qs : List image.SwitchQueueState} {j : Nat} {a : Raw} {seq : U64}
    {events : List DaysExecutor.Event} {b : Transmission} {q : image.SwitchQueueState}
    {st : State} {n : Node} {via : HostArm.Paths}

private theorem first_by_id {xs : List QueueSpec.Packet} (once : (xs.map (·.payload)).Nodup)
    {i : Nat} {x : QueueSpec.Packet} (here : xs[i]? = some x) :
    QueueSpec.first (fun y => x.payload == y.payload) xs = some (i, x) := by
  induction xs generalizing i with
  | nil => simp at here
  | cons a xs ih =>
    cases i with
    | zero =>
      cases here
      simp [QueueSpec.first]
    | succ i =>
      rw [List.getElem?_cons_succ] at here
      obtain ⟨away, once⟩ := List.nodup_cons.mp once
      have ne : x.payload ≠ a.payload := fun eq =>
        away (List.mem_map.mpr ⟨x, List.mem_of_getElem? here, eq⟩)
      simp [QueueSpec.first, ne, ih once here]

theorem Launched.copy_at (go : Launched r qs j v w a seq events b) :
    (copies v)[b.index]? = some b.copy :=
  List.getElem?_zip_eq_some.mpr ⟨go.atIndex, go.packet⟩

theorem Launched.removed (go : Launched r qs j v w a seq events b) :
    copies w = (copies v).eraseIdx b.index := by
  rw [copies, copies, go.ids, go.waits]
  suffices ∀ (i : Nat) (xs : List Nat) (ys : List Seen),
      (xs.eraseIdx i).zip (ys.eraseIdx i) = (xs.zip ys).eraseIdx i from this _ _ _
  intro i
  induction i with
  | zero => intro xs ys; cases xs <;> cases ys <;> simp
  | succ i ih => intro xs ys; cases xs <;> cases ys <;> simp [ih]

theorem Launched.first (go : Launched r qs j v w a seq events b)
    (len : v.privateState.waiting.length = v.serviceQueue.length)
    (q : image.SwitchQueueState) (via : HostArm.Paths) :
    QueueSpec.first (fun x => (b.item via v q).payload == x.payload) (queue q v).waiting =
      some (b.index, b.base v q) := by
  have once : ((queue q v).waiting.map (·.payload)).Nodup := by
    rw [queue, List.map_map]
    exact (zipped len).1.symm ▸ go.unique
  exact first_by_id once (by rw [queue, List.getElem?_map, go.copy_at]; rfl)

theorem Launched.chosen (go : Launched r qs j v w a seq events b) (read : Reads st via n q v)
    (len : v.privateState.waiting.length = v.serviceQueue.length)
    (allowed : b.service.payload.val ∈ (st.contenders n).map Traffic.payload) :
    b.item via v q ∈ st.contenders n := by
  have here : (waiting via q v)[b.index]? = some (b.item via v q) := by
    rw [waiting, List.getElem?_map, go.copy_at]; rfl
  have once : ((waiting via q v).map Traffic.payload).Nodup := by
    rw [(lengths len).2.2]; exact go.unique
  obtain ⟨other, mem, eq⟩ := List.mem_map.mp allowed
  have same := (List.mem_filter.mp (show other ∈ st.contenders n from mem)).1
  rw [read.traffic] at same
  cases List.inj_on_of_nodup_map once same (List.mem_of_getElem? here) eq
  exact mem

theorem Launched.erase (go : Launched r qs j v w a seq events b)
    (len : v.privateState.waiting.length = v.serviceQueue.length)
    (q : image.SwitchQueueState) (via : HostArm.Paths) :
    (waiting via q v).erase (b.item via v q) = (copies w).map (traffic via v.privateState.rest.net q) := by
  have once : (waiting via q v).Nodup :=
    List.Nodup.of_map Traffic.payload (by rw [(lengths len).2.2]; exact go.unique)
  have here : (waiting via q v)[b.index]? = some (b.item via v q) := by
    rw [waiting, List.getElem?_map, go.copy_at]; rfl
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp here
  rw [← eq, once.erase_getElem _ inside, waiting, List.eraseIdx_map, go.removed]

end DispatchProof.OnSpec.Adaptive.Pause
