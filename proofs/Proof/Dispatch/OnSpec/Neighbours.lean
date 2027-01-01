import Proof.Dispatch.OnSpec.PortLocal

/-! # The ports beside the selected link

The queue, reservation and service slot, all the port's private state
and every packet copy agree. Only the node-wide counters and indices
are shared. The position of a copy in an LP list may shift when an
earlier port changes, so the comparison pairs ids with their snapshots. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {ps : List PortRow} {q : List Nat} {k j i id packet : Nat} {p : PortRow}
    {st next : RoleState Rows .switch} {priv : Private Kept}

/-- Both the descriptor and the CE bit of each of a neighbour's copies survive. -/
def CopiesAgree (st next : RoleState Rows .switch) (id : Nat) : Prop :=
  (id ∈ next.marked ↔ id ∈ st.marked) ∧
    ∀ seen : Seen,
      ((id, seen) ∈ next.serviceQueue.zip next.privateState.waiting ↔
        (id, seen) ∈ st.serviceQueue.zip st.privateState.waiting) ∧
      ((id, seen) ∈ next.committedService.zip next.privateState.serving ↔
        (id, seen) ∈ st.committedService.zip st.privateState.serving)

/-- The three state components at each index other than the selected one.
    The complete private projection includes its scheduler, byte counter,
    class order, telemetry and reply rows. -/
def Neighbours (st next : RoleState Rows .switch) (ps : List PortRow) (j : Nat) : Prop :=
  ∃ ports, next.privateState.layout = some ports ∧ ports.length = ps.length ∧
    ∀ k, j ≠ k →
      ports[k]? = ps[k]? ∧
      next.privateState.rest.focus k = { st.privateState.rest.focus k with
        arrived := next.privateState.rest.arrived, dropped := next.privateState.rest.dropped } ∧
      ∀ p, ps[k]? = some p → ∀ id ∈ p.queue ++ p.busy.toList, CopiesAgree st next id

theorem neighbours_of {f : PortRow → PortRow}
    (layout : next.privateState.layout = some (ps.modify j f))
    (fields : ∀ k, j ≠ k → next.privateState.rest.focus k = { st.privateState.rest.focus k with
        arrived := next.privateState.rest.arrived, dropped := next.privateState.rest.dropped })
    (copies : ∀ k, j ≠ k → ∀ p, ps[k]? = some p → ∀ id ∈ p.queue ++ p.busy.toList, CopiesAgree st next id) :
    Neighbours st next ps j :=
  ⟨_, layout, List.length_modify .., fun k ne => ⟨by simp [ne], fields k ne, copies k ne⟩⟩

theorem waiting_mem (at' : ps[k]? = some p) (mem : id ∈ p.queue) : id ∈ PortRow.waiting ps := by
  rw [PortRow.waiting_eq]
  exact List.mem_flatMap.mpr ⟨p, List.mem_of_getElem? at', mem⟩

theorem serving_mem (at' : ps[k]? = some p) (mem : id ∈ p.busy.toList) : id ∈ PortRow.committed ps :=
  PortRow.committed_iff.mpr ⟨p, List.mem_of_getElem? at', Option.mem_toList.mp mem⟩

theorem zip_insert (xs : List Nat) (ys : List Seen) (i : Nat) (seen : Seen) (ne : id ≠ packet) (v : Seen) :
    (id, v) ∈ (xs.insertIdx i packet).zip (ys.insertIdx i seen) ↔ (id, v) ∈ xs.zip ys := by
  induction i generalizing xs ys with
  | zero => simp [ne]
  | succ i ih => cases xs <;> cases ys <;> simp [ih]

theorem zip_erase {xs : List Nat} (ys : List Seen) (found : xs[i]? = some packet) (ne : id ≠ packet) (v : Seen) :
    (id, v) ∈ (xs.eraseIdx i).zip (ys.eraseIdx i) ↔ (id, v) ∈ xs.zip ys := by
  induction i generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp_all
  | succ i ih =>
    cases xs <;> cases ys <;> simp at found ⊢
    rw [ih _ found]

theorem insert_parts (ys : List Seen) (fit : i ≤ ys.length) (v : Seen) :
    ys.take i ++ [v] ++ ys.drop i = ys.insertIdx i v := by
  have length : (ys.take i).length = i := by simp [List.length_take, fit]
  have middle := PortRow.insert_middle (ys.take i) (ys.drop i) v
  rw [length, List.take_append_drop] at middle
  simp only [middle, List.append_assoc, List.cons_append, List.nil_append]

theorem mark_other (marks : List Nat) (bit : Bool) (ne : id ≠ packet) :
    id ∈ priv.moveMark j (atService marks packet bit) packet ↔ id ∈ marks := by
  rw [(priv.moveMark_perm ..).mem_iff]
  unfold remark atService
  split <;> split <;> simp [ne]

theorem focus_finished (k part : Kept) (ne : j ≠ i) :
    (k.finish j part).focus i = { k.focus i with arrived := (k.finish j part).arrived, dropped := (k.finish j part).dropped } := by
  unfold Kept.finish
  split
  · simp only [Kept.focus, List.getElem?_set_ne ne]
    cases i <;> rfl
  · rfl

end DispatchProof.OnSpec
