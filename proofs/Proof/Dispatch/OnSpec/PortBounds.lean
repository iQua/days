import Proof.Dispatch.OnSpec.SwitchLayout

/-! # Queue boundaries at a switch -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open scoped HostArm

variable {id packet i : Nat} {q : List Nat}

theorem index_at {packet : Nat} (unique : q.Nodup) (at' : q[i]? = some packet) :
    packet ∉ q.eraseIdx i := by
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  rw [← unique.erase_getElem i fits]
  exact unique.not_mem_erase

theorem erased_at {q : List Nat} (before : id ∈ q) (after : id ∉ q.eraseIdx i) : q[i]? = some id := by
  obtain ⟨a, at'⟩ := List.mem_iff_getElem?.mp before
  by_cases eq : a = i
  · exact eq ▸ at'
  · exact (after (List.mem_eraseIdx_iff_getElem?.mpr ⟨_, eq, at'⟩)).elim

theorem erased_other {q : List Nat} (at' : q[i]? = some packet) (ne : id ≠ packet) :
    id ∈ q.eraseIdx i ↔ id ∈ q := by
  refine ⟨List.mem_of_mem_eraseIdx, fun before => ?_⟩
  by_contra after
  exact ne (Option.some.inj ((erased_at before after).symm.trans at'))

/-- The private layout really describes the queue boundaries, including
    the length of the list of side tables after the first one. -/
def Aligned (st : RoleState Rows .switch) : Prop :=
  ∀ ps, st.privateState.layout = some ps →
    st.serviceQueue = PortRow.waiting ps ∧ ps.length ≠ 1 ∧ st.privateState.rest.more.length = ps.length - 1

variable {H M A Y : Type} {r : Setting H M A Y} {s t : MachineState Rows} {x : Rust}
    {a : Raw} {mark : Bool} {slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}

theorem aligned (sync : Synced r.image r.shape x s)
    (mem : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes) :
    Aligned (s.localState ⟨id, .switch, slot⟩) := by
  have read := sync.arena _ mem
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at read
  obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ read)
  rw [← eq]
  intro ps layout
  change R.layout = some ps at layout
  have many : R.layout ≠ none := by rw [layout]; nofun
  obtain rfl := Option.some.inj (layout.symm.trans (Row.layout_some many))
  refine ⟨rfl, fun single => many ((Row.layout_length R).mpr single), ?_⟩
  change (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes
    x.switch_pfc_orders x.image))[slot]? = some R at row
  rw [List.getElem?_mapIdx] at row
  obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp row
  simp only [decode, SwitchArm.row, List.length_mapIdx, List.length_tail, List.length_map]

end DispatchProof.OnSpec
