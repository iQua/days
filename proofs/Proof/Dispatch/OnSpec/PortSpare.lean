import Proof.Dispatch.OnSpec.PortStart
import Proof.Dispatch.LaunchView

/-! # Neighbours of a port spending a wake -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady

variable {H M A Y : Type} {r : Setting H M A Y} {t j i payload : Nat}
    {ps : List PortRow} {p : PortRow} {priv : Private Kept} {q marks : List Nat}
    {out : RoleState Rows .switch} {part : Kept} {seq : Nat} {bit : Bool} {snapshot : Seen}

theorem rest_beside (layout : priv.layout = some ps) (j : Nat) :
    Neighbours ⟨priv, q, priv.occupied, marks⟩ ⟨priv.spend j, q, priv.occupied, marks⟩ ps j := by
  simp only [Private.spend, layout]
  refine neighbours_of (f := fun p => {p with wake := false}) rfl (fun _ _ => rfl) ?_
  exact fun _ _ _ _ _ _ => ⟨Iff.rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

theorem erased_local (found : ps[j]? = some p)
    (waits : q = PortRow.waiting ps) (unique : q.Nodup)
    (at' : q[PortRow.offset ps j + i]? = some payload)
    (edited : q.eraseIdx (PortRow.offset ps j + i) =
      PortRow.waiting (ps.set j (p.start i payload bit))) :
    p.queue[i]? = some payload := by
  have fits : i < p.queue.length := by
    by_contra exceeds
    have eq : PortRow.waiting (ps.set j (p.start i payload bit)) = PortRow.waiting ps := by
      obtain ⟨l, r, _, split, written⟩ := PortRow.focus found
      rw [written, split]
      simp only [PortRow.waiting_eq, List.flatMap_append, List.flatMap_cons, PortRow.start,
        List.eraseIdx_of_length_le (Nat.le_of_not_lt exceeds)]
    exact index_at unique at' (by rw [edited, eq, ← waits]; exact List.mem_of_getElem? at')
  rw [waits] at at'
  exact (List.getElem?_eq_getElem fits).trans
    ((PortRow.found_at found (List.getElem?_eq_getElem fits)).symm.trans at')

theorem launch_beside (links : LocalPorts r t ⟨priv, q, priv.occupied, marks⟩ ps)
    (found : ps[j]? = some p) (unique : (q ++ priv.occupied).Nodup)
    (at' : q[PortRow.offset ps j + i]? = some payload) (after : Aligned out)
    (effect : let pos := PortRow.offset ps j + i
      out = ⟨priv.launch (priv.rest.install j part) j pos payload seq bit [snapshot],
        q.eraseIdx pos, priv.engage j payload, priv.moveMark j (atService marks payload bit) payload⟩) :
    p.queue[i]? = some payload ∧ out.privateState.layout = some (ps.set j (p.start i payload bit)) ∧
      Neighbours ⟨priv, q, priv.occupied, marks⟩ out ps j := by
  have layout : priv.layout = some ps := links.layout
  have waits : q = PortRow.waiting ps := (links.aligned ps layout).1
  have service : priv.occupied = PortRow.committed ps := links.service
  have line : priv.serving.length = priv.occupied.length := links.serving
  have write : out.privateState.layout = some (ps.modify j (fun p => p.start i payload bit)) := by
    rw [effect]
    simp only [Private.launch, layout, PortRow.offset, Nat.add_sub_cancel_left]
    rfl
  have set := write.trans (congrArg some (PortRow.modify_at found (fun p => p.start i payload bit)))
  have updated : q.eraseIdx (PortRow.offset ps j + i) = PortRow.waiting (ps.set j (p.start i payload bit)) := by
    rw [← (after _ set).1, effect]
  obtain ⟨uq, _, separate⟩ := List.nodup_append.mp unique
  refine ⟨erased_local found waits uq at' updated, set, neighbours_of write ?_ ?_⟩
  · intro k ne
    rw [effect]
    simp only [Private.launch, layout, Model.started]
    exact Kept.focus_other _ _ ne
  · intro k ne w read u copy
    have off : u ≠ payload := by
      rintro rfl
      rcases List.mem_append.mp copy with queued | serving
      · apply index_at uq at'
        rw [updated]
        exact waiting_mem ((List.getElem?_set_ne ne).trans read) queued
      · exact separate _ (List.mem_of_getElem? at') _ (service.symm ▸ serving_mem read serving) rfl
    rw [effect]
    refine ⟨mark_other _ _ off, fun v => ⟨?_, ?_⟩⟩
    · simp only [Private.launch, Model.started, layout]
      exact zip_erase _ at' off _
    · have index : priv.before j ≤ priv.serving.length := by rw [line]; exact priv.before_le j
      simp only [Private.launch, Private.engage, layout, insert_parts _ index]
      exact zip_insert _ _ _ _ off _

end DispatchProof.OnSpec
