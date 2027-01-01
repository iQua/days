import Proof.Dispatch.HostPort
import Proof.Dispatch.PortView

/-! # The switch view when the validator took the per-link branch -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model Completion
open scoped HostArm

variable {bits : SentBits} {x : Rust} {slot : Nat} {R : Row Kept}

theorem switch_layout (real : Real (hostStorage bits) x) (ordinary : Routing.adaptive x.image = false)
    (old : ((hostStorage bits).rows x .switch)[slot]? = some R) : R.layout = none := by
  have read : (x.switch_states.val.mapIdx (row bits x.switch_queue_bytes x.switch_pfc_orders x.image))[slot]? = some R := old
  rw [List.getElem?_mapIdx] at read
  obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.mp read
  apply (Row.layout_length _).mpr
  simpa only [row, List.length_map] using real.one ordinary s (List.mem_of_getElem? found)

theorem switch_decode {H : Type} (one : R.layout = none) (t : Table) :
    decode (R := Role H) (k := .switch) t R =
      ⟨⟨R.wake, R.departed, R.cursor, R.queue.map (fun p => (t p).map Resident.seen),
        R.busy.toList.map t.serving, R.rest, none⟩, R.queue, R.busy.toList,
        (R.queue.filter fun p => (t p).any Resident.marked) ++ R.busy.toList.filter (fun _ => R.sent)⟩ := by
  obtain ⟨p, shape⟩ := R.singleton one
  cases R
  cases shape
  rfl

theorem switch_decode_row {H : Type} (t : Table) (queue : List Nat) (busy : Option Nat) (sent wake : Bool)
    (departed cursor : Nat) (rest : Kept) :
    decode (R := Role H) (k := .switch) t (Row.one queue busy sent wake departed cursor rest) =
      ⟨⟨wake, departed, cursor, queue.map (fun p => (t p).map Resident.seen),
        busy.toList.map t.serving, rest, none⟩, queue, busy.toList,
        (queue.filter fun p => (t p).any Resident.marked) ++ busy.toList.filter (fun _ => sent)⟩ := by
  cases busy <;> rfl

theorem switch_count {p : Nat} (one : R.layout = none) :
    R.committed.count p = if R.busy = some p then 1 else 0 := by
  rw [R.committed_one one]
  cases R.busy with
  | none => rfl
  | some v => by_cases same : v = p <;> simp [same]

end DispatchProof.SwitchArm
