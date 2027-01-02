import Proof.Dispatch.OnSpec.Depth

/-! # Waiting bytes in a synchronized switch row -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {st : MachineState Rows} {x : Rust}
    {id slot j : Nat} {q : image.SwitchQueueState} {s : image.SwitchState}

private def copyAt (x : Rust) (id : Nat) : Seen := ((packets x id).map resident).map Resident.seen

private theorem volume_map (ids : List event.PayloadId) :
    volume ((ids.map (·.val)).map (copyAt x)) = AdaptiveArm.bytes x ids := by
  induction ids with
  | nil => rfl
  | cons a l ih =>
    unfold volume AdaptiveArm.bytes at ih ⊢
    cases e : packets x a.val <;>
      simp only [List.map_cons, List.sum_cons, ih, copyAt, e, Option.map_none, Option.map_some,
        sizeOfCopy, Option.getD_none, Option.getD_some, AdaptiveArm.enqueued, List.filterMap_cons,
        Nat.zero_add]
    rfl

theorem seen_volume (x : Rust) (ids : List event.PayloadId) :
    volume (seenOf x ids) = AdaptiveArm.bytes x ids := by
  have h := volume_map (x := x) ids
  rw [List.map_map] at h
  exact h

theorem read_totals {k : Kept} {line : List Seen}
    (qs : k.queues = [erase q])
    (bs : k.bytes.bind (·.val[0]?) = x.switch_queue_bytes.val[slot]?.bind (·.val[j]?))
    (copies : line = ((waitingPackets q).map (·.val)).map (copyAt x)) :
    Totals k line ↔ AdaptiveArm.Balanced x slot j q := by
  have top : AdaptiveArm.high (erase q) = AdaptiveArm.high q := by
    simp only [AdaptiveArm.high, erase, SwitchArrive.trimOf_unrecorded]
    cases trimOf q.pfc <;> rfl
  have held : ((high q.pfc).map (·.val) |>.map (copyAt x)).length = (high q.pfc).length := by simp
  rw [copies, waitingPackets, List.map_append, List.map_append]
  simp only [Totals, qs, List.singleton_inj, exists_eq_left', SwitchReady.high_erase, top, bs]
  rw [← held, List.take_left, List.drop_left, volume_map, volume_map]
  simp only [List.length_append, Nat.le_add_right, true_and, AdaptiveArm.Balanced, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨upper, m, ⟨v, read, at'⟩, data⟩
    exact ⟨v, m, read, at', data, upper⟩
  · rintro ⟨v, m, read, at', data, upper⟩
    exact ⟨upper, m, ⟨v, read, at'⟩, data⟩

private theorem row_balance {bits : SentBits}
    (w : Row Kept) (row : w = SwitchArm.row bits x.switch_queue_bytes x.switch_pfc_orders x.image slot s) :
    BalancedPorts (decode (R := Role HostArm.Kept) (k := .switch) ((hostStorage bits).table x) w) ↔
      (s.queues.val.length ≠ 1 → ∀ j q, s.queues.val[j]? = some q → AdaptiveArm.Balanced x slot j q) := by
  have ports : w.ports = s.queues.val.map (portRow bits slot) := by rw [row]; rfl
  have length : w.ports.length = s.queues.val.length := by rw [ports, List.length_map]
  let f := copyAt x
  have each (j : Nat) (q : image.SwitchQueueState) (read : s.queues.val[j]? = some q) :
      Totals (w.rest.focus j) (waitingAt w.ports j (portRow bits slot q) (w.queue.map f)) ↔
        AdaptiveArm.Balanced x slot j q := by
    apply read_totals (x := x) (slot := slot) (j := j)
    · simp only [row, SwitchArm.row, Kept.focus, List.getElem?_map, read, Option.map_some, Option.toList_some]
    · rw [row]; exact byte_read _ _
    · exact port_waiting (by rw [ports, List.getElem?_map, read]; rfl) f
  constructor
  · intro counts many j q read
    have layout := Row.layout_some (r := w) (fun h => many (length ▸ (Row.layout_length w).mp h))
    exact (each j q read).mp (counts _ layout j _ (by rw [ports, List.getElem?_map, read]; rfl))
  · intro counts ps layout j p found
    change w.layout = some ps at layout
    have some' : w.layout ≠ none := by rw [layout]; nofun
    have many : s.queues.val.length ≠ 1 := fun h => some' ((Row.layout_length w).mpr (length.trans h))
    cases Option.some.inj ((Row.layout_some some').symm.trans layout)
    rw [ports, List.getElem?_map] at found
    obtain ⟨q, read, rfl⟩ := Option.map_eq_some_iff.mp found
    exact (each j q read).mpr (counts many j q read)

theorem balance_iff (sync : Synced r.image r.shape x st)
    (member : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes) :
    BalancedPorts (st.localState ⟨id, .switch, slot⟩) ↔
      ∀ sw, x.switch_states.val[slot]? = some sw → sw.queues.val.length ≠ 1 →
        ∀ j q, sw.queues.val[j]? = some q → AdaptiveArm.Balanced x slot j q := by
  have read := sync.arena _ member
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at read
  obtain ⟨w, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ read)
  change (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes
    x.switch_pfc_orders x.image))[slot]? = some w at row
  rw [List.getElem?_mapIdx] at row
  obtain ⟨sw, got, rfl⟩ := Option.map_eq_some_iff.mp row
  rw [← eq, row_balance _ rfl, got]
  simp only [Option.some.injEq, forall_eq']

end DispatchProof.OnSpec
