import Proof.Dispatch.PortSchedule

/-! # The row after the switch spends its ready token -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open SwitchArrive (localPort side_same)
open scoped HostArm

variable {bits : SentBits} {x y : Rust} {s u : image.SwitchState} {q q' : image.SwitchQueueState}
    {j slot i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {egress : event.LinkId} {target : core.result.Result event.NodeId scalar.ExecutionError}
    {parent : Raw} {policy : Policy} {bytes : Slice (alloc.vec.Vec U64)}
    {orders : Option scalar.PfcClassOrders} {net : image.SimulationImage}

theorem counter_lookup (found : s.queues.val[j]? = some q) (bs : Option (alloc.vec.Vec U64)) :
    (counter s j bs).bind (·.val[0]?) = bs.bind (·.val[j]?) := by
  unfold counter
  split
  · rename_i one
    obtain ⟨rfl, _⟩ := lone one found
    rfl
  · cases bs with
    | none => rfl
    | some v =>
      simp only [Kept.byteAt, Option.bind_some]
      cases v.val[j]? <;> rfl

theorem port_uncharged (found : s.queues.val[j]? = some q) (update : u.queues.val = s.queues.val.set j q')
    (phys : u.physical_switch = s.physical_switch) (same : replies u = replies s)
    {k : Kept} (visible' : atPort (row bits bytes orders net slot u) j = k) :
    (row bits bytes orders net slot u).rest = putPort (row bits bytes orders net slot s) j k := by
  subst k
  have size : u.queues.val.length = s.queues.val.length := by simp [update]
  by_cases one : (row bits bytes orders net slot s).layout = none
  · have next : (row bits bytes orders net slot u).layout = none := by
      simpa only [Row.layout_length, row, List.length_map, size] using one
    rw [putPort_one one, atPort_one next]
  have many : s.queues.val.length ≠ 1 := by simpa [Row.layout_length, row] using one
  have after := next_port found update
  rw [atPort_eq after]
  refine row_install found after one phys (by rw [update, List.map_set]) rfl rfl ?_ rfl rfl ?_
  · simp only [counter, size, many, ↓reduceIte, Kept.writeByte_same]
  · intro i ne p t before later
    rw [update, List.getElem?_set_ne ne, before] at later
    cases later
    rw [same]

theorem port_idle (found : s.queues.val[j]? = some q)
    (update : u.queues.val = s.queues.val.set j { q with tx_ready_pending := false })
    (shape : u = { s with queues := u.queues }) :
    let r := row bits bytes orders net slot s
    row bits bytes orders net slot u =
      { r with ports := r.ports.set j { portRow bits slot q with wake := false } } := by
  obtain ⟨_, replies'⟩ := side_same found update rfl rfl
  have size : u.queues.val.length = s.queues.val.length := by simp [update]
  have rests : (row bits bytes orders net slot u).rest = (row bits bytes orders net slot s).rest := by
    refine Kept.ext_info (by rw [shape]; rfl) ?_ (by rw [shape]; rfl) (by rw [shape]; rfl)
      rfl rfl (by simp only [row, List.length_mapIdx, List.length_tail, size]) ?_
    · simp only [row, update, List.map_set]
      have got : (s.queues.val.map erase)[j]? = some (erase { q with tx_ready_pending := false }) := by
        rw [List.getElem?_map, found]; rfl
      obtain ⟨lt, at'⟩ := List.getElem?_eq_some_iff.mp got
      rw [← at', List.set_getElem_self]
    · intro i le
      have := (List.getElem?_eq_some_iff.mp found).1
      simp only [row, List.length_mapIdx, List.length_tail] at le
      have inside : i < s.queues.val.length := by omega
      have hit := List.getElem?_eq_getElem inside
      by_cases eq : j = i
      · subst i
        rw [info_at found, info_at (next_port found update), replies']; rfl
      have next : u.queues.val[i]? = some s.queues.val[i] := by rw [update, List.getElem?_set_ne eq]; exact hit
      rw [info_at hit, info_at next, replies']
  refine Row.mk.injEq .. |>.mpr ?_
  exact ⟨by simp only [row, update, List.map_set]; rfl, by rw [shape]; rfl, by rw [shape]; rfl, rests⟩

theorem StartedAt.rest (F : StartedAt j true x y slot s q q' egress i payload e target)
    (found : s.queues.val[j]? = some q) (update : u.queues.val = s.queues.val.set j q')
    (shape : u = { s with queues := u.queues }) (unique : (lineOf q).Nodup)
    (other : OtherOrders x y slot j)
    (start : policy.start (localPort bits x slot j s) (seenIn x (lineOf q)) i parent =
      { leaving (localPort bits x slot j s) (seenIn x (lineOf q)) i with
        bytes := counter s j y.switch_queue_bytes.val[slot]?, queues := [erase q']
        order := orderAt y.switch_pfc_orders slot j }) :
    let r := row bits x.switch_queue_bytes x.switch_pfc_orders x.image slot s
    let n := row bits y.switch_queue_bytes y.switch_pfc_orders x.image slot u
    let k := policy.start (atPort r j) (seenIn x (lineOf q)) i parent
    n.rest = putPort r j k ∧ atPort n j = k := by
  obtain ⟨_, replies'⟩ := side_same found update F.records F.options
  have phys := congrArg image.SwitchState.physical_switch shape
  have arrived := congrArg image.SwitchState.arrived_packets shape
  have dropped := congrArg image.SwitchState.dropped_packets shape
  have size : u.queues.val.length = s.queues.val.length := by simp [update]
  have left : lineOf q' = (lineOf q).eraseIdx i := by rw [lineOf, F.left, ← List.eraseIdx_map]
  have wait : (lineOf q)[i]? = some (e.sourceTime, { e.descriptor with ecn_marked := false }).2.id.val := by
    simp only [F.named]; exact F.position
  have local' : atPort (row bits y.switch_queue_bytes y.switch_pfc_orders x.image slot u) j =
      policy.start (localPort bits x slot j s) (seenIn x (lineOf q)) i parent := by
    rw [start, atPort_eq (next_port found update)]
    unfold localPort
    rw [atPort_eq found]
    simp only [leaving, F.seen, Option.join_some, phys, arrived, dropped, F.records, replies', counter, size]
    unfold lineOf at left
    rw [left]
    congr 1
    · exact HostArm.shown_erase (packet := (e.sourceTime, { e.descriptor with ecn_marked := false })) wait unique (fun _ _ => rfl)
    · exact HostArm.visible_erase (packet := (e.sourceTime, { e.descriptor with ecn_marked := false })) wait unique (fun _ _ => rfl)
  refine ⟨row_replace_at found update phys replies' (fun i ne => other slot i (fun h => ne h.2.symm)) ?_ local', local'⟩
  rcases F.bytes with ⟨_, v, b, b', v', read, at', _, write, bytes'⟩ | ⟨_, eq, _⟩
  · have after : y.switch_queue_bytes.val[slot]? = some v' := by
      rw [bytes', List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
    exact .inr ⟨_, _, _, _, read, after, at', write⟩
  · exact .inl (by rw [eq])

end DispatchProof.SwitchReady
