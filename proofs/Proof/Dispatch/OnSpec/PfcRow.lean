import Proof.Dispatch.OnSpec.PfcEquipped
import Proof.Dispatch.OnSpec.PfcDiscipline

/-! # Port snapshots in the Rust state and the dispatch frame

One interval of the decoded row has precisely the queue, service
snapshot and pending wake of the Rust queue at that index. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {x : Rust} {before : MachineState Rows}
    {id slot j : Nat} {s : image.SwitchState} {q : image.SwitchQueueState} {v : View}

theorem local_row {w : Row Kept} {p : PortRow} (t : Table) (found : w.ports[j]? = some p) :
    let u := localAt (decode t w) j
    u.serviceQueue = p.queue ∧ u.privateState.waiting = waitingView t p ∧
      u.committedService = p.busy.toList ∧ u.privateState.serving = p.busy.toList.map t.serving ∧
      u.privateState.wake = p.wake ∧ u.privateState.rest = atPort w j := by
  dsimp only
  by_cases layout : w.layout = none
  · obtain ⟨z, sole⟩ := w.singleton layout
    cases List.mem_singleton.mp (show p ∈ [z] by rw [← sole]; exact List.mem_of_getElem? found)
    obtain ⟨ids, _, _, wake, busy, _⟩ := w.single sole
    rw [local_one (show (decode (R := Role SwitchReady.H) (k := .switch) t w).privateState.layout = none from layout)]
    exact ⟨ids, congrArg (List.map fun x => (t x).map Resident.seen) ids,
      busy, congrArg (List.map t.serving) busy, wake, (atPort_one layout j).symm⟩
  · have many : (decode (R := Role SwitchReady.H) (k := .switch) t w).privateState.layout =
        some w.ports := Row.layout_some layout
    rw [local_many many found, atPort, Row.layout_some layout]
    refine ⟨rfl, port_waiting found _, rfl, ?_, rfl, rfl⟩
    change servingAt w.ports j p (w.committed.map t.serving) = _
    rw [w.committed_eq]
    exact port_serving found t.serving

structure Snapshot (x : Rust) (q : image.SwitchQueueState) (v : View) : Prop where
  net : v.privateState.rest.net = x.image
  queues : v.privateState.rest.queues = [erase q]
  ids : v.serviceQueue = (waitingPackets q).map (·.val)
  copies : v.privateState.waiting = seenOf x (waitingPackets q)
  busy : v.committedService = (q.in_service.map (·.val)).toList
  serving : v.privateState.serving = v.committedService.map fun p => (packets x p).map (active x p)
  wake : v.privateState.wake = q.tx_ready_pending

theorem snapshot (config : PortConfig r) (sync : Synced r.image r.shape x before)
    (member : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes)
    (state : v = before.localState ⟨id, .switch, slot⟩)
    (read : x.switch_states.val[slot]? = some s) (found : s.queues.val[j]? = some q) :
    Snapshot x q (localAt v j) ∧ Telemetric r.HPCC q.pfc := by
  let w := SwitchArm.row r.values.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s
  have hit : w.ports[j]? = some (portRow r.values.sent slot q) := SwitchArm.port_read found
  have row : ((hostStorage r.values.sent).rows x .switch)[slot]? = some w := row_at read
  have index := sync.arena _ member
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at index
  obtain ⟨z, here, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ index)
  obtain rfl : w = z := Option.some.inj (row.symm.trans here)
  rw [state, ← eq]
  obtain ⟨ids, line, busy, services, wake, rest⟩ := local_row ((hostStorage r.values.sent).table x) hit
  have info : (atPort w j).queues = [erase q] ∧ (atPort w j).net = x.image :=
    ⟨(atPort_read found).1, (atPort_read found).2.1⟩
  refine ⟨⟨rest ▸ info.2, rest ▸ info.1, ids, ?_, busy, ?_, wake⟩, ?_⟩
  · rw [line, waitingView, portRow, List.map_map]; rfl
  · rw [services, busy]; rfl
  · have configured := sync.valid.2.2.2.1 w (List.mem_of_getElem? row) j _ hit
    rw [config.ported] at configured
    exact telemetric_unrecorded.mp (configured.2.1 _ info.1).2.1

end DispatchProof.OnSpec.Adaptive.Pause
