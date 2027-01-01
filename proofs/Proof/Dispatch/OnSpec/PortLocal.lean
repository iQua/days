import Proof.Dispatch.OnSpec.PortBounds
import Proof.Dispatch.OnSpec.SwitchQueue

/-! # The local view of one queue

A port sees the waiting packets in its own interval and, if busy, its
own service snapshot. Reservation bits are independent. The node owns
the cursor and packet counters. No assumption on flow control is used
to define a view. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady
open scoped HostArm

def waitingAt (ps : List PortRow) (j : Nat) (p : PortRow) (w : List Seen) : List Seen :=
  (w.drop (PortRow.offset ps j)).take p.queue.length

def servingAt (ps : List PortRow) (j : Nat) (p : PortRow) (b : List Seen) : List Seen :=
  (b.drop (PortRow.committed (ps.take j)).length).take p.busy.toList.length

def localView (st : RoleState Rows .switch) (ps : List PortRow) (j : Nat) (p : PortRow) : RoleState Rows .switch :=
  let v := st.privateState
  ⟨⟨p.wake, v.departed, v.cursor, waitingAt ps j p v.waiting, servingAt ps j p v.serving,
     v.rest.focus j, none⟩, p.queue, p.busy.toList, (p.queue ++ p.busy.toList).filter st.marked.contains⟩

variable {H M A Y : Type} {r : Setting H M A Y} {s : MachineState Rows} {x : Rust}
    {id slot j : Nat} {st : RoleState Rows .switch} {ps : List PortRow} {p : PortRow} {e : DaysExecutor.Event}

structure LocalPorts (r : Setting H M A Y) (t : Nat) (st : RoleState Rows .switch) (ps : List PortRow) : Prop where
  layout : st.privateState.layout = some ps
  many : st.privateState.rest.queues.length ≠ 1
  lengths : st.privateState.rest.queues.length = ps.length
  size : ps.length ≤ Usize.max
  aligned : Aligned st
  waiting : st.privateState.waiting.length = st.serviceQueue.length
  service : st.committedService = PortRow.committed ps
  serving : st.privateState.serving.length = st.committedService.length
  adaptive : Routing.adaptive r.net = true
  localPort : ∀ j p, ps[j]? = some p →
    let view := localView st ps j p
    Port t view ∧ Plain r.HPCC view.privateState.rest ∧
    ∀ q, view.privateState.rest.queues = [q] → QueueRole.Admitted q.drop_mark

theorem local_clock {t : Nat} (layout : st.privateState.layout = some ps)
    (found : ps[j]? = some p) (clock : ClockAt st) (past : BehindAt t st) (lined : LinedAt st)
    (single : ∃ q, (st.privateState.rest.focus j).queues = [q])
    (words : ∀ n ∈ p.queue, ∃ x : event.PayloadId, x.val = n) :
    Port t (localView st ps j p) := by
  simp only [ClockAt, BehindAt, LinedAt, EachPort, layout] at clock past lined
  exact ⟨single, clock j p found, past j p found, lined j p found, words, rfl⟩

/-- Only these parts of the driver configuration enter the local view.
    The port invariant already carries the checks on the discipline. -/
structure PortConfig (r : Setting H M A Y) : Prop where
  uncontrolled : Routing.Uncontrolled r.net
  alone : r.HPCC = true → r.SPRAY = false
  sprayed : r.net.spray.isSome = r.SPRAY
  ported : r.good = Ported r.HPCC r.TRIM r.image r.net
  nodes : r.net.nodes.val.map descriptor = r.image.nodes

theorem local_ports (config : PortConfig r) (sync : Synced r.image r.shape x s)
    (mem : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes) (pending : e ∈ s.pending)
    (layout : (s.localState ⟨id, .switch, slot⟩).privateState.layout = some ps) :
    LocalPorts r e.key.timeNs (s.localState ⟨id, .switch, slot⟩) ps := by
  have bounds := aligned sync mem
  obtain ⟨arena, _, _, _, real, good, _, _, ticking, _, lining, trace⟩ := sync
  have during : r.During x s := trace
  have at' := arena _ mem
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at at'
  obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  have configured := good R (List.mem_of_getElem? row)
  have read := layout
  rw [← eq] at read
  change R.layout = some ps at read
  have on : Routing.adaptive r.net = true := by
    rw [← during.still.image]
    cases mode : Routing.adaptive x.image with
    | false => cases (switch_layout real mode row).symm.trans read
    | true => rfl
  have quiet : r.HPCC = false := by
    obtain ⟨plan, is, _⟩ := Routing.adaptive_iff.mp on
    have sprayed : r.SPRAY = true := by rw [← config.sprayed, is]; rfl
    cases flag : r.HPCC with
    | false => rfl
    | true => cases sprayed.symm.trans (config.alone flag)
  have many := (bounds ps layout).2.1
  have ports := Option.some.inj ((Row.layout_some (r := R) (by rw [read]; nofun)).symm.trans read)
  subst ps
  change (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes
    x.switch_pfc_orders x.image))[slot]? = some R at row
  rw [List.getElem?_mapIdx] at row
  obtain ⟨w, here, rfl⟩ := Option.map_eq_some_iff.mp row
  have size : (s.localState ⟨id, .switch, slot⟩).privateState.rest.queues.length =
      (w.queues.val.map (portRow r.values.sent slot)).length := by
    rw [← eq]
    simp only [decode, SwitchArm.row, List.length_map]
  refine ⟨layout, fun one => many (size.symm.trans one), size, ?_, bounds, ?_, ?_, ?_, on, ?_⟩
  · simpa only [SwitchArm.row, List.length_map] using w.queues.property
  · rw [← eq]; exact List.length_map _
  · rw [← eq]; exact Row.committed_eq _
  · rw [← eq]; exact List.length_map _
  intro j p found
  have indexed := found
  have ready := configured j p found
  rw [config.ported, atPort] at ready
  erw [read] at ready
  change (w.queues.val.map (portRow r.values.sent slot))[j]? = some p at found
  rw [List.getElem?_map] at found
  obtain ⟨q, atQ, rfl⟩ := Option.map_eq_some_iff.mp found
  have one : ((s.localState ⟨id, .switch, slot⟩).privateState.rest.focus j).queues = [SwitchArm.erase q] := by
    rw [← eq]
    simp only [decode, SwitchArm.row, Kept.focus, List.getElem?_map, atQ, Option.map_some, Option.toList_some]
  obtain ⟨pfc, credit⟩ := unmonitored config.uncontrolled on during.still
    (List.mem_of_getElem? here) (List.mem_of_getElem? atQ)
  refine ⟨local_clock layout indexed
      (ticking.clocks _ mem) (ticking.past _ mem _ pending) (lining.1 _ mem) ⟨_, one⟩ ?_,
    ?_, fun z single => ?_⟩
  · intro n inside
    obtain ⟨v, _, equal⟩ := List.mem_map.mp inside
    exact ⟨v, equal⟩
  · simp only [Plain, localView, onCredit, SwitchReady.paused, one, SwitchArm.erase,
      pfcOf_unrecorded, creditOf_unrecorded, pfc, credit, quiet]
    exact ⟨rfl, rfl, trivial⟩
  · change ((s.localState ⟨id, .switch, slot⟩).privateState.rest.focus j).queues = [z] at single
    rw [← eq] at single
    exact (ready.2.1 _ single).1

end DispatchProof.OnSpec
