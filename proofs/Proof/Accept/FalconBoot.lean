import Proof.Accept.FalconRows
import Proof.Dispatch.Admitted

/-! # Initial sender facts for the whole-run induction

The time against which a late timer was checked bounds every event of
the initial queue. The count of matching timeouts supplies a witness
even at a saved cut. The first-state branch has no timeout. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (flowOf receiversOf fixedOf)
open FalconProof (senderAt receiverAt)

variable {im : Image} {s : image.HostState} {g : image.FlowGeneratorState}
  {h : image.FalconHandle} {f : image.FlowDescriptor} {tx : falcon.FalconSender}
  {rx : falcon.FalconReceiver} {id : event.FlowId}


namespace FalconEnds

open OnSpec.Falcon
open Protocols

theorem earliest (scan : Nonempty (Scanned im.nodes.deref im.initial_events.deref))
    (e : event.Event) (mem : e ∈ im.initial_events.val) : (firstTime im).val ≤ e.key.time_ns.val := by
  obtain ⟨headers⟩ := scan
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem mem
  clear mem
  induction j with
  | zero =>
    simp [firstTime, List.head?_eq_getElem?, List.getElem?_eq_getElem lt]
  | succ j ih =>
    refine (ih (by omega)).trans ?_
    have ord := (headers.headers (j + 1) (by simpa [slice_val] using lt)).ordered
      (by omega) (by simp; omega)
    simp only [slice_val, Nat.add_sub_cancel] at ord
    rcases (show DaysExecutor.EventKey.lexLT _ _ from ord) with less | ⟨eq, _⟩
    · exact Nat.le_of_lt less
    · exact Nat.le_of_eq eq

variable {waits : Bool}

theorem Checked.covers (row : Checked im f g h tx rx waits)
    (idle : HostArm.Idle g) : HostArm.FalconCovered tx := by
  obtain ⟨_, _, start, _⟩ := row.start
  have free : waits = false := by
    cases waits
    · rfl
    · cases (FalconProof.waiting_blocked start).symm.trans idle
  have found : ∃ n, falcon.need tx = ok n ∧
      validate.card.status g.next_emission h.pacer_armed n im.stop_time_ns = ok (.Ok ()) := by
    by_cases silent : tx.window.next = 0#u64
    · obtain ⟨_, _, _, _, first⟩ := FalconProof.start_ran start
      obtain ⟨_, _, _, _, _, _, _, _, status⟩ := first silent
      exact status free
    · exact (row.later silent).1
  obtain ⟨n, need, status⟩ := found
  apply (HostArm.need_covered tx n need).mp
  unfold HostArm.Idle at idle
  cases n <;> cases arm : h.pacer_armed <;>
    simp [validate.card.status, idle, arm, CardProof.status_eq, CardProof.statusOf] at status ⊢

theorem Checked.agrees (row : Checked im f g h tx rx waits) (tag : g.kind = .Falcon h) :
    validate.falcon.timer_agrees h.timer_ns tx (firstTime im) im.stop_time_ns = ok true := by
  by_cases silent : tx.window.next = 0#u64
  · obtain ⟨_, _, start, _⟩ := row.start
    obtain ⟨⟨k, sends⟩, _, _, _, off⟩ := (start_passed (plb := none) start silent tag rfl).first
    obtain ⟨o, run, value⟩ := success (FalconProof.due_ns_spec sends)
    simp [FalconSpec.dueNs, FalconSpec.Sender.init, FalconSpec.tlpDueNs, FalconSpec.earliest] at value
    cases o with
    | none => simp [validate.falcon.timer_agrees, off, run]
    | some _ => cases value
  · exact (row.later silent).2

theorem Checked.initial (row : Checked im f g h tx rx waits) (tag : g.kind = .Falcon h)
    (scan : Nonempty (Scanned im.nodes.deref im.initial_events.deref)) : InitialSender im f.source g h tx := by
  obtain ⟨_, _, start, shape, rows⟩ := row.start
  refine ⟨(stream shape).1, bounded start shape rows, row.covers, ⟨firstTime im, earliest scan, row.agrees tag⟩, ?_⟩
  intro d arm
  obtain ⟨count, eq, one⟩ := row.timeout d arm
  have single : count = 1#u64 := by
    simpa [validate.falcon.timeout_count, lift, core.convert.num.FromU64Bool.from] using one
  have pos : 0 < im.initial_events.val.countP (matchesTimeout f.source h d) := by rw [← eq, single]; decide
  simpa [matchesTimeout] using List.countP_pos_iff.mp pos

end FalconEnds

theorem FalconRows.boot (rows : FalconRows im) (active : OnSpec.Falcon.Active im)
    (reservations : OnSpec.Attempts.Reservations im) (hosts : OnSpec.HostsStart im)
    (scan : Nonempty (Scanned im.nodes.deref im.initial_events.deref)) (sends : Sends im)
    (ids : validate.structure.flow_ids im.flows.deref = ok (.Ok ()))
    (lone : Lone im) (placing : Placing im) (routed : Routed im) : OnSpec.Falcon.Boot im := by
  refine ⟨reservations, hosts, ?_, ?_, rows.checked.receives lone placing routed⟩
  · obtain ⟨s, ms, g, mg, h, tag⟩ := active
    obtain ⟨i, slot⟩ := List.getElem?_of_mem mg
    obtain ⟨_, _, _, _, _, _, row⟩ := rows.pairs s ms i g slot h tag
    obtain ⟨_, _, start, _⟩ := row.start
    exact (OnSpec.Falcon.start_valid (plb := none) start rfl).2.2
  · intro n mn host s at' g mg h tag
    obtain ⟨i, slot⟩ := List.getElem?_of_mem mg
    obtain ⟨f, tx, rx, found, read, _, row⟩ := rows.pairs s (List.mem_of_getElem? at') i g slot h tag
    obtain ⟨f', source, id, pos, _⟩ := Senders.placed_at sends mn host at' slot
    have same := flow_found ids (List.mem_of_getElem? pos)
    rw [id] at same
    cases Option.some.inj (found.symm.trans same)
    rw [← source]
    exact ⟨tx, read, row.initial tag scan⟩

end DispatchProof.Accept
