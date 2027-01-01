import Proof.Dispatch.SwitchGate
import Proof.Dispatch.ArrivalAt
import Proof.Dispatch.PortHead

/-! # Reading the selected port before admission

The address is the result of switch_port after the choice. Only a port
whose policy actually marks at entry needs a negative departure flag. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf)
open scoped HostArm

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}
  {HPCC TRIM : Bool} {x y : Rust} {s : RustTime.image.SwitchState}
  {slot i : Nat} {q : RustTime.image.SwitchQueueState} {R : Row Kept}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
  {a : Raw} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

def Admitting (image : SimulationImage (family (Role H))) (trim : Bool) (id : Nat) (k : Kept) : Prop :=
  ∀ q, k.queues = [q] → (trim = false → atDeparture q.drop_mark = none ∧ trimOf q.pfc = none) ∧
    ((tuningOf q).arrives = true → image.markAtDeparture id = false) ∧
    ∀ port, trimOf q.pfc = some port → ∃ t, image.trimming = some t ∧ t.sizeBytes = port.config.size_bytes.val

theorem Suited.admitting {id : Nat} {k : Kept} (suited : Suited image TRIM id k) :
    Admitting image TRIM id k := by
  intro q queues
  obtain ⟨plain, marks, cuts⟩ := suited q queues
  refine ⟨plain, fun arrives => ?_, cuts⟩
  rw [marks]
  cases kind : q.drop_mark <;> simp [tuningOf, kind, atDeparture] at arrives ⊢

theorem admitting {node : NodeDescriptor} (tuned : Tuned image net TRIM) (still : HostArm.Still net x)
    (mem : node ∈ image.nodes) (switch : node.kind = .switch)
    (read : x.switch_states.val[node.stateSlot]? = some s) (found : s.queues.val[i]? = some q)
    {k : Kept} (queues : k.queues = [erase q]) :
    Admitting image TRIM node.id k := by
  intro q' eq
  cases List.singleton_inj.mp (eq.symm.trans queues)
  have wires : (HostArm.wires net.switch_states.val)[node.stateSlot]? = some (HostArm.wiresOf s.queues.val) := by
    rw [← still.switches, HostArm.wires, List.getElem?_map, read]; rfl
  have at' : ((erase q).egress_link, (erase q).pfc.isSome, tuningOf (erase q)) ∈ HostArm.wiresOf s.queues.val := by
    rw [tuningOf_erase]
    exact List.mem_map.mpr ⟨q, List.mem_of_getElem? found, by simp [erase]⟩
  have here := List.mem_of_getElem? wires
  refine ⟨fun off => ?_, (tuned.points node mem switch _ wires).2 _ at', fun port which => ?_⟩
  · obtain ⟨a, b, _⟩ := tuned.plain off _ here _ at'
    exact ⟨by simpa [tuningOf] using a, by simpa [tuningOf] using b⟩
  · exact tuned.cuts _ here _ at' _ (by simp only [tuningOf, which, Option.map_some])

theorem at_queue {sprayed : Bool} {course : Course} {parent : Event}
    (before : AtQueue net fix x a slot R e) (choice : ArrivalChoice sprayed net course parent x y) :
    AtQueue net fix y a slot R e := by
  obtain ⟨_, rfl⟩ := choice.frame
  exact ⟨before.old, before.unique, before.absent, before.kind, before.phase, before.stored,
    before.id, before.alive, before.sent, before.bit, before.known, before.record⟩

theorem no_records {control : Option RustTime.image.SwitchLinkControl}
    (none' : intOf control = none) : recordsOf control = [] := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _ | _, _⟩) <;>
    simp [intOf, recordsOf] at none' ⊢

/-- The private state of a single port without a second copy of the rest of the node. -/
abbrev localPort (bits : SentBits) (x : Rust) (slot i : Nat) (s : RustTime.image.SwitchState) :=
  atPort (row bits x.switch_queue_bytes x.switch_pfc_orders x.image slot s) i

structure FacingAt (HPCC : Bool) (fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath))
    (x : Rust) (a : Raw) (slot i : Nat) (s : RustTime.image.SwitchState)
    (q : RustTime.image.SwitchQueueState) (e : StoreSpec.Entry RustTime.image.PacketDescriptor) : Prop where
  before : AtQueue x.image fix x a slot (row fix.sent x.switch_queue_bytes x.switch_pfc_orders x.image slot s) e
  solo : HPCC = true → s.queues.val.length = 1
  absent : a.payload.val ∉ (waitingPackets q).map (·.val) ++ (q.in_service.map (·.val)).toList
  named : Named x ((waitingPackets q).map (·.val))
  lines : Lines (localPort fix.sent x slot i s) s.next_origin_seq.val (seenIn x ((waitingPackets q).map (·.val)))
  clock : Clock (localPort fix.sent x slot i s) ((waitingPackets q).map (·.val) ++ (q.in_service.map (·.val)).toList)
    (seenIn x ((waitingPackets q).map (·.val)) ++ onWire x (q.in_service.map (·.val)).toList)
  behind : ∀ wfq, wfqOf (localPort fix.sent x slot i s) = some wfq → wfq.last_updated_ns.val ≤ a.key.time_ns.val
  record : recordIn (recordsOf q.pfc) a.payload.val = (fix.carried a.payload.val a.target.val).1 ∧
    replyIn (replies s) a.payload.val = (fix.carried a.payload.val a.target.val).2

theorem focused {good : Kept → Prop}
    (before : AtQueue x.image fix x a slot R e)
    (ports : PerPort good a.key.time_ns.val ((hostStorage fix.sent).table x) R)
    (read : x.switch_states.val[slot]? = some s) (found : s.queues.val[i]? = some q)
    (solo : HPCC = true → s.queues.val.length = 1)
    (knows : ∀ k, good k → ∀ v, k.queues = [v] → Telemetric HPCC v.pfc) :
    FacingAt HPCC fix x a slot i s q e := by
  obtain rfl := Option.some.inj ((row_at read).symm.trans before.old)
  have local' := ports _ _ (port_read found)
  have first : ∃ head, s.queues.val[0]? = some head :=
    ⟨_, List.getElem?_eq_getElem (Nat.lt_of_le_of_lt (Nat.zero_le i) (List.getElem?_eq_some_iff.mp found).1)⟩
  obtain ⟨head, front⟩ := first
  have same : recordsOf q.pfc = recordsOf head.pfc := by
    cases hp : HPCC with
    | true =>
      obtain ⟨rfl, _⟩ := SwitchArm.lone (solo hp) found
      rw [Option.some.inj (found.symm.trans front)]
    | false =>
      have clear {j : Nat} {v : RustTime.image.SwitchQueueState} (port : s.queues.val[j]? = some v) :
          recordsOf v.pfc = [] :=
        no_records (telemetric_unrecorded.mp (knows _ (ports _ _ (port_read port)).configured _
          (atPort_read port).1) hp)
      rw [clear front, clear found]
  refine ⟨before, solo, ?_, ?_, local'.lined, local'.clock, local'.past, ?_⟩
  · intro h
    apply before.absent
    rw [Row.wire, Row.committed_eq]
    refine List.mem_append.mpr ((List.mem_append.mp h).imp (port_mem (port_read found)) ?_)
    intro busy
    exact PortRow.committed_iff.mpr ⟨_, List.mem_of_getElem? (port_read found), by simpa [portRow, Option.map_eq_some_iff] using busy⟩
  · have names := local'.clock.named
    rw [List.map_append, List.map_append] at names
    exact (List.append_inj names (by simp [waitingView])).1
  · rw [same, ← before.record]
    simp [HostArm.held, read, replies, List.head?_eq_getElem?, front, SideRecords.port]

end DispatchProof.SwitchArrive
