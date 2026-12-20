import Proof.Wfq.Frontier
import Proof.Pfc.AdmissionClass

/-! At startup the eligible queues come from an imported image, not
necessarily the empty state. A flow is required only on a monitored port.
Both linear searches keep the first match, even before uniqueness checks. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

abbrev Description := core.result.Result (PacketDescriptor × U8) ExecutionError

def findPacket (packets : List PacketDescriptor) (id : PayloadId) :=
  packets.find? (fun p => decide (p.id = id))

def findFlow (flows : List FlowDescriptor) (p : PacketDescriptor) :=
  flows.find? (fun f => decide (f.id = p.flow))

private theorem search (packets : Slice PacketDescriptor) (id : PayloadId) (i : Usize)
    (le : i.val ≤ packets.val.length) :
    ∃ j, wfq.lookup_loop0 packets id i = ok (id, j) ∧ j.val ≤ packets.val.length ∧
      packets.val[j.val]? = findPacket (packets.val.drop i.val) id := by
  rw [wfq.lookup_loop0.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    rename_i done
    exact ⟨i, rfl, le, by simp [findPacket, List.drop_eq_nil_of_le (le_of_not_gt done),
      List.getElem?_eq_none (le_of_not_gt done)]⟩
  case isTrue =>
    rename_i more
    have here := List.getElem?_eq_getElem more
    simp only [read_slice here, bind_ok, bne_iff_ne, List.drop_eq_getElem_cons more,
      findPacket, List.find?_cons]
    by_cases hit : packets.val[i.val].id = id
    · exact ⟨i, by simp [hit], le, by simp [hit]⟩
    · obtain ⟨k, add, inc⟩ := increment more
      obtain ⟨j, run, bounded, tail⟩ := search packets id k (by omega)
      rw [inc] at tail
      exact ⟨j, by simpa [hit, add] using run, bounded, by simpa [hit, findPacket] using tail⟩
termination_by packets.val.length - i.val
decreasing_by omega

def FlowAnswer (p : PacketDescriptor) (run : Result Description) : Option FlowDescriptor → Prop
  | none => run = ok (.Err (.UnknownFlow p.flow))
  | some f => ∃ c, run = ok (.Ok (p, c)) ∧ c.val = PfcControl.Admission.packetClass f p.kind

private theorem priority (flows : Slice FlowDescriptor) (p : PacketDescriptor) (j : Usize) :
    FlowAnswer p (wfq.lookup_loop1 flows p j) (findFlow (flows.val.drop j.val) p) := by
  rw [wfq.lookup_loop1.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    rename_i done
    rw [List.drop_eq_nil_of_le (le_of_not_gt done)]
    rfl
  case isTrue =>
    rename_i more
    simp only [read_slice (List.getElem?_eq_getElem more), bind_ok, List.drop_eq_getElem_cons more,
      findFlow, List.find?_cons]
    by_cases hit : flows.val[j.val].id = p.flow
    · obtain ⟨c, run, value, _⟩ :=
        PfcControl.Admission.packet_priority_refines flows.val[j.val] p.kind
      simp only [hit, ite_true, run, bind_ok]
      exact ⟨c, rfl, value⟩
    · obtain ⟨k, add, inc⟩ := increment more
      have tail := priority flows p k
      rw [inc] at tail
      simpa [hit, add, findFlow] using tail
termination_by flows.val.length - j.val
decreasing_by omega

def Answer (flows : List FlowDescriptor) (monitored : Bool) (id : PayloadId)
    (run : Result Description) : Option PacketDescriptor → Prop
  | none => run = ok (.Err (.UnknownPacket id))
  | some p =>
    if monitored then FlowAnswer p run (findFlow flows p)
    else run = ok (.Ok (p, 0#u8))

theorem lookup_refines (packets : Slice PacketDescriptor) (flows : Slice FlowDescriptor)
    (monitored : Bool) (id : PayloadId) :
    Answer flows.val monitored id (wfq.lookup packets flows monitored id)
      (findPacket packets.val id) := by
  obtain ⟨i, run, bound, result⟩ := search packets id 0#usize (Nat.zero_le _)
  rw [show (0#usize).val = 0 by rfl, List.drop_zero] at result
  simp only [wfq.lookup, run, bind_ok, uncurry, ← result]
  by_cases done : i = packets.len
  · have eq : i.val = packets.val.length := by rw [done, Slice.len_val, Slice.length]
    rw [ite_eq_left done, List.getElem?_eq_none eq.ge]
    rfl
  · have more : i.val < packets.val.length := by
      rw [UScalar.eq_equiv, Slice.len_val, Slice.length] at done
      omega
    have here := List.getElem?_eq_getElem more
    simp only [ite_eq_right done, read_slice here, bind_ok, here, Answer]
    cases monitored
    · rfl
    · simpa using priority flows packets.val[i.val] 0#usize

/-- Imported descriptors and priorities are identified by the image, not
by an assumption about the result of the extracted lookup. -/
def Located (packets : List PacketDescriptor) (flows : List FlowDescriptor) (monitored : Bool)
    (id : PayloadId) (p : PacketDescriptor) (classNo : Nat) : Prop :=
  findPacket packets id = some p ∧
    if monitored then ∃ f, findFlow flows p = some f ∧ PfcControl.Admission.packetClass f p.kind = classNo
    else classNo = 0

theorem Located.read {packets : Slice PacketDescriptor} {flows : Slice FlowDescriptor}
    {monitored : Bool} {id : PayloadId} {p : PacketDescriptor} {classNo : Nat}
    (located : Located packets.val flows.val monitored id p classNo) :
    p.id = id ∧ ∃ c, wfq.lookup packets flows monitored id = ok (.Ok (p,c)) ∧ c.val = classNo := by
  have run := lookup_refines packets flows monitored id
  have foundPacket := List.find?_some located.1
  have same : p.id = id := of_decide_eq_true foundPacket
  refine ⟨same, ?_⟩
  rw [located.1, Answer] at run
  have found := located.2
  split at found
  · rename_i yes
    obtain ⟨f, present, priority⟩ := found
    rw [ite_eq_left yes, present, FlowAnswer] at run
    rw [← priority]
    exact run
  · rename_i no
    rw [ite_eq_right no] at run
    exact ⟨0#u8, run, found.symm⟩

end WfqProof
