import Proof.Local.Departure
import Proof.Dispatch.NsccStamp

/-! # Time and observation of an NSCC acknowledgment at both copies of the host -/

namespace LocalProof

open Aeneas Aeneas.Std RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (AfterStamp nsccAck nsccWrite nsccNotes nsccKind)
open StoreProof (StoreInv payloadOf specOf storeView)

variable {n : Node} {A : Owned} {o : State × State} {g l x y : State} {p : event.PayloadId} {now : U64}

theorem nscc_header {on : Bool} {e : Entry} {q : Nat} (here : packets x q = some e)
    (stamp : AfterStamp on now (some q) x y) :
    HeaderWrite (nsccWrite on now) q e x y := by
  refine ⟨stamp.alone, stamp.store, stamp.lengths, ?_⟩
  rw [stamp.table]
  funext i
  by_cases eq : i = q
  · subst i; simp [here]
  · simp [eq, Ne.symm eq]

theorem nscc_written {on : Bool} {d : Packet} :
    nsccAck on (nsccWrite true now d).kind = nsccAck on d.kind := by
  simp only [nsccWrite]
  cases d.kind <;> try rfl
  simp only [nsccKind, ite_true]
  split <;> rfl

theorem nscc_near {a b : Packet} (h : Near a b) : Near (nsccWrite true now a) (nsccWrite true now b) := by
  obtain ⟨e, rfl, i⟩ := h; exact ⟨e, rfl, i⟩

theorem nscc_sprays {net : image.SimulationImage} {d : Packet} :
    HostArm.sprays net (nsccWrite true now d) = HostArm.sprays net d ∧
    SwitchArm.ordinaryReply net (nsccWrite true now d) = SwitchArm.ordinaryReply net d := by
  unfold HostArm.sprays SwitchArm.ordinaryReply
  have h := HostArm.nscc_alike true now d
  rw [h.choice, h.flow, h.falcon, h.forward]; exact ⟨rfl, rfl⟩

theorem nscc_uncut {s : U32} {d : Packet} :
    uncut s (nsccWrite true now d) = nsccWrite true now (uncut s d) := by
  obtain ⟨id, flow, size, bit, kind⟩ := d
  cases kind <;> try rfl
  case RoceTrimmed => by_cases zero : s = 0#u32 <;> simp only [uncut, nsccWrite, nsccKind, zero, ite_true, ite_false]
  case RoceNsccAck h =>
    have same : uncut s ⟨id, flow, size, bit, .RoceNsccAck h⟩ = ⟨id, flow, size, bit, .RoceNsccAck h⟩ := rfl
    rw [same]
    simp only [nsccWrite, nsccKind, ite_true]
    split <;> rfl

/-- Each copy records the same new header, including when Full observation
    inserts an entry for a packet that had none. -/
theorem Twin.nscc {e f} (T : Twin n A o g l) (st : A.stamped p.val) (own : ¬A p.val)
    (hereG : packets g p.val = some e) (hereL : packets l p.val = some f)
    (alike : e.descriptor = f.descriptor) (ack : nsccAck true e.descriptor.kind = true)
    (one : AfterStamp true now (some p.val) g x) (two : AfterStamp true now (some p.val) l y) :
    Twin n A o x y ∧ ∃ e f, packets x p.val = some e ∧ packets y p.val = some f ∧ e.descriptor = f.descriptor := by
  have left := nscc_header hereG one
  have right := nscc_header hereL two
  refine T.write_header (p := p) nscc_near nscc_uncut nscc_sprays st own hereG hereL alike left right ?_
  have a := (one.action rfl hereG).2.2
  have b := (two.action rfl hereL).2.2
  rw [← alike] at b
  simp only [nsccNotes, ack, ite_true] at a b
  refine T.books.wrote (.noted (.refl _)) a b (.inr (.inr ?_)) ?_
  · have named : e.descriptor.id = p := by
      unfold packets specOf at hereG
      obtain ⟨r, entry, rfl⟩ := Option.map_eq_some_iff.mp hereG
      exact UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ T.store _ r entry)
    change packets y e.descriptor.id.val ≠ none
    simp [named, right.table]
  · intro q gone
    rw [right.table] at gone; dsimp only at gone
    split at gone <;> first | cases gone | exact gone

end LocalProof
