import Proof.Dcqcn.Reservation
import Proof.Dcqcn.InventorySpec

/-! The inventory at a cut. Lists retain order and multiplicity. The
read-only membership callbacks are the two sets maintained by the
validator. The append callback reads the original descriptor by index. -/

namespace DcqcnProof.Scan

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open PfcControl.Validated (at_index increment)

abbrev Table := Slice PacketDescriptor
abbrev Membership := PayloadId → Bool

def member : core.ops.function.Fn Membership PayloadId Bool :=
  ⟨⟨⟨fun f id => ok (f id)⟩, fun f id => ok (f id, f)⟩, fun f id => ok (f id)⟩

def read : core.ops.function.Fn Table Usize PacketDescriptor :=
  ⟨⟨⟨Slice.index_usize⟩, fun ps i => do let p ← ps.index_usize i; ok (p, ps)⟩, Slice.index_usize⟩

def append (initial : Table) : core.ops.function.FnMut (List PacketDescriptor) Usize Unit :=
  ⟨⟨fun _ _ => ok ()⟩, fun ps i => do
    let p ← initial.index_usize i
    ok ((), ps ++ [p])⟩

/-- A blocked pacing tick owns an unissued descriptor just as a scheduled
one does. Frozen senders have no reservation in the exclusion set. -/
theorem pending_payload (g : FlowGeneratorState) (d : DcqcnGenerator) (kind : g.kind = .Dcqcn d) :
    pending_emission_payload g = ok
      (if DcqcnHostSpec.pending (SourceProof.next g.next_emission)
       then some g.next_emission.payload else none) := by
  cases hs : g.next_emission.status <;>
    simp [pending_emission_payload, SourceProof.status_eq, SourceProof.next, SourceProof.status,
      DcqcnHostSpec.pending, kind, hs, core.bool.Bool.then_some]

def issued (scheduled live : Membership) (p : PacketDescriptor) : Bool :=
  match p.kind with
  | .Pfc _ | .CreditReturn _ | .RocePacingTimer | .SwiftPacingTimer | .SwiftDrainTimer | .HpccPacingTimer => false
  | .TcpData _ => !scheduled p.id && live p.id
  | _ => !scheduled p.id

def residents (initial : Table) (scheduled live : Membership) :=
  initial.val.filter (issued scheduled live)

private theorem collect (initial : Table) (scheduled live : Membership) (before : List PacketDescriptor)
    (i : Usize) :
    inventory.executable_resident_packets_loop member member (append initial) initial
      scheduled live before i = ok (before ++ (initial.val.drop i.val).filter (issued scheduled live)) := by
  rw [inventory.executable_resident_packets_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  by_cases hi : i.val < initial.val.length
  case neg => simp [hi, List.drop_eq_nil_of_le (le_of_not_gt hi)]
  have get := at_index (xs := initial) (i := i) (List.getElem?_eq_getElem hi)
  obtain ⟨j, inc, val⟩ := increment i (hi.trans_le initial.length_ineq)
  have next := fun xs => collect initial scheduled live xs j
  rw [val] at next
  rw [List.drop_eq_getElem_cons hi, ite_eq_left hi, get, bind_ok]
  have push : (append initial).call_mut before i = ok ((), before ++ [initial.val[i.val]]) := by
    simp [append, get]
  generalize h : initial.val[i.val] = p at push ⊢
  have call (f : Membership) (id : PayloadId) : member.call f id = ok (f id) := rfl
  cases hk : p.kind <;>
    simp [hk, image.PacketKind.is_control_frame, image.PacketKind.is_timer_token, issued,
      call, push, inc, next, List.filter_cons] <;>
    cases hs : scheduled p.id <;> simp
  cases hl : live p.id <;> simp
termination_by initial.val.length - i.val
decreasing_by omega

/-- Every eligible occurrence, including data from an already frozen
sender, appears once in descriptor order. -/
theorem image_scan (initial : Table) (scheduled live : Membership) :
    inventory.executable_resident_packets member member (append initial) initial
      scheduled live [] = ok (residents initial scheduled live) := by
  simpa [inventory.executable_resident_packets, residents] using
    collect initial scheduled live [] 0#usize

theorem data_at_cut {initial : Table} {scheduled live : Membership} {p : PacketDescriptor}
    (data : p.kind = .Data) :
    p ∈ residents initial scheduled live ↔ p ∈ initial.val ∧ scheduled p.id = false := by
  simp [residents, issued, data]

end DcqcnProof.Scan
