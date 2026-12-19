import Proof.Pfc.AdmissionClass
import Proof.Pfc.Host
import Proof.Pfc.Scan

/-! The host and switch use the same class lookup on resident packets.
Service uses the host rule in `Proof.Pfc.Host` and the controller mask
from `Proof.Pfc.Control`. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.image RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics

/-- Resident packets in physical order, each paired with its flow.
The callback reads the two descriptors, calls the extracted classifier
and widens the result. No packet's derived class or gate is assumed. -/
structure Resident {T : Type} (lookup : ClassRead T) (ctx : T)
    (left right : Slice PayloadId) (packets : List (FlowDescriptor × PacketDescriptor)) : Prop where
  ids : left.val ++ right.val = packets.map fun (_, d) => d.id
  allocated : packets.length ≤ Usize.max
  classes : ∀ x ∈ packets, x.1.priority.val < 8 ∧ x.1.feedback_priority.val < 8
  read : ∀ x ∈ packets, lookup.call ctx x.2.id = (do
    let c ← x.1.packet_priority x.2.kind
    ok (.Ok (core.convert.num.FromUsizeU8.from c)))

def waiter (x : FlowDescriptor × PacketDescriptor) : Waiting :=
  ⟨x.2.id.val, Admission.packetClass x.1 x.2.kind⟩

variable {T : Type} {lookup : ClassRead T} {ctx : T}
  {left right : Slice PayloadId} {packets : List (FlowDescriptor × PacketDescriptor)}

theorem Resident.rows (r : Resident lookup ctx left right packets) :
    Rows lookup ctx left right (packets.map waiter) := by
  constructor
  · simp [r.ids, Function.comp_def, waiter]
  · simpa using r.allocated
  · intro w mem
    obtain ⟨⟨f, d⟩, h, rfl⟩ := List.mem_map.mp mem
    have ⟨data, feedback⟩ := r.classes _ h
    obtain ⟨c, _, eq, _, which⟩ := Admission.packet_priority_refines f d.kind
    change Admission.packetClass f d.kind < 8
    rw [← eq]
    rcases which with rfl | rfl <;> assumption
  · intro w mem id same
    obtain ⟨⟨f, d⟩, h, rfl⟩ := List.mem_map.mp mem
    have ident : id = d.id := UScalar.eq_of_val_eq same
    obtain ⟨c, run, eq, _⟩ := Admission.packet_priority_refines f d.kind
    rw [ident, r.read _ h]
    exact ⟨core.convert.num.FromUsizeU8.from c, by simp [run],
      by rw [core.convert.num.FromUsizeU8.from_val_eq]; exact eq⟩

end PfcControl.Switch

namespace PfcControl.Host

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics

/-- The scan's position names the physically removed packet. The paused
prefix survives in order. When no packet qualifies, service cannot start. -/
theorem eligible_service {T : Type} {lookup : Switch.ClassRead T} {ctx : T}
    {left right : Slice PayloadId} {xs : List Waiting}
    {bits : Aeneas.Std.Array Bool 8#usize} {mask : Pfc.PauseMask}
    (queue : Switch.Rows lookup ctx left right xs) (paused : Switch.Mask bits mask) :
    ∃ hit reads, pfc.scan lookup left right bits ctx = ok (.Ok (hit, reads)) ∧
      match hit with
      | none => eligible mask xs = none ∧ ∀ w ∈ xs, ¬ Pfc.eligible mask w.priority
      | some (pos, id) => ∃ pre w post, eligible mask xs = some w ∧
          xs = pre ++ w :: post ∧ pos.val = pre.length ∧ id.val = w.payload ∧
          Pfc.eligible mask w.priority ∧ (∀ x ∈ pre, ¬ Pfc.eligible mask x.priority) ∧
          xs.eraseIdx pos.val = pre ++ post := by
  obtain ⟨hit, reads, run, first, _⟩ := Switch.scan_refines queue paused
  refine ⟨hit, reads, run, ?_⟩
  change hit.map _ = (eligible mask xs).map _ at first
  cases hit with
  | none =>
    have none : eligible mask xs = none := by
      cases e : eligible mask xs <;> simp_all
    exact ⟨none, by simpa [eligible, List.find?_eq_none] using none⟩
  | some pair =>
    obtain ⟨pos, id⟩ := pair
    cases get : eligible mask xs with
    | none => simp [get] at first
    | some w =>
      simp only [get, Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at first
      obtain ⟨free, pre, post, eq, blocked⟩ := List.find?_eq_some_iff_append.mp get
      have skipped : (pre.takeWhile fun x => !Pfc.eligible mask x.priority) = pre := by
        clear eq
        induction pre with
        | nil => rfl
        | cons x rest ih =>
          simp only [List.forall_mem_cons] at blocked
          simp [blocked.1, ih blocked.2]
      have len : pos.val = pre.length := by
        rw [first.1, eq, List.takeWhile_append, skipped]
        simp [free]
      refine ⟨pre, w, post, rfl, eq, len, first.2, free, ?_, ?_⟩
      · simpa using blocked
      · rw [len, eq, List.eraseIdx_append_of_length_le le_rfl]
        simp

end PfcControl.Host
