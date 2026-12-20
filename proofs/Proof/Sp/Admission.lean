import Proof.Sp.Mark
import Proof.Pfc.ScopeFirst
import Proof.Pfc.AdmissionClass

/-! The M4 admission rule for the kind-free SP stream. A monitored reverse
switch on a split flow cannot also carry data, generic feedback still to
be served there, or a data-class transmission already in progress. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.validate.sp
open alloc.vec (Vec)
open PfcControl.Admission (packetClass)

abbrev Monitor (S : Type) :=
  core.ops.function.Fn S LinkId (Option (Option PacketDescriptor))

abbrev Slots := LinkId → Option (Option PacketDescriptor)

/-- Outer none denotes another discipline or an unmonitored egress.
An unrelated transmission is irrelevant to this flow. -/
def serving (f : FlowDescriptor) (busy : Option PacketDescriptor) : Option Nat :=
  match busy with
  | none => none
  | some d => if d.flow = f.id then some (packetClass f d.kind) else none

def Safe (f : FlowDescriptor) (slots : Slots) (starts : List Nat) (hop : Nat)
    (link : LinkId) : Prop :=
  ∀ busy ∈ slots link, SpSpec.reserved f.priority.val f.feedback_priority.val
    (f.route.val.map UScalar.val) starts hop link.val (serving f busy)

/-- Only hop zero leaves the host. Repeated directed links are quantified
by occurrence. This includes the entire still-selectable suffix. -/
def ReservedFrom (f : FlowDescriptor) (slots : Slots) (starts : List Nat) (start : Nat) : Prop :=
  ∀ j, start ≤ j → ∀ h : j < f.reverse_route.val.length, Safe f slots starts j f.reverse_route.val[j]

variable {S : Type} {read : Monitor S} {ctx : S} {f : FlowDescriptor}
  {bits : Slice Bool} {slots : Slots} {starts : List Nat} {first : Usize}

structure Reverse (f : FlowDescriptor) (bits : Slice Bool) (read : Monitor S)
    (ctx : S) (slots : Slots) : Prop where
  directed : ∀ l ∈ f.reverse_route.val, l.val < bits.val.length
  lookup : ∀ j, 1 ≤ j → ∀ h : j < f.reverse_route.val.length,
    read.call ctx f.reverse_route.val[j] = ok (slots f.reverse_route.val[j])

private theorem safe_iff (split : f.feedback_priority ≠ f.priority)
    (minimum : ∀ i < Usize.max, first.val ≤ i ↔ ∃ k ∈ starts, k ≤ i)
    (link : LinkId) (hop : Usize) (small : hop.val < Usize.max)
    {busy : Option PacketDescriptor} (matched : slots link = some busy) :
    Safe f slots starts hop.val link ↔
      link.val ∉ f.route.val.map UScalar.val ∧ hop.val < first.val ∧
      ∀ d ∈ busy, d.flow = f.id → packetClass f d.kind ≠ f.priority.val := by
  have diff : f.priority.val ≠ f.feedback_priority.val :=
    fun eq => split (UScalar.eq_of_val_eq eq.symm)
  have prior : (∀ k ∈ starts, hop.val < k) ↔ hop.val < first.val := by
    rw [← Nat.not_le, minimum _ small]
    simp
  simp only [Safe, matched, Option.mem_def, Option.some.injEq, forall_eq', SpSpec.reserved,
    diff, false_or, prior]
  cases busy with
  | none => simp [serving]
  | some d =>
    obtain ⟨c, _, val, _, hc⟩ := PfcControl.Admission.packet_priority_refines f d.kind
    by_cases same : d.flow = f.id
    · rcases hc with rfl | rfl <;> simp [serving, same, ← val, diff, Ne.symm diff]
    · simp [serving, same]

private theorem reverse_from (split : f.feedback_priority ≠ f.priority)
    (marks : Marks bits f.route.val) (shape : Reverse f bits read ctx slots)
    (minimum : ∀ i < Usize.max, first.val ≤ i ↔ ∃ k ∈ starts, k ≤ i)
    (hop : Usize) (positive : 1 ≤ hop.val) :
    ∃ out, ambiguous_loop read f bits first ctx hop = ok out ∧
      (out = none ↔ ReservedFrom f slots starts hop.val) := by
  rw [ambiguous_loop.eq_def]
  simp only [UScalar.lt_equiv, Vec.len_val, alloc.vec.Vec.length]
  split
  case isFalse done =>
    refine ⟨none, rfl, iff_of_true rfl ?_⟩
    intro j hj h
    omega
  case isTrue inside =>
    let link := f.reverse_route.val[hop.val]
    have small : hop.val < Usize.max := Nat.lt_of_lt_of_le inside f.reverse_route.len_ineq
    have inTable := shape.directed link (List.getElem_mem inside)
    have raw : read.call ctx link = ok (slots link) := shape.lookup _ positive inside
    obtain ⟨l, get, eq⟩ := Protocols.success (Vec.index_usize_spec f.reverse_route hop inside)
    obtain ⟨next, add, inc⟩ :=
      Protocols.success (Usize.add_spec (x := hop) (y := 1#usize) (by scalar_tac))
    change next.val = hop.val + 1 at inc
    obtain ⟨answer, tail, correct⟩ :=
      reverse_from split marks shape minimum next (by omega)
    have step : ReservedFrom f slots starts hop.val ↔
        Safe f slots starts hop.val link ∧ ReservedFrom f slots starts next.val := by
      constructor
      · exact fun h => ⟨h _ (Nat.le_refl _) inside, fun j hj => h j (by omega)⟩
      · rintro ⟨here, later⟩ j hj h
        by_cases atHop : j = hop.val
        · subst j; exact here
        · exact later _ (by omega) h
    simp only [Vec.index_slice_index, get, eq, bind_ok, raw, step, add, tail,
      show f.reverse_route.val[hop.val] = link from rfl]
    cases matched : slots link with
    | none => exact ⟨answer, rfl, by simp [Safe, matched, correct]⟩
    | some busy =>
      have safe := safe_iff split minimum link hop small matched
      simp only [lift, bind_ok, Slice.index_usize, Slice.getElem?_Usize_eq,
        link_cast bits.length_ineq inTable, marks _ inTable,
        ge_iff_le, UScalar.le_equiv, decide_eq_true_eq, safe]
      split
      · rename_i forward
        exact ⟨some link, rfl, by simp [forward]⟩
      rename_i reverse
      split
      · rename_i generic
        exact ⟨some link, rfl, by simp [Nat.not_lt.mpr generic]⟩
      rename_i early
      have before := Nat.lt_of_not_ge early
      cases busy with
      | none => exact ⟨answer, rfl, by simp [reverse, before, correct]⟩
      | some d =>
        obtain ⟨c, run, val, _⟩ := PfcControl.Admission.packet_priority_refines f d.kind
        by_cases same : d.flow = f.id
        · simp only [same, ↓reduceIte, run, bind_ok]
          split
          · rename_i data
            exact ⟨some link, rfl, by simp [same, ← val, data]⟩
          · rename_i other
            have ne : c.val ≠ f.priority.val := fun h => other (UScalar.eq_of_val_eq h)
            exact ⟨answer, rfl, by simp [reverse, before, same, ← val, ne, correct]⟩
        · exact ⟨answer, by simp [same], by simp [reverse, before, same, correct]⟩
termination_by f.reverse_route.val.length - hop.val
decreasing_by omega

/-- The generic suffix is obtained by M10's extracted resident scan.
No minimum or serving class is assumed. -/
theorem m4_refines {I P : Type} {scan : PfcControl.Scope.Iter I PacketDescriptor}
    {it : I} {packets : List PacketDescriptor} {location : PfcControl.Scope.Position P}
    {index : P} {pos : PayloadId → Usize}
    (split : f.feedback_priority ≠ f.priority) (marks : Marks bits f.route.val)
    (shape : Reverse f bits read ctx slots)
    (residents : PfcControl.Validated.Enumerates scan it packets)
    (positions : ∀ d ∈ packets, location.call index d.id = ok (pos d.id)) :
    ∃ start out, RustTime.validate.pfc.scope.first scan location it index = ok start ∧
      ambiguous read f bits start ctx = ok out ∧
      (out = none ↔ ReservedFrom f slots (PfcControl.Scope.starts pos packets) 1) := by
  obtain ⟨start, run, first⟩ := PfcControl.Scope.first_refines residents positions
  obtain ⟨out, check, correct⟩ := reverse_from split marks shape first 1#usize (by decide)
  exact ⟨start, out, run, check, correct⟩

/-- Both short circuits in the outer per-flow admission pass discharge
the rule without a scratch array or a resident scan. -/
theorem skip_m4 (skip : f.feedback_priority = f.priority ∨ f.reverse_route.val.length < 2) :
    ReservedFrom f slots starts 1 := by
  intro j pos h busy _
  rcases skip with same | short
  · exact Or.inl (by rw [same])
  · omega

/-- A complete split-flow check. Raw resident positions, link IDs and
monitor reads suffice. Clearing the scratch space preserves all cells,
including those shared by the next flow. -/
theorem check_m4 {I P : Type} {scan : PfcControl.Scope.Iter I PacketDescriptor}
    {it : I} {packets : List PacketDescriptor} {location : PfcControl.Scope.Position P}
    {index : P} {pos : PayloadId → Usize}
    (split : f.feedback_priority ≠ f.priority) (empty : Marks bits [])
    (bounds : ∀ link ∈ f.route.val, link.val < bits.val.length)
    (shape : Reverse f bits read ctx slots)
    (residents : PfcControl.Validated.Enumerates scan it packets)
    (positions : ∀ d ∈ packets, location.call index d.id = ok (pos d.id)) :
    ∃ marked start out reset,
      mark bits f.route.deref true = ok marked ∧
      RustTime.validate.pfc.scope.first scan location it index = ok start ∧
      ambiguous read f marked start ctx = ok out ∧
      (out = none ↔ ReservedFrom f slots (PfcControl.Scope.starts pos packets) 1) ∧
      mark marked f.route.deref false = ok reset ∧ reset.val = bits.val := by
  obtain ⟨marked, reset, set, exactSet, size, clear, clean⟩ :=
    mark_refines bits f.route.deref (by simpa [Vec.deref] using bounds) empty
  have next : Reverse f marked read ctx slots :=
    ⟨fun l h => by rw [size]; exact shape.directed l h, shape.lookup⟩
  obtain ⟨start, out, scanRun, reverseRun, correct⟩ :=
    m4_refines split (by simpa [Vec.deref] using exactSet) next residents positions
  exact ⟨marked, start, out, reset, set, scanRun, reverseRun, correct, clear, clean⟩

end SpProof
