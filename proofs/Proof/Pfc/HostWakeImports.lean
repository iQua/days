import Proof.Pfc.HostWakeSource
import Proof.Pfc.ValidatedCheckpoint

/-! Account for the imported controls from the ungrouped command
journal. A delivery prefix may leave commands undelivered and may
interleave classes in any order. -/

namespace PfcControl.HostWake

open Aeneas Aeneas.Std Result RustTime.image RustTime.validate.control
open Validated

abbrev Table := Address → Option PfcIngressState

/-- The imported occurrences at the receiver are distinct members of
the checkpoint input, on their original lanes. -/
def Imported (table : Table) (xs : List Item) (raw : List Command) : Prop :=
  ∃ seen rest, List.Forall₂ (fun (x : Item) (c : Command) =>
    Threshold.FrameView c.1 c.2 x.frame ∧
      ∀ m, table (address c) = some m → m.control_channel_index.val = x.lane)
    (xs.filter fun x => x.parent.isNone) seen ∧ (seen ++ rest).Perm raw

def polarity (pause : Bool) : Bool → Bool := if pause then id else (!·)

def oldAt (i : Nat) (pause : Bool) (x : Item) : Bool :=
  (x.lane == i && polarity pause x.frame.header.pause) && x.parent.isNone

private def inLane (table : Table) (i : Nat) (pause : Bool) (c : Command) : Bool :=
  (table (address c)).any fun m => m.control_channel_index.val == i && polarity pause c.2.pause

variable {table : Table} {xs : List Item} {raw : List Command}

/-- The two counts are pure occurrence counts, including duplicates. -/
private theorem Imported.subset (delivered : Imported table xs raw)
    (declared : ∀ c ∈ raw, Declared table c) (i : Nat) (bit : Bool) :
    (xs.filter (oldAt i bit)).length ≤ (raw.filter (inLane table i bit)).length := by
  obtain ⟨seen, rest, frames, subset⟩ := delivered
  have all : ∀ c ∈ seen, Declared table c := fun c hc =>
    declared _ (subset.mem_iff.mp (List.mem_append_left _ hc))
  let hit := fun x : Item => x.lane == i && polarity bit x.frame.header.pause
  have equal : ((xs.filter fun x => x.parent.isNone).filter hit).length =
      (seen.filter (inLane table i bit)).length := by
    clear subset
    generalize (xs.filter fun x => x.parent.isNone) = arrivals at frames ⊢
    induction frames with
    | nil => rfl
    | @cons x c tail cs h _ ih =>
      obtain ⟨m, atKey, _⟩ := all c (.head _)
      have same : hit x = inLane table i bit c := by
        simp [hit, inLane, atKey, h.2 m atKey, ← h.1.header]
      rw [List.filter_cons, List.filter_cons, same]
      have tailEq := ih (fun a ha => all a (.tail _ ha))
      split
      · rw [List.length_cons, List.length_cons, tailEq]
      · exact tailEq
  rw [List.filter_filter] at equal
  rw [← (subset.filter (inLane table i bit)).length_eq, List.filter_append, List.length_append]
  exact le_trans (le_of_eq equal) (Nat.le_add_right _ _)

/-- Adding a command never shortens a class. If it belongs to a class
in the sweep, that one additional occurrence is included in the sum. -/
private theorem flat_step {f g : Nat → List Bool} {test : Bool → Bool} (ps : List Nat)
    (mono : ∀ p, ((f p).filter test).length ≤ ((g p).filter test).length)
    (extra : Bool)
    (hit : extra → ∃ p ∈ ps, ((f p).filter test).length < ((g p).filter test).length) :
    ((ps.flatMap f).filter test).length + extra.toNat ≤ ((ps.flatMap g).filter test).length := by
  induction ps generalizing extra with
  | nil => cases extra <;> simp_all
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append]
    by_cases more : ((f p).filter test).length < ((g p).filter test).length
    · have tail := ih false (by simp)
      cases extra <;> simp at tail ⊢ <;> omega
    · have tail := ih extra (by
        intro on
        obtain ⟨q, member, grows⟩ := hit on
        rcases List.mem_cons.mp member with rfl | later
        · contradiction
        · exact ⟨q, later, grows⟩)
      have same := mono p
      omega

private theorem by_class (declared : ∀ c ∈ raw, Declared table c) (i : Nat) (bit : Bool) :
    (raw.filter (inLane table i bit)).length ≤
      ((commands (pendingBits table raw) (i % 2^32)).filter (polarity bit)).length := by
  induction raw with
  | nil => simp
  | cons c tail ih =>
    obtain ⟨m, atKey, priority, _⟩ := declared c (.head _)
    have rest := ih (fun a ha => declared a (.tail _ ha))
    have grow : ((commands (pendingBits table tail) (i % 2^32)).filter (polarity bit)).length +
        (inLane table i bit c).toNat ≤
        ((commands (pendingBits table (c :: tail)) (i % 2^32)).filter (polarity bit)).length := by
      apply flat_step
      · intro p
        unfold pendingBits
        split_ifs <;> try exact le_rfl
        unfold assignments
        rw [List.filter_cons]
        split
        · rw [List.map_cons, List.filter_cons]
          split <;> simp
        · exact le_rfl
      · intro on
        simp only [inLane, atKey, Option.any_some, Bool.and_eq_true, beq_iff_eq] at on
        refine ⟨c.2.priority.val, List.mem_range.mpr priority, ?_⟩
        have hl : m.control_channel_index.val < 2^UScalarTy.U32.numBits := by scalar_tac
        have hp : c.2.priority.val < 2^UScalarTy.U8.numBits := by scalar_tac
        have lane : UScalar.ofNatCore (ty := .U32) _ hl = m.control_channel_index :=
          (UScalar.eq_equiv _ _).mpr (UScalar.ofNatCore_val_eq hl)
        have prio : UScalar.ofNatCore (ty := .U8) _ hp = c.2.priority :=
          (UScalar.eq_equiv _ _).mpr (UScalar.ofNatCore_val_eq hp)
        rw [← on.1, Nat.mod_eq_of_lt (show m.control_channel_index.val < 2^32 from hl)]
        simp only [pendingBits, dite_eq_left hl, dite_eq_left hp, lane, prio]
        simp [assignments, belongs, atKey, on.2]
    rw [List.filter_cons]
    cases hit : inLane table i bit c <;> simp [hit] at grow rest ⊢ <;> omega

theorem Imported.count {I S : Type} {ops : Actions S} {log : Log ops} {index : Index I}
    {ctx : I} {initial final : S}
    (delivered : Imported table xs raw) (journal : Journal log index ctx table initial final raw)
    (i : Nat) (bit : Bool) :
    (xs.filter (oldAt i bit)).length ≤
      ((commands (pendingBits table raw) (i % 2^32)).filter (polarity bit)).length := by
  have declared := (Validated.imported log journal.lookup journal.run).1
  exact (delivered.subset declared i bit).trans (by_class declared i bit)

end PfcControl.HostWake
