import Proof.Roce.Prior

/-! Addition on the two sets of diagnostic counts is checked even
for an imported sender. The suffix can only spend alpha ticks after
the prefix. It cannot increase the number of rate instants. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (frozen)

def Combined (a b k : DcqcnAdvance) : Prop :=
  a.alpha_ticks + b.alpha_ticks = ok k.alpha_ticks ∧
  a.increase_fires + b.increase_fires = ok k.increase_fires ∧
  a.decrease_cuts + b.decrease_cuts = ok k.decrease_cuts ∧
  counts k = (counts a).add (counts b)

def Room (a : DcqcnAdvance) (n : Counts) : Prop :=
  a.alpha_ticks.val + n.alphaTicks ≤ maxU64 ∧ n.increaseFires = 0 ∧ n.decreaseCuts = 0

theorem combine_counts {a b : DcqcnAdvance} (room : Room a (counts b)) :
    ∃ k, Combined a b k := by
  obtain ⟨u, hu, vu⟩ := add64 (x := a.alpha_ticks) (y := b.alpha_ticks) room.1
  have fi : b.increase_fires.val = 0 := room.2.1
  have cut : b.decrease_cuts.val = 0 := room.2.2
  obtain ⟨v, hv, vv⟩ := add64 (x := a.increase_fires) (y := b.increase_fires)
    (by rw [fi, Nat.add_zero]; exact u64_le _)
  obtain ⟨w, hw, vw⟩ := add64 (x := a.decrease_cuts) (y := b.decrease_cuts)
    (by rw [cut, Nat.add_zero]; exact u64_le _)
  exact ⟨⟨u,v,w⟩, hu, hv, hw, by simp only [counts, Counts.add, vu, vv, vw]⟩

def suffix (v : Config) (s : State) (b : Nat) :=
  if b = 0 then (s, 0) else alphaThrough v s (b - 1)

private theorem available (a : DcqcnAdvance) (v : Config) (s : State) (now : U64)
    (h : a.alpha_ticks.val ≤ s.nextAlphaNs) :
    a.alpha_ticks.val + (suffix v s now.val).2 ≤ maxU64 := by
  have bound := u64_le now
  have init := u64_le a.alpha_ticks
  unfold suffix alphaThrough
  split
  · exact init
  split
  · exact init
  · rename_i active
    have cmp : ¬(now.val - 1 < s.nextAlphaNs ∨ s.nextAlphaNs = maxU64) := by simpa using active
    have lim := Nat.div_le_self (now.val - 1 - s.nextAlphaNs) v.alphaIntervalNs
    dsimp only
    omega

def applyEdge (finish : Bool) (v : Config) (s : State) (b : Nat) :=
  if finish then settle v s b else onFeedback v s b

theorem prefix_edge {r : RoceGenerator} {now : U64} {a : DcqcnAdvance} {c : DcqcnController}
    (prefixRun : Prior r now a c) (live : frozen r = false) (finish : Bool) :
    let first := applyEdge finish (cfg c.config) (state c) now.val
    Room a first.2 ∧
      (first.1, (counts a).add first.2) =
        applyEdge finish (cfg r.controller.config) (state r.controller) now.val := by
  intro first
  have early := prefixRun.early live
  have alone : materialize (cfg r.controller.config) (state c) now.val = (state c, {}) := by
    rw [materialize, dite_eq_left (by exact Or.inl early)]
  have space := available a (cfg r.controller.config) (state c) now prefixRun.ticks
  cases active : r.controller.armed
  · obtain ⟨rfl, rfl⟩ := prefixRun.off (.inr active)
    cases finish <;> simp [first, applyEdge, settle, onFeedback, state, active, Room,
      zeroAdvance, counts, Counts.add]
  · have st : (state r.controller).armed = true := active
    have ct := (prefixRun.armed live).trans st
    unfold first applyEdge
    rw [prefixRun.config]
    cases finish <;> simp only [Bool.false_eq_true, ite_false, ite_true, settle, onFeedback,
      ct, st, Bool.not_true, alone, ← prefixRun.view live]
    all_goals
      refine ⟨⟨?_, rfl, rfl⟩, ?_⟩
      · simpa only [suffix, Nat.zero_add] using space
      · simp only [Counts.add, Nat.zero_add, Nat.add_zero]

end RoceProof
