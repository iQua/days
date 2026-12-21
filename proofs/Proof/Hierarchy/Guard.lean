import LeanGuard.Days.Collective.Hierarchy
import Proof.Hierarchy.Volume

/-!
Relate the live declaration and progress checkers to the two dimensions.
The declaration supplies physical hosts and a rail stride. The progress
reader recovers both dimensions from the stage channel and rank count.
-/

namespace HierarchyGuard

open LeanGuard.Days.Collective HierarchySpec

def phase (gather : Bool) : Phase := if gather then .allGather else .reduceScatter

def wire (e : Edge) : Recursive.Edge := ⟨phase e.gather, e.rank, e.step⟩

def layout (p : Profile) (stride : Nat) : Hierarchy.Layout :=
  ⟨stride, p.localRanks, p.servers, p.total⟩

variable {p : Profile} {e : Edge} {stride : Nat}

theorem admission (p : Profile) (stride n : Nat) :
    (layout p stride).fits n = true ↔ p.fits = true ∧ n = p.ranks ∧
      p.localRanks ≤ stride ∧ stride < 65536 := by
  have rank : (layout p stride).ranks = p.ranks := rfl
  have count : (layout p stride).count = p.count := rfl
  rw [Hierarchy.Layout.fits, rank, count]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fits_iff,
    Nat.dvd_iff_mod_eq_zero, and_assoc]
  change (0 < p.localRanks ∧ p.localRanks ≤ stride ∧ stride ≤ 2^16 - 1 ∧
    0 < p.servers ∧ p.ranks = n ∧ n ≤ 2^32 - 1 ∧
    0 < p.total ∧ p.total ≤ 2^64 - 1 ∧ p.total % n = 0 ∧ p.count ≤ 2^32 - 1) ↔ _
  grind

/-- The group parser checks configured host membership and distinctness before
this decision. The order and selected columns are checked here. -/
theorem declared (p : Profile) (stride : Nat) (hs : Array Nat) :
    ((layout p stride).fits hs.size && (layout p stride).placement hs) = true ↔
      profile p stride hs.toList = some p := by
  rw [Bool.and_eq_true, admission]
  simp only [Hierarchy.Layout.placement, profile, placement, cell, Array.length_toList,
    Array.getElem?_toList, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, layout]
  have := (fits_iff p).mp
  split <;> grind

theorem decode (h : p.fits = true) :
    Hierarchy.decode (p.channel stride) p.ranks p.total = layout p stride := by
  have g := local_bound h
  have pos := ((fits_iff p).mp h).1
  have lo : p.channel stride % 65536 = p.localRanks := by
    unfold Profile.channel
    omega
  have hi : p.channel stride / 65536 = stride := by
    unfold Profile.channel
    omega
  rw [Hierarchy.decode, lo, hi, Profile.ranks, Nat.mul_div_cancel_left _ pos]
  rfl

theorem stages (p : Profile) (stride : Nat) :
    (layout p stride).stages = (edges p).map wire := by
  simp [Hierarchy.Layout.stages, edges, List.map_flatMap, List.map_map, Function.comp_def, wire,
    phase, Hierarchy.Layout.ranks, Hierarchy.Layout.steps, Profile.ranks, Profile.steps, layout]

theorem ordinal (he : e ∈ edges p) :
    (layout p stride).ordinal (wire e) = (edges p).idxOf e := by
  rw [edge_index he]
  cases e with | mk g r i => cases g <;> rfl

theorem rail (p : Profile) (stride : Nat) (e : Edge) :
    (layout p stride).rail (wire e) = e.rail p := by
  cases e with | mk g r i => cases g <;> rfl

theorem target (p : Profile) (stride : Nat) (e : Edge) :
    (layout p stride).target (wire e) = e.target p := by
  simp only [Hierarchy.Layout.target, Hierarchy.Layout.rotate, Hierarchy.Layout.coord,
    Hierarchy.Layout.width, rail, Edge.target, Edge.atCoord, Edge.coord, Edge.width]
  rfl

theorem incoming (he : e ∈ edges p) :
    (layout p stride).incoming (wire e) = wire (e.incoming p) := by
  have pos := width_pos he
  simp only [Hierarchy.Layout.incoming, Hierarchy.Layout.rotate, Hierarchy.Layout.coord,
    Hierarchy.Layout.width, rail, Edge.incoming, Edge.atCoord, Edge.coord, Edge.width]
  rw [Nat.add_sub_assoc (by simpa only [Edge.width] using Nat.le_of_lt pos)]
  rfl

theorem chunk (p : Profile) (stride : Nat) (e : Edge) :
    (layout p stride).chunk (wire e) = e.chunk p := by
  simp only [Hierarchy.Layout.chunk, Hierarchy.Layout.coord, Hierarchy.Layout.width, rail,
    Edge.chunk, Edge.owner, Edge.index, Edge.coord, Edge.width]
  cases e with
  | mk g r i =>
    cases g <;> split <;>
      simp_all [layout, Hierarchy.Layout.ranks, Profile.ranks, wire, phase,
        show (Phase.reduceScatter == Phase.allGather) = false from rfl]

theorem previous (p : Profile) (stride : Nat) (e : Edge) :
    (layout p stride).previous (wire e) = (e.previous p).map wire := by
  cases e with
  | mk g r i =>
    by_cases hi : i > 1
    · simp [Hierarchy.Layout.previous, Edge.previous, wire, hi]
    · cases g <;> simp [Hierarchy.Layout.previous, Edge.previous, wire, phase, hi,
        Hierarchy.Layout.steps, layout, Profile.steps]

theorem completion (he : e ∈ edges p) :
    (layout p stride).completion (wire e) =
      (wire e, wire (e.incoming p), ((e.incoming p).chunk p).2) := by
  rw [Hierarchy.Layout.completion, incoming he, chunk]

theorem terminal {r : Nat} (hr : r < p.ranks) :
    (layout p stride).last r = (last p r).map fun (s,t) => (wire s, wire t, (t.chunk p).2) := by
  rw [Hierarchy.Layout.last, last, show (layout p stride).steps = p.steps from rfl]
  by_cases zero : p.steps = 0
  · simp [zero]
  simp only [beq_iff_eq, zero, ↓reduceIte, Option.map_some]
  have mem : Edge.mk true r p.steps ∈ edges p := mem_edges.mpr ⟨hr,Nat.pos_of_ne_zero zero,Nat.le_refl _⟩
  exact congrArg some (completion mem)

def required {α : Type} (p : Profile) (e : Edge) (key : Edge → α)
    (entry : Recursive.Waits α) : Recursive.Waits α :=
  match e.waits p with
  | none => entry
  | some (s,t) => ([key s], [key t], (t.chunk p).2)

theorem gate (he : e ∈ edges p) {α : Type}
    (key : Recursive.Edge → α) (entry : Recursive.Waits α) :
    (layout p stride).gate (wire e) key entry = required p e (key ∘ wire) entry := by
  rw [Hierarchy.Layout.gate, previous, required, Edge.waits]
  cases hp : e.previous p with
  | none => rfl
  | some f =>
    simp only [Option.map_some, completion (previous_mem he hp).1]
    rfl

theorem demand (he : e ∈ edges p) {α : Type}
    (key : Recursive.Edge → α) (entry : Recursive.Waits α) :
    let size := ((layout p stride).gate (wire e) key entry).2.2
    (if size ≤ maxU64 then some size else none) = e.join p entry.2.2 := by
  rw [gate he, required, Edge.join]
  cases hw : e.waits p <;> simp [maxU64, Nat.le_sub_one_iff_lt (by decide : 0 < 2^64)]

theorem gate_ids (h : p.fits = true) (he : e ∈ edges p)
    (base : Nat) (entry : Recursive.Waits Nat) :
    (layout p stride).gate (wire e) (fun x => base + (layout p stride).ordinal x) entry =
    required p e (fun x => base + (edges p).idxOf x) entry := by
  rw [gate he, required, required]
  cases hw : e.waits p with
  | none => rfl
  | some v =>
    obtain ⟨a,b⟩ := v
    obtain ⟨ha,hb,_⟩ := waits_decrease h he hw
    simp only [Function.comp_apply, ordinal ha, ordinal hb]

end HierarchyGuard
