import LeanGuard.Days.Collective.Recursive
import Proof.Recursive.Volume

/-!
The recursive declaration checker uses a phase label and one-based step.
Relate its layout, ordinal and gate decisions to the independent schedule.
The upstream entry computation supplies the waits for a rank's first send.
-/

namespace RecursiveGuard

open LeanGuard.Days.Collective RecursiveSpec

def algorithm : Op → Algorithm
  | .allReduce => .recursiveAllReduce
  | .reduceScatter => .recursiveReduceScatter
  | .allGather => .recursiveAllGather

def phase (gather : Bool) : Phase := if gather then .allGather else .reduceScatter

def wire (e : Edge) : Recursive.Edge := ⟨phase e.gather, e.rank, e.step⟩

variable {p : Profile} {e : Edge}

theorem recursive (op : Op) : (algorithm op).isRecursive = true := by cases op <;> rfl

theorem count (p : Profile) :
    Recursive.count (algorithm p.op) p.ranks = p.count := by
  cases p with | mk op n s => cases op <;> rfl

theorem admission (p : Profile) :
    Recursive.fits (algorithm p.op) p.ranks p.total = true ↔ p.fits = true := by
  simp only [Recursive.fits, count, recursive, Profile.fits, Profile.depth, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, maxU32, maxU64, true_and,
    Nat.le_sub_one_iff_lt (by decide : 0 < 2^32), Nat.le_sub_one_iff_lt (by decide : 0 < 2^64)]

/-- The parser has already identified distinct, configured host IDs. -/
theorem declared (op : Op) (hosts : List Nat) (s : Nat) (hd : hosts.Nodup) :
    Recursive.fits (algorithm op) hosts.length s = true ↔
      profile op hosts s = some ⟨op,hosts.length,s⟩ := by
  rw [admission ⟨op,hosts.length,s⟩]
  simp [profile,hd]

theorem stages (p : Profile) :
    Recursive.stages (algorithm p.op) p.ranks = (edges p).map wire := by
  cases p with
  | mk op n s =>
    cases op <;>
      simp [Recursive.stages, edges, Op.phases, algorithm, Algorithm.phases, Algorithm.firstPhase,
        Profile.depth, List.map_flatMap, List.map_map, Function.comp_def, wire, phase]

/-- The progress reader uses the ordinal even for a peer whose first
exchange is ungated and therefore has no release row. -/
theorem ordinal (he : e ∈ edges p) :
    (wire e).ordinal (algorithm p.op) p.ranks = (edges p).idxOf e := by
  have first := (mem_edges.mp he).1
  rw [edge_index he]
  cases o : p.op <;> cases g : e.gather <;>
    simp [Recursive.Edge.ordinal, wire, phase, algorithm, Algorithm.firstPhase,
      Profile.depth, o, g, Op.phases] at first ⊢

theorem level (p : Profile) (e : Edge) : (wire e).level p.ranks = e.depth p := by
  cases e with | mk g r i => cases g <;> rfl

theorem peer (p : Profile) (e : Edge) : (wire e).peer p.ranks = e.target p := by
  rw [Recursive.Edge.peer, level, Edge.target, peer_xor]
  rfl

theorem interval (bits r : Nat) : Recursive.interval bits r = rev bits r := by
  induction bits with
  | zero => rfl
  | succ b ih => rw [Recursive.interval, rev, ih, bit, Nat.shiftRight_eq_div_pow]

/-- The checker toggles the interval's low bit on scatter. The specification
uses the reversed prefix of the remote owner. Both select the same bytes. -/
theorem chunk (h : p.fits = true) (he : e ∈ edges p) :
    (wire e).chunk p.ranks p.total = e.chunk p := by
  rw [Recursive.Edge.chunk, level]
  simp only [interval, ← width_eq h (depth_lt he), wire, Edge.chunk, start, Nat.mul_assoc]
  cases g : e.gather <;> simp [phase, rev_peer]

theorem previous (p : Profile) (e : Edge) :
    (wire e).previous (algorithm p.op) p.ranks = (e.previous p).map wire := by
  cases e with
  | mk g r i =>
    by_cases hi : i > 1
    · simp [Recursive.Edge.previous, Edge.previous, wire, hi]
    · cases p with
      | mk op n s =>
        cases op <;> cases g <;>
          simp [Recursive.Edge.previous, Edge.previous, wire, hi, phase, algorithm, Profile.depth]

theorem completion (h : p.fits = true) (he : e ∈ edges p) :
    (wire e).completion p.ranks p.total =
      (wire e, wire (e.opposite p), ((e.opposite p).chunk p).2) := by
  rw [Recursive.Edge.completion, peer, chunk h he]
  rfl

theorem terminal (h : p.fits = true) {r : Nat} (hr : r < p.ranks) :
    Recursive.last (algorithm p.op) p.ranks p.total r =
      (last p r).map fun (s,t) => (wire s, wire t, (t.chunk p).2) := by
  by_cases zero : p.depth = 0
  · simp [Recursive.last, last, ← show p.depth = p.ranks.log2 from rfl, zero]
  obtain ⟨a,b,eq,ha,_,_⟩ := last_pair h hr (by omega)
  rw [last, ite_eq_right zero] at eq
  cases eq
  have ph : (algorithm p.op).lastPhase = phase (p.op != .reduceScatter) := by
    cases p.op <;> rfl
  have hz : (p.ranks.log2 == 0) = false := by simp [← show p.depth = p.ranks.log2 from rfl, zero]
  rw [last, ite_eq_right zero, Recursive.last, hz, ph]
  exact congrArg some (completion h ha)

/-- Predicted ACKs, inbound flow IDs and demand. A caller can use either
structured stage positions or the final canonical IDs as keys. -/
def required {α : Type} (p : Profile) (e : Edge) (key : Edge → α)
    (entry : Recursive.Waits α) : Recursive.Waits α :=
  match e.waits p with
  | none => entry
  | some (s,t) => ([key s], [key t], (t.chunk p).2)

theorem gate (h : p.fits = true) (he : e ∈ edges p) {α : Type}
    (key : Recursive.Edge → α) (entry : Recursive.Waits α) :
    (wire e).gate (algorithm p.op) p.ranks p.total key entry =
      required p e (key ∘ wire) entry := by
  rw [Recursive.Edge.gate, previous, required, Edge.waits]
  cases hp : e.previous p with
  | none => rfl
  | some f =>
    simp only [Option.map_some, completion h (previous_mem he hp).1]
    rfl

theorem demand (h : p.fits = true) (he : e ∈ edges p) {α : Type}
    (key : Recursive.Edge → α) (entry : Recursive.Waits α) :
    let size := ((wire e).gate (algorithm p.op) p.ranks p.total key entry).2.2
    (if size ≤ maxU64 then some size else none) = e.join p entry.2.2 := by
  rw [gate h he, required, Edge.join]
  cases hw : e.waits p <;> simp [maxU64, Nat.le_sub_one_iff_lt (by decide : 0 < 2^64)]

/-- The ordered schedule consumed by the declaration checker, for arbitrary
ordered host IDs, typed flow keys and entry waits. -/
theorem schedule (h : p.fits = true) {α : Type} (key : Recursive.Edge → α)
    (host : Nat → Nat) (enter : Nat → Recursive.Waits α) :
    (Recursive.stages (algorithm p.op) p.ranks).map (fun x =>
      (x, host x.rank, host (x.peer p.ranks), x.chunk p.ranks p.total,
        x.gate (algorithm p.op) p.ranks p.total key (enter x.rank))) =
    (edges p).map fun e =>
      (wire e, host e.rank, host (e.target p), e.chunk p,
        required p e (key ∘ wire) (enter e.rank)) := by
  rw [stages, List.map_map]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply, peer p e, chunk h he, gate h he]
  rfl

theorem gate_ids (h : p.fits = true) (he : e ∈ edges p)
    (base : Nat) (entry : Recursive.Waits Nat) :
    (wire e).gate (algorithm p.op) p.ranks p.total
      (fun x => base + x.ordinal (algorithm p.op) p.ranks) entry =
    required p e (fun x => base + (edges p).idxOf x) entry := by
  rw [gate h he, required, required]
  cases hw : e.waits p with
  | none => rfl
  | some v =>
    obtain ⟨a,b⟩ := v
    obtain ⟨ha,hb,_⟩ := waits_decrease h he hw
    simp only [Function.comp_apply, ordinal ha, ordinal hb]

end RecursiveGuard
