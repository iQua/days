import Proof.Tcp.Replay

/-! Agreement for complete, fresh logs with interleaved flows. The
continuity relation below uses the actual controllers, owners and keys.
It does not assume a checker run, checker snapshots, or a threshold
floor for later rows. -/

namespace TcpProof.Log

open TcpSpec TcpHost Host LeanGuard.Shared LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 850000

abbrev Rows := List (Record × ℕ)
abbrev State := ℕ → Option (ℕ × Control)

def view (s : ℕ × Control) : FlowState :=
  ⟨s.1, Guard.algorithm s.2, s.2.smss, Guard.snapshot s.2⟩

def start : Algorithm → ℕ → Control
  | .reno, m => .reno (.initial m)
  | .cubic, m => .cubic (.initial m)

theorem first (a : Algorithm) (m : ℕ) (fit : m ≤ TcpSpec.word) :
    Guard.Floor (start a m) ∧ Guard.snapshot (start a m) = initialSnapshot a m := by
  cases a with
  | reno => exact ⟨(Guard.initial_floor _).1, (Guard.reno_initial _).symm⟩
  | cubic => exact ⟨(Guard.initial_floor _).2, (Guard.cubic_initial fit).symm⟩

def save (s : State) (r : Record) : State := fun f =>
  if f = r.flow.val then some (r.node.val,controlOf r.after) else s f

def Continues (s : State) (r : Record) : Prop :=
  match s r.flow.val with
  | none => controlOf r.before = start (Guard.algorithm (controlOf r.before)) r.mss_bytes.val
  | some (owner,c) => owner = r.node.val ∧ c = controlOf r.before

structure Aligned (s : State) (p : ReplayState) : Prop where
  projected : ∀ f, p.flows.get? f = (s f).map view
  floor : ∀ f u, s f = some u → Guard.Floor u.2

structure Columns (r : Record) (line : ℕ) : Prop where
  id : (observed r line).flowId = r.flow.val
  owner : (observed r line).nodeId = r.node.val
  alg : (observed r line).algorithm = Guard.algorithm (controlOf r.before)
  mss : (observed r line).mssBytes = r.mss_bytes.val
  before : (observed r line).before = Guard.snapshot (controlOf r.before)
  after : (observed r line).after = Guard.snapshot (controlOf r.after)

theorem columns (r : Record) (line : ℕ) : Columns r line := by
  constructor <;> unfold observed <;> cases input r.input <;> rfl

variable {s : State} {p : ReplayState} {r : Record} {line : ℕ}

theorem prefix_of_continuity (a : Aligned s p) (c : Continues s r) (step : Recorded r line)
    (order : ∀ k, p.lastKey = some k → eventKeyLt k (key (observed r line))) :
    Guard.Prefix p (observed r line) ∧ Guard.Floor (controlOf r.before) := by
  have cols := columns r line
  have values := a.projected r.flow.val
  unfold Continues at c
  cases h : s r.flow.val with
  | none =>
    rw [h] at c values
    obtain ⟨floor,snap⟩ := first (Guard.algorithm (controlOf r.before)) _ (fits r.mss_bytes)
    rw [← c] at floor snap
    exact ⟨⟨order, fun _ => by rw [cols.before,cols.alg,cols.mss,snap],
      fun _ no => by rw [cols.id,values] at no; cases no⟩,floor⟩
  | some u =>
    obtain ⟨owner,b⟩ := u
    rw [h] at c values
    obtain ⟨rfl,rfl⟩ := c
    refine ⟨⟨order, fun no => (by rw [cols.id,values] at no; cases no), ?_⟩,a.floor _ _ h⟩
    intro prev he
    rw [cols.id,values,Option.map_some,Option.some.injEq] at he
    subst prev
    exact ⟨cols.owner.symm,cols.alg.symm,step.mss.trans cols.mss.symm,cols.before.symm⟩

theorem save_aligned (a : Aligned s p) (step : Recorded r line)
    (floor : Guard.Floor (controlOf r.after)) :
    Aligned (save s r) (Guard.extend p (observed r line)) := by
  have cols := columns r line
  constructor
  · intro f
    simp only [Guard.extend, Std.HashMap.get?_insert, cols.id, save, beq_iff_eq]
    by_cases same : f = r.flow.val
    · subst f
      obtain ⟨alg,mss⟩ := Guard.preserved _ r.key.time_ns.val (input r.input) step.before
      rw [← step.effect] at alg mss
      simp only [↓reduceIte,Option.map_some,view,cols.owner,cols.alg,cols.mss,cols.after,
        alg,mss,step.mss]
    · simpa only [same,Ne.symm same,↓reduceIte] using a.projected f
  · intro f u eq
    unfold save at eq
    split at eq
    · cases eq; exact floor
    · exact a.floor _ _ eq

end TcpProof.Log
