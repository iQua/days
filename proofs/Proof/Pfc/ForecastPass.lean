import Proof.Pfc.ForecastBudget
import Proof.Pfc.ValidatedLane

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.forecast

abbrev Signals := Ingress → Nat → Nat
abbrev Origins := Nat → U64
abbrev Charges := Nat → ControlWork

def byNode (x : Ingress) : Nat := x.1.val
def byLane (x : Ingress) : Nat := x.2.control_channel_index.val

def total (signals : Signals) (x : Ingress) := ((List.range 8).map (signals x)).sum

def onIndex (key : Ingress → Nat) (signals : Signals) (i : Nat) : List Ingress → Nat
  | [] => 0
  | x :: xs => (if i = key x then total signals x else 0) + onIndex key signals i xs

def store {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α :=
  fun j => if j = i then x else f j

/-- Successful calls in the monitor loop of future_work. The only
plumbing between calls is the ordinary pair of mutable array slots.
Index reads are the unfiltered per-direction flow lists. Each trace is a
finite execution on the corresponding controller and controlled link. -/
inductive Pass (signals : Signals) : Origins → Charges → List Ingress → Origins → Charges → Prop
  | done (a : Origins) (b : Charges) : Pass signals a b [] a b
  | step {R F G S : Type} {next : Packets R} {row : Flows F} {group : Groups G R}
      {index : Positions S} {flows : F} {groups : G} {ctx : S} {v : Motion}
      {owner : NodeId} {m : PfcIngressState} {data replies : Slice Usize}
      {a z : Origins} {b w : Charges} {charged : U64} {out : ControlWork} {xs : List Ingress}
      (reads : Reads next row group index flows groups ctx v)
      (run : work next row group index m (a owner.val) (b m.control_channel_index.val)
        (data, replies) flows groups ctx = ok (.Ok (), charged, out))
      (trace : Executions m (v.traffic m.controlled_link data.val replies.val))
      (counted : signals (owner, m) = trace.signals)
      (rest : Pass signals (store a owner.val charged) (store b m.control_channel_index.val out)
        xs z w) :
      Pass signals a b ((owner, m) :: xs) z w

variable {signals : Signals} {a z : Origins} {b w : Charges} {xs : List Ingress}

def Healthy (xs : List Ingress) : Prop :=
  ∀ x ∈ xs, ∀ p, p < 8 → Threshold.Valid (Admission.monitors x.2 p)

/-- The resulting slots cover the sum over *all* monitors, even when
several ports share one controller. -/
theorem Pass.totals (pass : Pass signals a b xs z w) (valid : Healthy xs) (i : Nat) :
    (a i).val + onIndex byNode signals i xs ≤ (z i).val ∧
    (b i).frames.val + onIndex byLane signals i xs ≤ (w i).frames.val := by
  induction pass with
  | done => simp [onIndex]
  | @step _ _ _ _ _ _ _ _ _ _ _ _ owner m _ _ a z b w charged out xs reads run trace counted
      rest ih =>
    obtain ⟨node, lane, _⟩ := work_sound reads run (valid _ (.head _)) trace
    obtain ⟨nodes, lanes⟩ := ih (fun x hx => valid x (.tail _ hx))
    simp only [onIndex, byLane, byNode, total, counted]
    constructor
    · unfold store at nodes
      by_cases eq : i = owner.val
      · subst i
        simp only [↓reduceIte] at nodes ⊢
        omega
      · simp only [eq, ↓reduceIte] at nodes ⊢
        omega
    · unfold store at lanes
      by_cases eq : i = m.control_channel_index.val
      · subst i
        simp only [↓reduceIte] at lanes ⊢
        omega
      · simp only [eq, ↓reduceIte] at lanes ⊢
        omega

/-- Any signal during the execution is active in the *final* channel
table, regardless of where in the traversal the monitor occurred. -/
theorem Pass.active (pass : Pass signals a b xs z w) (valid : Healthy xs)
    (i p : Nat) (hp : p < 8)
    (seen : flag (b i).active p ∨
      ∃ x ∈ xs, i = byLane x ∧ signals x p ≠ 0) :
    flag (w i).active p := by
  induction pass with
  | done => simpa using seen
  | @step _ _ _ _ _ _ _ _ _ _ _ _ owner m _ _ a z b w charged out xs reads run trace counted
      rest ih =>
    apply ih (fun x hx => valid x (.tail _ hx))
    rcases seen with old | ⟨x, member, same, issues⟩
    · left
      unfold store
      split
      · rename_i eq
        subst i
        exact ((work_exact reads run).2.2 p hp).mpr (.inl old)
      · exact old
    · rcases List.mem_cons.mp member with rfl | later
      · left
        subst i
        simp only [store, byLane, ↓reduceIte]
        rw [counted] at issues
        exact Bool.eq_true_of_not_eq_false
          (fun clear => issues ((work_sound reads run (valid _ (.head _)) trace).2.2 p hp clear))
      · exact .inr ⟨x, later, same, issues⟩

end PfcControl.Validated.Forecast
