import Proof.QueuePfc.Access

namespace QueuePfcProof

open Aeneas Aeneas.Std RustQueuePfc.mechanism_trace
open LeanGuard.Days.Semantics.Pfc

/-- The fields at one ingress priority. Monitor arrays and their checked
    reads are handled separately in Ingress. -/
structure Cell where
  xon : U64
  xoff : U64
  capacity : U64
  frame : U64
  depth : U64
  asserted : Bool

def state (s : Cell) : ThresholdState := ⟨s.xon.val, s.xoff.val, s.asserted⟩

/-- The pre-admission drop test at scalar.rs:3144–3156 is inline. -/
def overflow (s : Cell) (bytes : U64) : Bool :=
  s.xoff != 0#u64 &&
    (U64.checked_add s.depth bytes).all (fun depth => depth > s.capacity)

theorem overflow_refines (s : Cell) (bytes : U64) :
    overflow s bytes = decide (s.xoff.val > 0 ∧ s.depth.val + bytes.val > s.capacity.val) := by
  have spec := U64.checked_add_bv_spec s.depth bytes
  have cap : s.capacity.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max s.capacity
  apply Bool.eq_iff_iff.mpr
  cases h : U64.checked_add s.depth bytes <;>
    simp [overflow, h, bne_iff_ne, UScalar.eq_equiv, UScalar.lt_equiv,
      show (0#u64).val = 0 from rfl] at spec ⊢ <;> omega

def checked (s : Cell) (a : PfcOccupancyAction) (bytes : U64) : Option U64 :=
  match a with
  | .Admit => U64.checked_add s.depth bytes
  | .Drain => U64.checked_sub s.depth bytes

def depthAfter (s : Cell) (a : PfcOccupancyAction) (bytes : U64) : Nat :=
  match a with
  | .Admit => s.depth.val + bytes.val
  | .Drain => s.depth.val - bytes.val

def fits (s : Cell) (a : PfcOccupancyAction) (bytes : U64) : Prop :=
  match a with
  | .Admit => s.depth.val + bytes.val ≤ U64.max
  | .Drain => bytes.val ≤ s.depth.val

theorem checked_refines (s : Cell) (a : PfcOccupancyAction) (bytes : U64) :
    match checked s a bytes with
    | none => ¬ fits s a bytes
    | some d => fits s a bytes ∧ d.val = depthAfter s a bytes := by
  cases a with
  | Admit =>
    have h := U64.checked_add_bv_spec s.depth bytes
    unfold checked
    cases add : U64.checked_add s.depth bytes <;> simp [add, fits, depthAfter] at h ⊢ <;> omega
  | Drain =>
    have h := U64.checked_sub_bv_spec s.depth bytes
    unfold checked
    cases sub : U64.checked_sub s.depth bytes <;> simp [sub, fits, depthAfter] at h ⊢ <;> omega

/-- The two direction-specific branches in scalar.rs:3247–3260 and
    6387–6400. Only the admission branch can pause. Only a drain can resume. -/
def edge (s : Cell) (a : PfcOccupancyAction) (d : U64) : Bool × Option PfcControlAction :=
  match a with
  | .Admit =>
    if d < s.xoff ∨ s.asserted then (s.asserted, none) else (true, some .Pause)
  | .Drain =>
    if !s.asserted ∨ d > s.xon then (s.asserted, none) else (false, some .Resume)

def project (s : Cell) (out : Bool × Option PfcControlAction) :
    ThresholdState × Option Control :=
  ({state s with asserted := out.1}, out.2.map action)

def compatible (s : Cell) (a : PfcOccupancyAction) (d : U64) : Prop :=
  match a with
  | .Admit => s.asserted = true → s.xon.val < d.val
  | .Drain => s.asserted = false → d.val < s.xoff.val

/-- The exact domain of agreement with the bidirectional specification. -/
theorem edge_refines_iff (s : Cell) (a : PfcOccupancyAction) (d : U64) :
    project s (edge s a d) = occupancyTransition (state s) d.val ↔ compatible s a d := by
  cases a <;> cases h : s.asserted <;>
    simp [project, edge, compatible, occupancyTransition, state, h, gt_iff_lt,
      UScalar.lt_equiv] <;>
    split_ifs <;> simp [action] <;> omega

/-- The assertion invariant checked in validate.rs:1705–1717. -/
def consistent (s : Cell) : Prop :=
  if s.asserted then s.xon.val < s.depth.val else s.depth.val < s.xoff.val

def post (s : Cell) (a : PfcOccupancyAction) (d : U64) : Cell :=
  {s with depth := d, asserted := (edge s a d).1}

/-- A successful enabled transition agrees with the reference from
    consistent state. This does not require a positive packet size. -/
theorem threshold_refines (s : Cell) (a : PfcOccupancyAction) (bytes d : U64)
    (before : consistent s) (run : checked s a bytes = some d) :
    d.val = depthAfter s a bytes ∧
    (state (post s a d), (edge s a d).2.map action) =
      occupancyTransition (state s) d.val := by
  have spec := checked_refines s a bytes
  rw [run] at spec
  obtain ⟨_, value⟩ := spec
  refine ⟨value, (edge_refines_iff s a d).mpr ?_⟩
  cases a <;> simp only [depthAfter, compatible] at value ⊢ <;>
    intro h <;> simp [consistent, h] at before <;> omega

theorem consistent_preserved (s : Cell) (a : PfcOccupancyAction) (bytes d : U64)
    (ordered : s.xon.val < s.xoff.val) (before : consistent s)
    (run : checked s a bytes = some d) : consistent (post s a d) := by
  have value := (threshold_refines s a bytes d before run).1
  cases a <;> cases h : s.asserted <;>
    simp [consistent, post, edge, h, depthAfter, gt_iff_lt, UScalar.lt_equiv] at before value ⊢
  all_goals first | omega | (split <;> simp <;> omega)

end QueuePfcProof
