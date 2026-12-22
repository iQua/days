import Proof.Recursive.Volume
import Proof.Recursive.Funs
import Proof.Words

namespace RecursiveProof

open Aeneas Aeneas.Std Result Protocols RustRecursive RecursiveSpec

/-! Translate between the executor's full stage tags and the independent
phase and operation names. All arithmetic uses the actual checked words. -/

abbrev Stage := image.CollectiveStageIdentity

def algorithm : Op → image.CollectiveAlgorithm
  | .allReduce => .RecursiveAllReduce
  | .reduceScatter => .RecursiveReduceScatter
  | .allGather => .RecursiveAllGather

def phase (gather : Bool) : image.CollectivePhase :=
  if gather then .AllGather else .ReduceScatter

variable {p : Profile} {e : Edge}

theorem shift_one (d : U32) (hd : d.val < 32) :
    ∃ z, 1#u32 <<< d = ok z ∧ z.val = 2^d.val := by
  obtain ⟨z,eq,val,_⟩ := success (U32.ShiftLeft_spec 1#u32 d hd)
  have lt : 2^d.val < U32.size := by
    rw [U32.size_eq]
    exact Nat.pow_lt_pow_right (a := 2) (by decide) hd
  rw [Nat.shiftLeft_eq, show (1#u32).val = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt lt] at val
  exact ⟨z,eq,val⟩

theorem final_step (step n : U32) :
    (if step < 32#u32 then do
      let i ← 1#u32 <<< step
      ok (decide (i = n))
    else ok false) = ok (decide (2^step.val = n.val)) := by
  split
  · obtain ⟨i,eq,val⟩ := shift_one step (by scalar_tac)
    have iff : i = n ↔ 2^step.val = n.val := by rw [← val]; scalar_tac
    simp [eq, iff]
  · have bound : 2^32 ≤ 2^step.val := Nat.pow_le_pow_right (by decide) (by scalar_tac)
    have ne : 2^step.val ≠ n.val := by scalar_tac
    simp [ne]

theorem complete_refines {op : Op} {g : Bool} (s : Stage)
    (hop : s.algorithm = algorithm op) (hg : s.phase = phase g) :
    validate.recursive.complete s =
      ok (decide (g = (op != .reduceScatter) ∧ 2^s.step.val = s.group_size.val)) := by
  unfold validate.recursive.complete
  rw [hop, hg]
  cases op <;> cases g <;>
    simp only [algorithm, phase, bind_ok, Bool.false_eq_true, ↓reduceIte, final_step,
      show (Op.allReduce != Op.reduceScatter) = true from rfl,
      show (Op.reduceScatter != Op.reduceScatter) = false from rfl,
      show (Op.allGather != Op.reduceScatter) = true from rfl] <;> simp

theorem complete_iff_last (h : p.fits = true) (he : e ∈ edges p) (s : Stage)
    (hop : s.algorithm = algorithm p.op) (hg : s.phase = phase e.gather)
    (hs : s.step.val = e.step) (hn : s.group_size.val = p.ranks) :
    validate.recursive.complete s = ok true ↔ last p e.rank = some (e,e.opposite p) := by
  obtain ⟨_,_,lo,hi⟩ := mem_edges.mp he
  have nonzero : p.depth ≠ 0 := by omega
  rw [complete_refines s hop hg]
  simp only [Result.ok.injEq, decide_eq_true_eq, hs, hn, ranks_eq h,
    Nat.pow_right_inj (by decide : 1 < 2), last, nonzero, ↓reduceIte,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨phaseEq,stepEq⟩
    rw [← phaseEq, ← stepEq]
    exact ⟨rfl,rfl⟩
  · rintro ⟨eq,_⟩
    exact ⟨congrArg Edge.gather eq.symm, congrArg Edge.step eq.symm⟩

/-! ## Decoding tags and admitting phases -/

def asOp : image.CollectiveAlgorithm → Option Op
  | .RecursiveAllReduce => some .allReduce
  | .RecursiveReduceScatter => some .reduceScatter
  | .RecursiveAllGather => some .allGather
  | _ => none

def asGather : image.CollectivePhase → Option Bool
  | .ReduceScatter => some false
  | .AllGather => some true
  | _ => none

theorem asOp_iff (a : image.CollectiveAlgorithm) (op : Op) :
    asOp a = some op ↔ a = algorithm op := by
  cases a <;> cases op <;> simp [asOp, algorithm]

theorem asGather_iff (a : image.CollectivePhase) (g : Bool) :
    asGather a = some g ↔ a = phase g := by
  cases a <;> cases g <;> simp [asGather, phase]

theorem selected_refines (a : image.CollectiveAlgorithm) :
    recursive.selected a = ok (asOp a).isSome := by
  cases a <;> rfl

theorem selected_iff (a : image.CollectiveAlgorithm) :
    recursive.selected a = ok true ↔ ∃ op, a = algorithm op := by
  simp only [selected_refines, Result.ok.injEq, Option.isSome_iff_exists, asOp_iff]

def Policy (s : Stage) : Prop :=
  s.channel.val = 0 ∧ s.channel_policy = .Recursive ∧ s.chunk_policy = .EqualRemainderLast

private def policies (s : Stage) : Result Bool := do
  if s.channel = 0#u32 then
    let b ← match s.channel_policy with
    | .RingNext => ok false
    | .Channels => ok false
    | .AllPairs => ok false
    | .Pair => ok false
    | .Tree => ok false
    | .Recursive => ok true
    | .Hierarchy => ok false
    | .Broadcast => ok false
    | .Nvls => ok false
    if b then
      match s.chunk_policy with
      | .EqualRemainderLast => ok true
      | .UniformFloor => ok false
      | .Seeded => ok false
    else ok false
  else ok false

private theorem policies_iff (s : Stage) :
    ∃ b, policies s = ok b ∧ (b = true ↔ Policy s) := by
  have zero : s.channel = 0#u32 ↔ s.channel.val = 0 := by scalar_tac
  unfold policies Policy
  by_cases channel : s.channel.val = 0
  · cases s.channel_policy <;> cases s.chunk_policy <;> simp [zero, channel]
  · simp [zero, channel]

private def allowed (s : Stage) : Bool :=
  match asOp s.algorithm, asGather s.phase with
  | some op, some g => op.phases.contains g
  | _, _ => false

private theorem allowed_eq (s : Stage) :
    validate.recursive.policy s = if allowed s then policies s else ok false := by
  unfold validate.recursive.policy allowed
  cases s.phase <;> cases s.algorithm <;>
    simp only [asOp, asGather, Op.phases, bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem allowed_iff (s : Stage) :
    allowed s = true ↔ ∃ op g, s.algorithm = algorithm op ∧ s.phase = phase g ∧ g ∈ op.phases := by
  simp only [allowed, ← asOp_iff, ← asGather_iff]
  cases asOp s.algorithm <;> cases asGather s.phase <;> simp

/-- No premises on the stage. This also accounts for every incompatible
combination of algorithm, phase, channel and chunk tags. -/
theorem policy_refines (s : Stage) :
    ∃ b, validate.recursive.policy s = ok b ∧
      (b = true ↔ Policy s ∧ ∃ op g,
        s.algorithm = algorithm op ∧ s.phase = phase g ∧ g ∈ op.phases) := by
  rw [allowed_eq, ← allowed_iff]
  split
  · rename_i good
    simpa [good] using policies_iff s
  · rename_i bad
    simp [bad]

theorem policy_iff (s : Stage) {op : Op} (hop : s.algorithm = algorithm op) :
    validate.recursive.policy s = ok true ↔
      Policy s ∧ ∃ g, s.phase = phase g ∧ g ∈ op.phases := by
  obtain ⟨b,eq,iff⟩ := policy_refines s
  have known := (asOp_iff _ _).mpr hop
  simp only [eq, Result.ok.injEq, iff, ← asOp_iff, known, Option.some.injEq]
  simp

theorem entry_refines (he : e ∈ edges p) (s : Stage)
    (hop : s.algorithm = algorithm p.op) (hg : s.phase = phase e.gather)
    (hs : s.step.val = e.step) :
    validate.recursive.entry s = ok (e.waits p).isNone := by
  obtain ⟨allowed,_,lo,hi⟩ := mem_edges.mp he
  have one : s.step = 1#u32 ↔ e.step = 1 := by rw [← hs]; scalar_tac
  unfold validate.recursive.entry
  rw [hop,hg]
  cases op : p.op <;> cases g : e.gather <;>
    simp [op,g,Op.phases] at allowed
  all_goals
    by_cases eq : e.step = 1
    · simp [one,eq,g,op,Edge.waits,Edge.previous,algorithm,phase]
    · have later : e.step > 1 := by omega
      simp [one,eq,Edge.waits,Edge.previous,later]

/-! ## Word widths in the exchange -/

theorem depth_bound (h : p.fits = true) : p.depth < 32 := by
  obtain ⟨pos,bound,_⟩ := (fits_iff p).mp h
  exact (Nat.log2_lt pos.ne').mpr bound

theorem widen (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

theorem shr_val (x d : U32) (hd : d.val < 32) :
    ∃ z, x >>> d = ok z ∧ z.val = x.val / 2^d.val := by
  obtain ⟨z,eq,val,_⟩ := success (U32.ShiftRight_spec x d hd)
  exact ⟨z,eq, val.trans (Nat.shiftRight_eq_div_pow _ _)⟩

theorem shr_val64 (x : U64) (d : U32) (hd : d.val < 64) :
    ∃ z, x >>> d = ok z ∧ z.val = x.val / 2^d.val := by
  obtain ⟨z,eq,val,_⟩ := success (U64.ShiftRight_spec x d hd)
  exact ⟨z,eq, val.trans (Nat.shiftRight_eq_div_pow _ _)⟩

theorem offset_eq (he : e ∈ edges p) (h : p.fits = true) :
    let top := rev p.depth e.rank / 2^(p.depth - e.depth p - 1)
    (e.chunk p).1 = (if e.gather then top else top ^^^ 1) * (p.total / 2^(e.depth p + 1)) := by
  rw [← chunk_bytes_eq_total_div he h]
  simp only [Edge.chunk, start_slot (depth_lt he), Nat.mul_assoc, span, Nat.sub_sub]

end RecursiveProof
