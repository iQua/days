import Proof.Broadcast.Admission
import Proof.Broadcast.Permutation

/-!
# Checking the stage at one broadcast position

The common stage pass establishes the group, dimensions and rank/step
bounds. A channel tag in the step table records the last channel that
used that step. A relay must cite a single delivery at the preceding
step of the same group and channel. The global path proof identifies
the rank of that delivery.
-/

namespace BroadcastProof

open Aeneas Aeneas.Std Result Protocols RustBroadcast BroadcastSpec

abbrev Stage := image.CollectiveStageIdentity

def Policy (s : Stage) : Prop :=
  s.channel_policy = .Broadcast ∧ s.chunk_policy = .EqualRemainderLast

theorem policy_refines (s : Stage) :
    ∃ yes, validate.broadcast.policy s = ok yes ∧
      (yes = true ↔ s.phase = .Broadcast ∧ Policy s) := by
  cases tag : s.phase <;>
    simp only [validate.broadcast.policy,tag,bind_ok,Bool.false_eq_true,↓reduceIte,reduceCtorEq]
  all_goals
    first
    | exact ⟨false,rfl,by simp⟩
    | cases cp : s.channel_policy <;>
        simp only [Policy,cp,bind_ok,Bool.false_eq_true,↓reduceIte,reduceCtorEq]
      all_goals
        first
        | exact ⟨false,rfl,by simp⟩
        | cases s.chunk_policy <;> simp

theorem policy_iff (s : Stage) :
    validate.broadcast.policy s = ok true ↔ s.phase = .Broadcast ∧ Policy s := by
  obtain ⟨_,eq,spec⟩ := policy_refines s
  rw [eq,Result.ok.injEq,spec]

theorem entry_refines (s : Stage) :
    validate.broadcast.entry s = ok (decide (s.step.val = 1)) := by
  simp only [validate.broadcast.entry,UScalar.eq_equiv,show (1#u32).val = 1 from rfl]

theorem row_refines (s : Stage) (channels previous : U32) :
    ∃ yes, validate.broadcast.row s channels previous = ok yes ∧
      (yes = true ↔ s.channel.val < channels.val ∧ previous ≠ s.channel ∧
        (s.chunk_offset_bytes.val,s.chunk_bytes.val) =
          stripe s.declared_total_bytes.val channels.val s.channel.val) := by
  have outside : s.channel ≥ channels ↔ ¬s.channel.val < channels.val := by
    change channels.val ≤ s.channel.val ↔ _; omega
  by_cases valid : s.channel.val < channels.val
  · by_cases fresh : previous = s.channel
    · simp [validate.broadcast.row,outside,valid,fresh]
    obtain ⟨off,bytes,run,pair⟩ :=
      Admission.executor_stripe_refines s.declared_total_bytes channels s.channel valid
    simp only [validate.broadcast.row,outside,valid,fresh,not_true_eq_false,↓reduceIte,
      run,bind_ok,uncurry_apply_pair,←pair,Prod.mk.injEq]
    split <;> simp_all [UScalar.eq_equiv]
  · simp [validate.broadcast.row,outside,valid]

theorem row_iff (s : Stage) (channels previous : U32) :
    validate.broadcast.row s channels previous = ok true ↔
      s.channel.val < channels.val ∧ previous ≠ s.channel ∧
        (s.chunk_offset_bytes.val,s.chunk_bytes.val) =
          stripe s.declared_total_bytes.val channels.val s.channel.val := by
  obtain ⟨_,run,iff⟩ := row_refines s channels previous
  rw [run,Result.ok.injEq,iff]

def Prior (s : Stage) (localCount : U32) (inbound : Option Stage) : Prop :=
  localCount.val = 0 ∧ ∃ prev, inbound = some prev ∧
    prev.collective_id = s.collective_id ∧ prev.channel = s.channel ∧ prev.step.val+1 = s.step.val

private theorem guard {P : Prop} [Decidable P] (b : Bool) :
    (if P then ok b else ok false) = ok (decide P && b) := by
  split <;> simp_all

theorem relay_refines (s : Stage) (localCount : U32) (inbound : Option Stage) :
    ∃ yes, validate.broadcast.relay s localCount inbound = ok yes ∧
      (yes = true ↔ Prior s localCount inbound) := by
  cases inbound with
  | none => exact ⟨false,rfl,by simp [Prior]⟩
  | some prev =>
    obtain ⟨v,add,value⟩ := success (U64.add_spec (x := UScalar.cast .U64 prev.step)
      (y := 1#u64) (by rw [Admission.widen]; scalar_tac))
    simp only [validate.broadcast.relay,lift,bind_ok,add,guard]
    refine ⟨_,rfl,?_⟩
    simp only [Prior,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq,exists_eq_left',
      UScalar.eq_equiv,value,Admission.widen,show (0#u32).val = 0 from rfl,
      show (1#u64).val = 1 from rfl]

theorem relay_iff (s : Stage) (localCount : U32) (inbound : Option Stage) :
    validate.broadcast.relay s localCount inbound = ok true ↔ Prior s localCount inbound := by
  obtain ⟨_,run,iff⟩ := relay_refines s localCount inbound
  rw [run,Result.ok.injEq,iff]

def importedEdge (s : Stage) : Edge := ⟨s.channel.val,s.rank.val,s.step.val⟩

def position (id : U64) (e : Edge) (s : Stage) : Prop :=
  s.collective_id = id ∧ s.phase = .Broadcast ∧
    s.channel.val = e.channel ∧ s.rank.val = e.rank ∧ s.step.val = e.step

structure RowBounds (p : Profile) (id : U64) (s : Stage) : Prop where
  group : s.collective_id = id
  op : s.algorithm = .Broadcast
  size : s.group_size.val = p.ranks
  total : s.declared_total_bytes.val = p.total
  rankLt : s.rank.val < p.ranks
  positive : 0 < s.step.val
  stepLt : s.step.val < p.ranks

structure RowMatches (p : Profile) (id : U64) (e : Edge) (s : Stage) : Prop
    extends RowBounds p id s where
  edge : e ∈ edges p
  policy : Policy s
  tag : s.phase = .Broadcast
  channel : s.channel.val = e.channel
  rank : s.rank.val = e.rank
  step : s.step.val = e.step
  offset : s.chunk_offset_bytes.val = (e.chunk p).1
  bytes : s.chunk_bytes.val = (e.chunk p).2

variable {p : Profile} {e : Edge} {id : U64} {s : Stage}

theorem position_decodes (hm : position id e s) : importedEdge s = e := by
  obtain ⟨_,_,hc,hr,hs⟩ := hm
  simp only [importedEdge,hc,hr,hs]

theorem RowMatches.position (hm : RowMatches p id e s) : position id e s :=
  ⟨hm.group,hm.tag,hm.channel,hm.rank,hm.step⟩

theorem RowMatches.decoded (hm : RowMatches p id e s) : importedEdge s = e :=
  position_decodes hm.position

theorem RowMatches.policy_checked (hm : RowMatches p id e s) :
    validate.broadcast.policy s = ok true :=
  (policy_iff s).mpr ⟨hm.tag,hm.policy⟩

theorem RowMatches.entry (hm : RowMatches p id e s) (h : p.valid = true) :
    validate.broadcast.entry s = ok (e.wait p).isNone := by
  rw [entry_refines,hm.step]
  have iff := wait_none h hm.edge
  cases eq : e.wait p <;> simp [eq] at iff ⊢ <;> simp [iff]

theorem RowMatches.checked (hm : RowMatches p id e s) {channels previous : U32}
    (length : channels.val = p.rings.length) (fresh : previous ≠ s.channel) :
    validate.broadcast.row s channels previous = ok true := by
  rw [row_iff,hm.total,hm.channel,length,hm.offset,hm.bytes]
  exact ⟨(mem_edges.mp hm.edge).1,fresh,rfl⟩

theorem RowMatches.common_bounds (hm : RowMatches p id e s) (h : p.valid = true) :
    2 ≤ s.group_size.val ∧ s.rank.val < s.group_size.val ∧
      0 < s.step.val ∧ s.step.val < s.group_size.val ∧
      0 < s.declared_total_bytes.val ∧ 0 < s.chunk_bytes.val ∧
      s.chunk_offset_bytes.val + s.chunk_bytes.val < 2^64 := by
  obtain ⟨len,endpoint⟩ := stripe_bounds h (mem_edges.mp hm.edge).1
  have hi := total_bound h
  have lt := hm.stepLt
  have pos := hm.positive
  have rank := hm.rankLt
  rw [hm.size,hm.total,hm.bytes,hm.offset,Edge.chunk]
  omega

def word32 (x : Nat) : U32 :=
  UScalar.ofNatCore (x % 2^UScalarTy.U32.numBits) (Nat.mod_lt x (Nat.two_pow_pos _))

def word64 (x : Nat) : U64 :=
  UScalar.ofNatCore (x % 2^UScalarTy.U64.numBits) (Nat.mod_lt x (Nat.two_pow_pos _))

theorem word32_val {x : Nat} (h : x < 2^32) : (word32 x).val = x := by
  rw [word32,UScalar.ofNatCore_val_eq,UScalarTy.U32_numBits_eq,Nat.mod_eq_of_lt h]

theorem word64_val {x : Nat} (h : x < 2^64) : (word64 x).val = x := by
  rw [word64,UScalar.ofNatCore_val_eq,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt h]

def stageOf (p : Profile) (id : U64) (e : Edge) : Stage :=
  { collective_id := id, algorithm := .Broadcast, channel := word32 e.channel
    group_size := word32 p.ranks, declared_total_bytes := word64 p.total
    rank := word32 e.rank, phase := .Broadcast, step := word32 e.step
    chunk_policy := .EqualRemainderLast, channel_policy := .Broadcast
    chunk_offset_bytes := word64 (e.chunk p).1, chunk_bytes := word64 (e.chunk p).2
    rendezvous := none }

theorem stageOf_matches (h : p.valid = true) (he : e ∈ edges p) (id : U64) :
    RowMatches p id e (stageOf p id e) := by
  obtain ⟨hc,hr,-⟩ := mem_edges.mp he
  obtain ⟨lo,hi⟩ := step_bounds h he
  have width := rank_bound h
  have chans := channel_bound h
  have lt := total_bound h
  have endpoint : (e.chunk p).1 + (e.chunk p).2 ≤ p.total := (stripe_bounds h hc).2
  have off : (e.chunk p).1 < 2^64 := by omega
  have bytes : (e.chunk p).2 < 2^64 := by omega
  have rank := word32_val (Nat.lt_trans hr width)
  have step := word32_val (Nat.lt_trans hi width)
  exact ⟨⟨rfl,rfl,word32_val width,word64_val lt,rank.symm ▸ hr,step.symm ▸ lo,step.symm ▸ hi⟩,
    he,⟨rfl,rfl⟩,rfl,word32_val (Nat.lt_trans hc chans),rank,step,word64_val off,word64_val bytes⟩

end BroadcastProof
