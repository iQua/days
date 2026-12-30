import Proof.Nvls.Scan
import Proof.Nvls.Layout

/-! The pure decisions in the executor's NVLS validator. The dimension
check precedes memory allocation. The position-map lookup fixes the
group, stage key and logical step, with a separate test for the role,
the source and the exact interval. The image omits the nominal head
list, chunk size, reduction latency and packet size. Additional timing
guards check the rate, propagation, service, effective packet size and
reduction against direct links. -/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

abbrev Stage := image.CollectiveStageIdentity

def Policy (s : Stage) : Prop :=
  s.channel_policy = .Nvls ∧ s.chunk_policy = .EqualRemainderLast

theorem policy_refines (s : Stage) :
    ∃ b, validate.nvls.policy s = ok b ∧
      (b = true ↔ (s.phase = .Reduce ∨ s.phase = .Broadcast) ∧ Policy s) := by
  cases tag : s.phase <;>
    simp only [validate.nvls.policy,tag,bind_ok,Bool.false_eq_true,↓reduceIte,reduceCtorEq]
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
    validate.nvls.policy s = ok true ↔ (s.phase = .Reduce ∨ s.phase = .Broadcast) ∧ Policy s := by
  obtain ⟨_,eq,ok⟩ := policy_refines s
  rw [eq,Result.ok.injEq,ok]

theorem owner_refines (id : U64) :
    ∃ out, validate.nvls.owner id = ok out ∧
      out.map (·.val) =
        if 2^62 ≤ id.val ∧ id.val < 2^63 then some ((id.val - 2^62) / 2^32) else none := by
  have shift62 : (1#u64 <<< 62#i32 : Result U64) = ok 4611686018427387904#u64 := rfl
  have shift63 : (1#u64 <<< 63#i32 : Result U64) = ok 9223372036854775808#u64 := rfl
  have shift32 : (1#u64 <<< 32#i32 : Result U64) = ok 4294967296#u64 := rfl
  have low : id ≥ 4611686018427387904#u64 ↔ 2^62 ≤ id.val := Iff.rfl
  have high : id < 9223372036854775808#u64 ↔ id.val < 2^63 := Iff.rfl
  simp only [validate.nvls.owner,shift62,shift63,shift32,low,high,bind_ok]
  by_cases lo : 2^62 ≤ id.val
  · by_cases hi : id.val < 2^63
    · obtain ⟨x,hx,xv,_⟩ := success (U64.sub_spec (x := id) (y := 4611686018427387904#u64) lo)
      obtain ⟨y,hy,yv⟩ := success (U64.div_spec x (y := 4294967296#u64) (by decide))
      refine ⟨some y,by simp only [lo,hi,↓reduceIte,hx,hy,bind_ok],?_⟩
      rw [ite_eq_left ⟨lo,hi⟩,Option.map_some,yv,xv]
      rfl
    · exact ⟨none,by simp only [lo,hi,↓reduceIte],by rw [ite_eq_right (by tauto)]; rfl⟩
  · exact ⟨none,by rw [ite_eq_right lo],by rw [ite_eq_right (by tauto)]; rfl⟩

theorem owner_timer (gid : U64) (j : U32) (hg : gid.val < 2^30) :
    ∃ id, nvls.timer_id gid j = ok id ∧ validate.nvls.owner id = ok (some gid) := by
  obtain ⟨id,run,val⟩ := timer_id_refines gid j hg
  obtain ⟨out,decode,ans⟩ := owner_refines id
  have small : j.val < 2^32 := by scalar_tac
  rw [val,ite_eq_left (timerId_bound hg small),timerId] at ans
  refine ⟨id,run,?_⟩
  cases out with
  | none => contradiction
  | some x =>
    rw [Option.map_some,Option.some.injEq] at ans
    have eq : x = gid := UScalar.eq_of_val_eq (by omega)
    rw [decode,eq]

private theorem guard {P : Prop} [Decidable P] (b : Bool) :
    (if P then ok b else ok false) = ok (decide P && b) := by
  split <;> simp_all

theorem shape_refines (total : U64) (h : U32) (chunk : U64) (k : U32) :
    validate.nvls.shape total h chunk k =
      ok (decide (0 < h.val ∧ 0 < chunk.val ∧ NvlsSpec.count total.val h.val chunk.val = k.val)) := by
  have ph : (h != 0#u32) = true ↔ 0 < h.val := by scalar_tac
  have pc : (chunk != 0#u64) = true ↔ 0 < chunk.val := by scalar_tac
  simp only [validate.nvls.shape,lift,bind_ok,ph,pc]
  by_cases hm : 0 < h.val
  · by_cases hb : 0 < chunk.val
    · obtain ⟨x,run,val⟩ := count_refines total h chunk hm hb
      simp only [hm,hb,↓reduceIte,run,bind_ok,UScalar.eq_equiv,val,widen,true_and]
    · simp [hb]
  · simp [hm]

theorem entry_count_refines (n : U32) (isTimer : Bool) (received : U32) (pos : 0 < n.val) :
    validate.nvls.entry_count n isTimer received =
      ok (decide (received.val = if isTimer then n.val - 1 else 0)) := by
  cases isTimer with
  | false => simp only [validate.nvls.entry_count,Bool.false_eq_true,↓reduceIte,bind_ok,
      UScalar.eq_equiv,show (0#u32).val = 0 from rfl]
  | true =>
    obtain ⟨x,run,val,_⟩ := success (U32.sub_spec (x := n) (y := 1#u32) pos)
    simp only [validate.nvls.entry_count,↓reduceIte,run,bind_ok,UScalar.eq_equiv,val,
      show (1#u32).val = 1 from rfl]

theorem entry_count_iff (n : U32) (isTimer : Bool) (received : U32) (pos : 0 < n.val) :
    validate.nvls.entry_count n isTimer received = ok true ↔
      received.val = if isTimer then n.val-1 else 0 := by
  rw [entry_count_refines _ _ _ pos,Result.ok.injEq,decide_eq_true_eq]

theorem gate_iff (ack : Option U64) (inbound : U32) (timer : U64) :
    validate.nvls.gate ack inbound timer = ok true ↔ ack = some timer ∧ inbound.val = 0 := by
  cases ack <;> simp only [validate.nvls.gate,guard,Result.ok.injEq,Bool.and_eq_true,
    decide_eq_true_eq,Option.some.injEq,Bool.false_eq_true,reduceCtorEq,false_and]
  rw [UScalar.eq_equiv (x := inbound)]
  rfl

theorem timing_iff (size : U32) (duration agreed : U64) :
    validate.nvls.timing size duration agreed = ok true ↔
      size.val = 1 ∧ 1 < duration.val ∧ duration = agreed := by
  have positive : duration > 1#u64 ↔ 1 < duration.val := Iff.rfl
  have one : size = 1#u32 ↔ size.val = 1 := by scalar_tac
  simp only [validate.nvls.timing,positive,one,guard,Result.ok.injEq,
    Bool.and_eq_true,decide_eq_true_eq]

theorem receipt_iff (s : Stage) (channel : U32) :
    validate.nvls.receipt s channel = ok true ↔ s.channel = channel ∧ s.phase = .Reduce := by
  cases ph : s.phase <;> simp [validate.nvls.receipt,ph,guard]

theorem bind_iff (slot value out : U64) :
    validate.nvls.bind slot value = ok (true,out) ↔
      (slot = core.num.U64.MAX ∨ slot = value) ∧ out = value := by
  by_cases first : slot = core.num.U64.MAX
  · simp only [validate.nvls.bind,first,↓reduceIte,Result.ok.injEq,Prod.mk.injEq]
    simp [eq_comm]
  · simp only [validate.nvls.bind,first,↓reduceIte,Result.ok.injEq,Prod.mk.injEq,decide_eq_true_eq]
    grind

theorem service_iff (lane lead delay : U64) :
    validate.nvls.service lane lead = ok (some delay) ↔
      0 < lane.val ∧ 0 < lead.val ∧ delay.val = lane.val + lead.val := by
  have ready := U64.checked_add_bv_spec lane lead
  by_cases lz : lane = 0#u64
  · subst lane
    simp [validate.nvls.service]
  by_cases sz : lead = 0#u64
  · subst lead
    simp [validate.nvls.service]
  have pl : 0 < lane.val := by scalar_tac
  have ps : 0 < lead.val := by scalar_tac
  simp only [validate.nvls.service,lz,sz,↓reduceIte,pl,ps,true_and,Result.ok.injEq]
  cases add : U64.checked_add lane lead with
  | none =>
    rw [add] at ready
    have high : 2^64 ≤ lane.val + lead.val := by scalar_tac
    have low : delay.val < 2^64 := by scalar_tac
    constructor
    · intro eq
      contradiction
    · intro eq
      omega
  | some x =>
    rw [add] at ready
    rw [Option.some.injEq,UScalar.eq_equiv,ready.2.1,eq_comm]


theorem service_none_iff (lane lead : U64) :
    validate.nvls.service lane lead = ok none ↔
      lane.val = 0 ∨ lead.val = 0 ∨ 2^64 ≤ lane.val + lead.val := by
  have ready := U64.checked_add_bv_spec lane lead
  by_cases lz : lane = 0#u64
  · subst lane
    simp [validate.nvls.service]
  by_cases sz : lead = 0#u64
  · subst lead
    simp [validate.nvls.service]
  have pl : 0 < lane.val := by scalar_tac
  have ps : 0 < lead.val := by scalar_tac
  simp only [validate.nvls.service,lz,sz,↓reduceIte,Result.ok.injEq]
  cases add : U64.checked_add lane lead with
  | none =>
    rw [add] at ready
    have high : 2^64 ≤ lane.val + lead.val := by scalar_tac
    exact ⟨fun _ => .inr (.inr high),fun _ => rfl⟩
  | some x =>
    rw [add] at ready
    have high : lane.val + lead.val < 2^64 := by scalar_tac
    exact ⟨fun contra => by contradiction,fun bad => by omega⟩

/-! ## The import dimension guard -/

def Dimensions (id n total k : Nat) (counts : Bool) (width previous hosts : Nat) : Prop :=
  id < 2^30 ∧ hosts < 2^32 ∧ 2 ≤ n ∧ 0 < total ∧ 0 < k ∧ k < 2^32 ∧
  counts = true ∧ k * (2*n-1) < 2^32 ∧ 0 < width ∧ (previous = 0 ∨ previous = width) ∧
  width + k ≤ 2^32 ∧ hosts % width = 0

private theorem judge_product (k : U64) (n : U32) (lo : 2 ≤ n.val) :
    ∃ x y z : U128, 2#u128 * UScalar.cast .U128 n = ok x ∧ x - 1#u128 = ok y ∧
      UScalar.cast .U128 k * y = ok z ∧
      (z ≤ UScalar.cast .U128 core.num.U32.MAX ↔ k.val * (2*n.val-1) < 2^32) := by
  have wt (a : U32) : (UScalar.cast .U128 a).val = a.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    scalar_tac
  have wk : (UScalar.cast .U128 k).val = k.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    scalar_tac
  obtain ⟨x,hx,xv⟩ := success (U128.mul_spec (x := 2#u128) (y := UScalar.cast .U128 n)
    (by rw [wt];scalar_tac))
  rw [wt] at xv
  change x.val = 2 * n.val at xv
  obtain ⟨y,hy,yv,_⟩ := success (U128.sub_spec (x := x) (y := 1#u128) (by scalar_tac))
  change y.val = x.val-1 at yv
  have cap := Nat.mul_lt_mul_of_lt_of_lt (show k.val < 2^64 by scalar_tac)
    (show y.val < 2^64 by scalar_tac)
  obtain ⟨z,hz,zv⟩ := success (U128.mul_spec (x := UScalar.cast .U128 k) (y := y)
    (by rw [wk,U128.max_eq];omega))
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  change z.val ≤ (UScalar.cast .U128 core.num.U32.MAX).val ↔ _
  rw [wt,zv,wk,yv,xv,show core.num.U32.MAX.val = 2^32-1 from rfl]
  omega

private theorem decline {P : Prop} [Decidable P] {run : Result Bool}
    (h : P → run = ok false) : (if P then run else ok false) = ok false := by
  split
  · exact h (by assumption)
  · rfl

theorem judge_refines (id : U64) (n : U32) (total k : U64) (counts : Bool)
    (width previous : U32) (hosts : U64) :
    ∃ b, validate.nvls.judge (id,n,total) k counts width previous hosts = ok b ∧
      (b = true ↔ Dimensions id.val n.val total.val k.val counts width.val previous.val hosts.val) := by
  have shift30 : (1#u64 <<< 30#i32 : Result U64) = ok 1073741824#u64 := rfl
  have shift32 : (1#u64 <<< 32#i32 : Result U64) = ok 4294967296#u64 := rfl
  have idBound : id < 1073741824#u64 ↔ id.val < 2^30 := Iff.rfl
  have hostBound : hosts < 4294967296#u64 ↔ hosts.val < 2^32 := Iff.rfl
  have two : n ≥ 2#u32 ↔ 2 ≤ n.val := Iff.rfl
  have posT : total > 0#u64 ↔ 0 < total.val := Iff.rfl
  have posK : k > 0#u64 ↔ 0 < k.val := Iff.rfl
  have kBound : k ≤ UScalar.cast .U64 core.num.U32.MAX ↔ k.val < 2^32 := by
    change k.val ≤ (UScalar.cast .U64 core.num.U32.MAX).val ↔ _
    rw [widen,show core.num.U32.MAX.val = 2^32-1 from rfl]
    omega
  have posW : (width != 0#u32) = true ↔ 0 < width.val := by scalar_tac
  simp only [validate.nvls.judge,uncurry_apply_pair,shift30,shift32,lift,bind_ok,idBound,hostBound,two,posT,posK,
    kBound,posW,Dimensions]
  by_cases good : id.val < 2^30 ∧ hosts.val < 2^32 ∧ 2 ≤ n.val ∧ 0 < total.val ∧
      0 < k.val ∧ k.val < 2^32 ∧ counts = true
  · obtain ⟨hid,host,lo,ht,hk,bk,hc⟩ := good
    obtain ⟨x,y,z,hx,hy,hz,cond⟩ := judge_product k n lo
    simp only [hid,host,lo,ht,hk,bk,hc,↓reduceIte,hx,hy,hz,bind_ok,cond,true_and]
    by_cases pos : 0 < width.val
    · obtain ⟨last,add,lv⟩ := success (U64.add_spec (x := UScalar.cast .U64 width)
        (y := k) (by rw [widen];scalar_tac))
      obtain ⟨rem,modl,rv⟩ := success (U64.rem_spec hosts (y := UScalar.cast .U64 width)
        (by rw [widen]; omega))
      have check : last ≤ 4294967296#u64 ↔ width.val + k.val ≤ 2^32 := by
        change last.val ≤ _ ↔ _
        rw [lv,widen]
        rfl
      simp only [pos,↓reduceIte,add,modl,bind_ok,check,UScalar.eq_equiv,rv,widen,
        show (0#u64).val = 0 from rfl,show (0#u32).val = 0 from rfl,guard,true_and]
      by_cases prev : previous.val = 0
      · simp only [prev,↓reduceIte,true_or,true_and,guard]
        exact ⟨_,rfl,by simp only [Bool.and_eq_true,decide_eq_true_eq]⟩
      · simp only [prev,↓reduceIte,false_or,guard]
        exact ⟨_,rfl,by simp only [Bool.and_eq_true,decide_eq_true_eq]⟩
    · exact ⟨false,by simp [pos],by simp [pos]⟩
  · refine ⟨false,?_,⟨by simp,?_⟩⟩
    case refine_2 =>
      rintro ⟨hid,host,lo,ht,hk,bk,hc,_⟩
      exact (good ⟨hid,host,lo,ht,hk,bk,hc⟩).elim
    refine decline fun hid => decline fun host => decline fun lo => decline fun ht =>
      decline fun hk => decline fun bk => decline fun hc => ?_
    exact (good ⟨hid,host,lo,ht,hk,bk,hc⟩).elim

theorem judge_iff (id : U64) (n : U32) (total k : U64) (counts : Bool)
    (width previous : U32) (hosts : U64) :
    validate.nvls.judge (id,n,total) k counts width previous hosts = ok true ↔
      Dimensions id.val n.val total.val k.val counts width.val previous.val hosts.val := by
  obtain ⟨_,run,iff⟩ := judge_refines id n total k counts width previous hosts
  rw [run,Result.ok.injEq,iff]

/-! ## The stage bound by the position index -/

def senderOf (phase : image.CollectivePhase) (head step : Nat) :=
  match phase with
  | .Reduce => peer head step
  | _ => head

theorem row_refines (s : Stage) (h : U32) (first : U64) (j head : U32)
    (hm : 0 < h.val) (hb : 0 < first.val)
    (hj : j.val < count s.declared_total_bytes.val h.val first.val) (lo : 0 < s.step.val) :
    ∃ yes, validate.nvls.row s h first j head = ok yes ∧
      (yes = true ↔
        s.rank.val = senderOf s.phase head.val s.step.val ∧
        (s.chunk_offset_bytes.val,s.chunk_bytes.val) =
          stripe s.declared_total_bytes.val h.val first.val j.val) := by
  obtain ⟨offset,bytes,run,v⟩ := stripe_refines s.declared_total_bytes h first j hm hb hj
  obtain ⟨sender,src,sv⟩ := peer_refines head s.step lo
  cases tag : s.phase <;>
    simp only [validate.nvls.row,tag,run,uncurry_apply_pair,bind_ok,src,guard,← v,Prod.mk.injEq,
      UScalar.eq_equiv,sv,senderOf] <;>
    exact ⟨_,rfl,by simp only [Bool.and_eq_true,decide_eq_true_eq]⟩

theorem row_iff (s : Stage) (h : U32) (first : U64) (j head : U32)
    (hm : 0 < h.val) (hb : 0 < first.val)
    (hj : j.val < count s.declared_total_bytes.val h.val first.val) (lo : 0 < s.step.val) :
    validate.nvls.row s h first j head = ok true ↔
      s.rank.val = senderOf s.phase head.val s.step.val ∧
        (s.chunk_offset_bytes.val,s.chunk_bytes.val) = stripe s.declared_total_bytes.val h.val first.val j.val := by
  obtain ⟨_,run,spec⟩ := row_refines s h first j head hm hb hj lo
  rw [run,Result.ok.injEq,spec]


def word32 (x : Nat) : U32 :=
  UScalar.ofNatCore (x % 2^UScalarTy.U32.numBits) (Nat.mod_lt x (Nat.two_pow_pos _))

def word64 (x : Nat) : U64 :=
  UScalar.ofNatCore (x % 2^UScalarTy.U64.numBits) (Nat.mod_lt x (Nat.two_pow_pos _))

theorem word32_val {x : Nat} (h : x < 2^32) : (word32 x).val = x := by
  rw [word32,UScalar.ofNatCore_val_eq,UScalarTy.U32_numBits_eq,Nat.mod_eq_of_lt h]

theorem word64_val {x : Nat} (h : x < 2^64) : (word64 x).val = x := by
  rw [word64,UScalar.ofNatCore_val_eq,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt h]

def phaseOf : Action → image.CollectivePhase
  | .deliver .. => .Broadcast
  | _ => .Reduce

def stepOf (p : Profile) : Action → Nat
  | .send j r | .deliver j r => NvlsSpec.step (p.head j) r
  | .reduce _ => 1

def stageOf (p : Profile) (id : U64) (width : U32) (e : Action) : Stage :=
  { collective_id := id, algorithm := .NvlsAllReduce, channel := word32 (channel width.val e.index)
    group_size := word32 p.ranks, declared_total_bytes := word64 p.total
    rank := word32 (e.source p), phase := phaseOf e, step := word32 (stepOf p e)
    chunk_policy := .EqualRemainderLast, channel_policy := .Nvls
    chunk_offset_bytes := word64 (p.range e.index).1, chunk_bytes := word64 (p.range e.index).2
    rendezvous := none }

/-- The fields already fixed by common metadata and the position lookup.
The step is one-based in the nonhead list in both directions. -/
structure Position (p : Profile) (id : U64) (width : U32) (e : Action) (s : Stage) : Prop where
  group : s.collective_id = id
  algorithm : s.algorithm = .NvlsAllReduce
  size : s.group_size.val = p.ranks
  total : s.declared_total_bytes.val = p.total
  phase : s.phase = phaseOf e
  channel : s.channel.val = NvlsSpec.channel width.val e.index
  step : s.step.val = stepOf p e

structure RowMatches (p : Profile) (id : U64) (width : U32) (e : Action) (s : Stage) : Prop
    extends Position p id width e s where
  member : e ∈ p.actions
  wire : e.isTimer = false
  policy : Policy s
  rank : s.rank.val = e.source p
  offset : s.chunk_offset_bytes.val = (p.range e.index).1
  bytes : s.chunk_bytes.val = (p.range e.index).2

variable {p : Profile} {e : Action} {id : U64} {width : U32} {s : Stage}

theorem stepOf_bounds (h : p.valid = true) (he : e ∈ p.actions) :
    0 < stepOf p e ∧ stepOf p e < p.ranks := by
  have ok := (mem_actions h).mp he
  cases e with
  | reduce j => exact ⟨Nat.zero_lt_one,ranks_two h⟩
  | send j r | deliver j r => exact step_bounds (head_lt h j) ok.2.1 ok.2.2

theorem stageOf_matches (h : p.valid = true) (he : e ∈ p.actions) (wire : e.isTimer = false)
    (id : U64) (width : U32) (bound : width.val + p.stripes ≤ 2^32) :
    RowMatches p id width e (stageOf p id width e) := by
  have index := action_index_lt h he
  have endByte := range_end h index
  have total := total_bound h
  have src := (action_bounds h he).1
  have step := (stepOf_bounds h he).2
  have high := rank_bound h
  refine ⟨⟨rfl,rfl,word32_val high,word64_val total,rfl,word32_val ?_,word32_val (by omega)⟩,
    he,wire,⟨rfl,rfl⟩,word32_val (by omega),word64_val (by omega),word64_val (by omega)⟩
  unfold channel
  omega

theorem sender_exact (h : p.valid = true) (he : e ∈ p.actions) (wire : e.isTimer = false) :
    senderOf (phaseOf e) (p.head e.index) (stepOf p e) = e.source p := by
  have ok := (mem_actions h).mp he
  cases e with
  | send j r => exact peer_step ok.2.2
  | reduce j => contradiction
  | deliver j r => rfl

theorem matches_iff (h : p.valid = true) (he : e ∈ p.actions) (wire : e.isTimer = false)
    (pos : Position p id width e s) (m head j : U32) (first : U64)
    (hm : m.val = p.heads.length) (hh : head.val = p.head e.index)
    (hj : j.val = e.index) (hf : first.val = p.chunk) :
    validate.nvls.policy s = ok true ∧ validate.nvls.row s m first j head = ok true ↔
      RowMatches p id width e s := by
  have active : s.phase = .Reduce ∨ s.phase = .Broadcast := by
    rw [pos.phase]
    cases e <;> simp [phaseOf]
  have inside : j.val < count s.declared_total_bytes.val m.val first.val := by
    rw [pos.total,hm,hj,hf]
    exact action_index_lt h he
  have lo : 0 < s.step.val := by rw [pos.step]; exact (stepOf_bounds h he).1
  rw [policy_iff,row_iff _ _ _ _ _ (by rw [hm];exact heads_pos h)
    (by rw [hf];exact chunk_pos h) inside lo, and_iff_right active,pos.phase,pos.step,pos.total,
    hm,hh,hj,hf,sender_exact h he wire,Prod.mk.injEq]
  exact ⟨fun ⟨pol,src,off,bytes⟩ => ⟨pos,he,wire,pol,src,off,bytes⟩,
    fun ok => ⟨ok.policy,ok.rank,ok.offset,ok.bytes⟩⟩

theorem RowMatches.common_bounds (hm : RowMatches p id width e s) (h : p.valid = true) :
    2 ≤ s.group_size.val ∧ s.rank.val < s.group_size.val ∧
      0 < s.step.val ∧ s.step.val < s.group_size.val ∧
      0 < s.declared_total_bytes.val ∧ 0 < s.chunk_bytes.val ∧
      s.chunk_offset_bytes.val + s.chunk_bytes.val < 2^64 := by
  rw [hm.rank,hm.size,hm.step,hm.total,hm.bytes,hm.offset]
  have index := action_index_lt h hm.member
  have step := stepOf_bounds h hm.member
  exact ⟨ranks_two h,(action_bounds h hm.member).1,step.1,step.2,total_pos h,range_pos h index,
    Nat.lt_of_le_of_lt (range_end h index) (total_bound h)⟩

end NvlsProof
