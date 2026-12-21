import Proof.Recursive.Activation

/-!
# Stage counters at a partial cut

The arithmetic here is the word layout in `device_stage.rs` and the
successor updates in `cuda_kernels.cu` and `metal_kernels.metal`. It is
a boundary calculation on the shared release proof. It assumes a valid
index, a fresh local completion or the target's previous in-order byte
credit. It does not model the execution of either kernel.
-/

namespace StageBounds

open Aeneas Aeneas.Std Result Protocols RustTrees.image StageRelease

/-- Include every existing control bit in the low half of the word. -/
def packed (low done need : Nat) : BitVec 64 :=
  BitVec.ofNat 64 low ||| (BitVec.ofNat 64 done <<< 32) ||| (BitVec.ofNat 64 need <<< 48)

private theorem disjoint {x : Nat} (s y : Nat) (h : x < 2 ^ s) :
    x ||| (y * 2 ^ s) = x + y * 2 ^ s := by
  have div := Nat.mod_add_div (x ||| (y * 2 ^ s)) (2 ^ s)
  rw [Nat.or_div_two_pow, Nat.or_mod_two_pow, Nat.mod_eq_of_lt h, Nat.mul_mod_left,
    Nat.or_zero, Nat.div_eq_of_lt h, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.zero_or,
    Nat.mul_comm (2 ^ s)] at div
  exact div.symm

private theorem packed_value {low done need : Nat} (bits : low < 2^32) (valid : done ≤ need)
    (cap : need ≤ 65535) :
    (packed low done need).toNat = low + done * 2^32 + need * 2^48 := by
  simp only [packed, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show low < 2^64 by omega),
    Nat.mod_eq_of_lt (show done < 2^64 by omega),
    Nat.mod_eq_of_lt (show need < 2^64 by omega),
    Nat.mod_eq_of_lt (show done * 2^32 < 2^64 by omega),
    Nat.mod_eq_of_lt (show need * 2^48 < 2^64 by omega), disjoint 32 _ bits,
    disjoint 48 _ (by omega)]

/-- The readback fields and the kernel's two comparisons use these
exact extractions. The 65535 cap is imposed only on local predecessors. -/
def Fields (flags : BitVec 64) (low done need : Nat) : Prop :=
  flags.toNat % 2^32 = low ∧ ((flags >>> 32) &&& (65535 : BitVec 64)).toNat = done ∧
    (flags >>> 48).toNat = need

theorem packed_fields {low done need : Nat} (bits : low < 2^32) (valid : done ≤ need)
    (cap : need ≤ 65535) : Fields (packed low done need) low done need := by
  unfold Fields
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    show (65535 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    packed_value bits valid cap]
  omega

variable {t : List Nat} {d : StageDependencies} {finished : Nat → Bool}
    {frontier total : Nat → Nat} {i : Nat}

/-- A fresh completion cannot carry out of the 16-bit field. This also
covers the transition to exactly 65535. `after` is the arithmetic word
before setting the local-complete bit. -/
theorem local_join (h : Counted t d finished frontier total) {first count : U32}
    (join : d.local = .Join first count) (cap : count.val ≤ 65535)
    {low : Nat} (bits : low < 2^32) (hit : i ∈ members t d.local)
    (fresh : finished i = false) :
    let flags := packed low d.local_completed.val count.val
    let after := flags + ((1 : BitVec 64) <<< 32)
    Fields flags low d.local_completed.val count.val ∧
    after.toNat = flags.toNat + 2^32 ∧
    ∃ n : U32, d.local_completed + 1#u32 = ok n ∧
      Fields after low n.val count.val ∧ n.val ≤ count.val ∧
      Counted t {d with local_completed := n}
        (Function.update finished i true) frontier total := by
  obtain ⟨c,run,len⟩ := h.localRun.count
  rw [join,StagePredecessors.count,Result.ok.injEq] at run
  subst c
  have lt : d.local_completed.val < count.val := by
    rw [h.completed,len]
    exact Nat.lt_of_le_of_ne (List.length_filter_le _ _) fun eq =>
      Bool.false_ne_true (fresh.symm.trans (List.length_filter_eq_length_iff.mp eq i hit))
  obtain ⟨n,add,next⟩ := h.local_step i hit fresh
  obtain ⟨x,hx,value⟩ := success (U32.add_spec (x := d.local_completed) (y := 1#u32)
    (by scalar_tac))
  rw [add,Result.ok.injEq] at hx
  subst x
  change n.val = d.local_completed.val + 1 at value
  have valid : n.val ≤ count.val := by omega
  have exactStep : (packed low d.local_completed.val count.val +
      ((1 : BitVec 64) <<< 32)).toNat =
      (packed low d.local_completed.val count.val).toNat + 2^32 := by
    rw [BitVec.toNat_add, show ((1 : BitVec 64) <<< 32).toNat = 2^32 from rfl,
      packed_value bits lt.le cap, Nat.mod_eq_of_lt (by omega)]
  have eq : packed low d.local_completed.val count.val + ((1 : BitVec 64) <<< 32) =
      packed low n.val count.val := by
    apply BitVec.eq_of_toNat_eq
    rw [exactStep, packed_value bits lt.le cap, packed_value bits valid cap]
    omega
  refine ⟨packed_fields bits lt.le cap, exactStep, n, add, ?_, valid, next⟩
  rw [eq]
  exact packed_fields bits valid cap

/-- Inline dependency updates use the arriving flow's whole frontier.
For a join only its advance since the preceding credit is added. -/
def received (d : StageDependencies) (credit next : U64) : BitVec 64 :=
  match d.inbound with
  | .Join .. => d.inbound_bytes_received.bv + (next.bv - credit.bv)
  | _ => next.bv

/-- At any partial cut the device calculation and the checked scalar
addition produce the same word. The unchanged-count fast path is taken
exactly for a repeated frontier, including a duplicate delivery. -/
theorem inbound (h : Counted t d finished frontier total) (hit : i ∈ members t d.inbound)
    {credit next : U64} (prev : credit.val = frontier i) (mono : credit.val ≤ next.val)
    (bound : next.val ≤ total i) :
    ∃ advance n : U64, next - credit = ok advance ∧
      d.inbound_bytes_received.checked_add advance = some n ∧
      received d credit next = n.bv ∧
      n.val = d.inbound_bytes_received.val + (next.val - credit.val) ∧
      (n = d.inbound_bytes_received ↔ next = credit) ∧
      n.val ≤ d.inbound_predecessor_bytes.val ∧
      Counted t {d with inbound_bytes_received := n}
        finished (Function.update frontier i next.val) total := by
  obtain ⟨advance,sub,value,_,diff⟩ := success (U64.sub_bv_spec mono)
  have inc : frontier i + advance.val = next.val := by rw [← prev,value,Nat.add_sub_of_le mono]
  obtain ⟨n,add,le,cut⟩ := h.inbound_step i hit advance (inc.symm ▸ bound)
  rw [inc] at cut
  have spec := U64.checked_add_bv_spec d.inbound_bytes_received advance
  rw [add] at spec
  have sum := spec.2.1
  rw [value] at sum
  refine ⟨advance,n,sub,add,?_,sum,?_,le,cut⟩
  · unfold received
    cases form : d.inbound with
    | None => simp [form,members,pred,FlowSpec.Pred.members] at hit
    | Join first count =>
      exact (spec.2.2.trans (congrArg (d.inbound_bytes_received.bv + ·) diff)).symm
    | One id =>
      have eq := h.received
      simp only [form,members,pred,FlowSpec.Pred.members,List.mem_singleton] at hit eq
      subst i
      simp at eq
      apply BitVec.eq_of_toNat_eq
      rw [UScalar.bv_toNat,UScalar.bv_toNat, sum,eq,← prev,Nat.add_sub_of_le mono]
  · scalar_tac

open RecursiveCompiler RecursiveSpec CollectiveProof
open TreeProof (progress toRun)
open DependencySpec (Group Plan)

/-- The device cap applies to distinct resolved local IDs. Different
dependency paths to the same flow consume only one counter position. -/
theorem local_capacity {idf : SKey → Nat} {acks inbound : List SKey}
    {bytes : Nat} {record : Dependencies}
    (read : Reads idf acks inbound bytes t record)
    (run : Run t (toRun record.local)) :
    ∃ count : U32, (toRun record.local).count = ok count ∧
      count.val = (acks.map idf).dedup.length := by
  obtain ⟨count,num,len⟩ := run.count
  refine ⟨count,num,len.trans ?_⟩
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (run.1.imp Nat.ne_of_lt) (List.nodup_dedup _)).mpr
  intro i
  rw [List.mem_dedup, read.1.2 i]

private theorem singleton {dep : StagePredecessors} (run : Run t dep)
    (read : FlowSpec.Ascending [i] (members t dep)) :
    ∃ id : U64, dep = .One id ∧ id.val = i := by
  have eq := ascending_unique read ⟨by simp,fun _ => Iff.rfl⟩
  cases dep with
  | None => contradiction
  | One id => exact ⟨id,rfl,List.cons.inj eq |>.1⟩
  | Join first count =>
    obtain ⟨n,num,len⟩ := run.count
    rw [StagePredecessors.count,Result.ok.injEq] at num
    subst n
    rw [eq,List.length_singleton] at len
    have lower : 2 ≤ count.val := run.2.1
    omega

/-- Every internal edge, including the scatter-to-gather transition,
uses two inline IDs. No device join count or additional predecessor
storage is required. At an arbitrary partial cut both counters and the
actual gate refer to these same two flows and the previous chunk size. -/
theorem internal_cut {P : Plan} {depth : String → Nat} {ord : String → U64} {q : Group}
    {p : Profile} {stamp : Stamp} {a b e : Edge} {idf : SKey → Nat}
    {record : Dependencies} {done : U32} {bytes : U64}
    (internal : e.waits p = some (a,b))
    (read : Reads idf (required P depth ord q p stamp e).1
      (required P depth ord q p stamp e).2 (demand P depth q p e) t record)
    (cut : Counted t (progress record done bytes) finished frontier total) :
    ∃ x y : U64, toRun record.local = .One x ∧ x.val = idf (stageKey stamp a) ∧
      toRun record.inbound = .One y ∧ y.val = idf (stageKey stamp b) ∧
      done.val = (finished x.val).toNat ∧ bytes.val = frontier y.val ∧
      total y.val = (b.chunk p).2 ∧
      (progress record done bytes).prerequisites_complete =
        ok (finished x.val && decide (frontier y.val = (b.chunk p).2)) := by
  simp only [Reads, required, demand, internal, List.map_cons, List.map_nil] at read
  obtain ⟨x,hx,ex⟩ := singleton cut.localRun read.1
  obtain ⟨y,hy,ey⟩ := singleton cut.inboundRun read.2.1
  have size := cut.required
  have lo := cut.completed
  have inc := cut.received
  have gate := cut.release_refines
  simp only [progress] at hx hy lo inc size gate
  simp only [hx,hy,members,pred,FlowSpec.Pred.members,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,List.all_cons,List.all_nil,Bool.and_true] at lo inc size gate
  have chunk := size.symm.trans read.2.2
  refine ⟨x,y,hx,ex,hy,ey,?_,inc,chunk,?_⟩
  · rw [lo]; cases v : finished x.val <;> simp [v]
  · simp only [progress,hx,hy,gate,chunk]

end StageBounds
