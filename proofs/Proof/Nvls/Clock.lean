import Proof.Nvls.Validate

/-! A cut retains the deadlines of delay-only stages. The latest
known parent gives a lower bound when a transport ACK or receive
frontier lacks a timestamp. A return leg has just one timed parent. -/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

theorem clock_iff (deadline delay latest : U64) (known : Bool) :
    validate.nvls.clock deadline delay latest known = ok true ↔
      latest.val + delay.val ≤ deadline.val ∧
        (known = true → latest.val + delay.val = deadline.val) := by
  have sub := U64.checked_sub_bv_spec deadline delay
  simp only [validate.nvls.clock,lift,bind_ok]
  cases h : U64.checked_sub deadline delay with
  | none =>
    rw [h] at sub
    simp at sub ⊢
    scalar_tac
  | some start =>
    rw [h] at sub
    have value := sub.2.1
    cases known <;> simp only [Bool.false_eq_true,↓reduceIte,Result.ok.injEq,
      decide_eq_true_eq,UScalar.eq_equiv] <;> scalar_tac

theorem after_known {deadline delay latest : U64} {known : Bool}
    (test : validate.nvls.clock deadline delay latest known = ok true)
    (wait : Nat) (earlier : wait ≤ latest.val) :
    wait + delay.val ≤ deadline.val :=
  (Nat.add_le_add_right earlier _).trans ((clock_iff ..).mp test).1

theorem reduction_deadline {p : Profile} {a : Rail} {j localNs : Nat} {time : Action → Nat}
    (h : p.valid = true) {deadline delay latest : U64}
    (cost : delay.val = p.duration a j) (last : latest.val = gate p j localNs time) :
    validate.nvls.clock deadline delay latest true = ok true ↔
      p.ready a j localNs ((p.inputs j).map time) = some deadline.val := by
  have fits : deadline.val < 2^64 := by scalar_tac
  rw [clock_iff,cost,last,timer_ready h]
  dsimp only
  split <;> simp <;> omega

theorem recipient_deadline {p : Profile} {a : Rail} {j : Nat} {deadline lead lane parent : U64}
    (service : lane.val + lead.val = a.service (p.range j).2)
    (test : validate.nvls.clock deadline lead parent true = ok true) :
    deadline.val + lane.val = parent.val + a.service (p.range j).2 ∧
    (p.arrival a j parent.val = some (deadline.val + lane.val) ↔
      deadline.val + lane.val < 2^64) := by
  have start := ((clock_iff ..).mp test).2 rfl
  have due : deadline.val + lane.val = parent.val + a.service (p.range j).2 := by omega
  exact ⟨due,by rw [due];simp [Profile.arrival]⟩

theorem multicast_clock {p : Profile} {a : Rail} {j : Nat} {first second : U64}
    {lead₁ lane₁ lead₂ lane₂ parent : U64}
    (cost₁ : lane₁.val + lead₁.val = a.service (p.range j).2)
    (cost₂ : lane₂.val + lead₂.val = a.service (p.range j).2)
    (one : validate.nvls.clock first lead₁ parent true = ok true)
    (two : validate.nvls.clock second lead₂ parent true = ok true) :
    first.val + lane₁.val = second.val + lane₂.val :=
  (recipient_deadline (p := p) (a := a) (j := j) cost₁ one).1.trans
    (recipient_deadline (p := p) (a := a) (j := j) cost₂ two).1.symm

variable {rate bytes duration reduce : U64} {k h j : U32}

theorem timer_iff (hr : 0 < rate.val) (hk : k.val < 2^31)
    (hh : 0 < h.val) (hj : j.val < k.val) :
    nvls.timer rate reduce bytes k h j = ok (some duration) ↔
      duration.val = timer rate.val reduce.val bytes.val (sharing k.val h.val j.val) := by
  obtain ⟨ans,call,eq⟩ := timer_refines rate reduce bytes k h j hr hk hh hj
  rw [call,Result.ok.injEq]
  have fit : duration.val < 2^64 := by scalar_tac
  constructor
  · rintro rfl
    split at eq
    · exact Option.some.inj eq
    · contradiction
  · intro value
    rw [← value,ite_eq_left fit] at eq
    cases ans with
    | none => contradiction
    | some t => exact congrArg some (UScalar.eq_of_val_eq (Option.some.inj eq))

/-- Subtract precisely the shared sender serialization at the first
stripe. The charge can be inferred only when the residual is positive. -/
theorem reduction_iff (hr : 0 < rate.val) (hk : k.val < 2^31)
    (hh : 0 < h.val) (active : 0 < k.val) :
    validate.nvls.reduction rate bytes k h duration = ok (some reduce) ↔
      0 < reduce.val ∧ duration.val = timer rate.val reduce.val bytes.val (sharing k.val h.val 0) := by
  obtain ⟨ans,call,eq⟩ := timer_refines rate 0#u64 bytes k h 0#u32 hr hk hh active
  simp only [timer,show (0#u64).val = 0 from rfl,show (0#u32).val = 0 from rfl,Nat.zero_add] at eq
  have fit : duration.val < 2^64 := by scalar_tac
  rw [validate.nvls.reduction,call,bind_ok,timer]
  cases ans with
  | none =>
    split at eq
    · contradiction
    · simp;omega
  | some send =>
    have amount : send.val = serialize rate.val (sharing k.val h.val 0 * bytes.val) := by
      split at eq
      · exact Option.some.inj eq
      · contradiction
    rw [← amount]
    by_cases le : duration ≤ send
    · have bound : duration.val ≤ send.val := le
      simp [le]
      omega
    obtain ⟨d,sub,v,_⟩ := success (U64.sub_spec (x := duration) (y := send) (by scalar_tac))
    simp only [le,↓reduceIte,sub,bind_ok,Result.ok.injEq,Option.some.injEq,UScalar.eq_equiv]
    scalar_tac

/-- The caller gives one observed singleton timer per stripe. There
is one positive latency for the entire schedule, even for sizes that
occur only once or for heads that send fewer stripes than others. -/
def Costs (rate : U64) (k h : U32) (size : U32 → U32)
    (payload duration : U32 → U64) (reduce : U64) : Prop :=
  validate.nvls.reduction rate (payload 0#u32) k h (duration 0#u32) = ok (some reduce) ∧
    ∀ i : U32, i.val < k.val → ∃ agreed,
      nvls.timer rate reduce (payload i) k h i = ok (some agreed) ∧
      validate.nvls.timing (size i) (duration i) agreed = ok true

theorem costs_iff (hr : 0 < rate.val) (hk : k.val < 2^31)
    (hh : 0 < h.val) (active : 0 < k.val)
    {size : U32 → U32} {payload duration : U32 → U64}
    (positive : ∀ i : U32, i.val < k.val → 0 < (payload i).val) :
    Costs rate k h size payload duration reduce ↔
      0 < reduce.val ∧ ∀ i : U32, i.val < k.val → (size i).val = 1 ∧
        (duration i).val =
          timer rate.val reduce.val (payload i).val (sharing k.val h.val i.val) := by
  unfold Costs
  rw [reduction_iff hr hk hh active]
  constructor
  · rintro ⟨⟨pos,_⟩,rows⟩
    refine ⟨pos,fun i hi => ?_⟩
    obtain ⟨agreed,call,test⟩ := rows i hi
    obtain ⟨one,_,rfl⟩ := (timing_iff ..).mp test
    exact ⟨one,(timer_iff hr hk hh hi).mp call⟩
  · rintro ⟨pos,rows⟩
    refine ⟨⟨pos,(rows 0#u32 active).2⟩,fun i hi => ?_⟩
    obtain ⟨one,time⟩ := rows i hi
    refine ⟨duration i,(timer_iff hr hk hh hi).mpr time,(timing_iff ..).mpr ⟨one,?_,rfl⟩⟩
    have extra : 0 < serialize rate.val (sharing k.val h.val i.val * (payload i).val) :=
      ceilDiv_pos (Nat.mul_pos (by decide) (Nat.mul_pos (sharing_bounds hi _).1 (positive i hi))) hr
    rw [time,timer]
    omega

theorem cost_unique (hr : 0 < rate.val) (hk : k.val < 2^31)
    (hh : 0 < h.val) (active : 0 < k.val)
    {size : U32 → U32} {payload duration : U32 → U64}
    (a : Costs rate k h size payload duration reduce)
    {ns : Nat} (first : (duration 0#u32).val =
      timer rate.val ns (payload 0#u32).val (sharing k.val h.val 0)) :
    ns = reduce.val := by
  exact Nat.add_right_cancel (first.symm.trans ((reduction_iff hr hk hh active).mp a.1).2)

end NvlsProof
