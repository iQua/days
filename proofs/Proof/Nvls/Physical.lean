import Proof.Nvls.Clock
import Proof.Nvls.Service
import Proof.Nvls.Source

/-! Recheck the physical charges from the observed timer roles and wire
delays. Only the active head cycle and first byte count are visible at
import. Timing must still hold for every stripe of the original profile. -/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

def Index.timerData (a : Index) (i : U32) : U32 × U64 :=
  match (a.row (.reduce i.val)).kind with
  | .timer _ _ size time => (size,time)
  | .wire _ => (0#u32,0#u64)

def Index.payload (a : Index) (d : U64) (i : U32) : U64 :=
  word64 ((a.reconstructed d).range i.val).2

def Index.Charges (a : Index) (rate d : U64) : Prop :=
  Costs rate (word32 a.k.val) (word32 a.slots.length) (fun i => (a.timerData i).1)
    (a.payload d) (fun i => (a.timerData i).2) d

def Index.Measured (a : Index) (d b t : U64) : Prop :=
  ∃ i : U32, i.val < a.k.val ∧ b = a.payload d i ∧ t = a.delay b.val

def Index.Wires (a : Index) (rate prop d : U64) : Prop :=
  ∃ b t : U64, a.Measured d b t ∧
    (∀ y v, a.Measured d y v → y.val ≤ b.val) ∧
    ∃ packet, validate.nvls.mtu b rate prop t = ok (some packet) ∧
      ∀ y v, a.Measured d y v → validate.nvls.transfer y rate prop packet v = ok true

variable {a : Index} {p : Profile} {rail : Rail} {hosts : List Nat} {rate prop : U64}

theorem Source.payload (q : Source a p rail hosts) (i : U32) (hi : i.val < a.k.val) :
    (a.payload (word64 p.reduceNs) i).val = (p.range i.val).2 := by
  rw [q.stripes] at hi
  have rb := (limits q.valid).2.2.2.2.2.2.2.2.2.1
  have h : (p.range i.val).2 < 2^64 := by
    have := range_end q.valid hi
    have := total_bound q.valid
    omega
  rw [Index.payload,q.shape.recovered (d := word64 p.reduceNs) (word64_val rb),canonical_range q.valid hi,word64_val h]

theorem Source.timerData (q : Source a p rail hosts) (i : U32) (hi : i.val < a.k.val) :
    (a.timerData i).1.val = 1 ∧ (a.timerData i).2.val = p.duration rail i.val := by
  rw [q.stripes] at hi
  have ok : Action.reduce i.val ∈ p.actions := (mem_actions q.valid).mpr hi
  have role := (q.rows _ ok).role
  have fit : p.duration rail i.val < 2^64 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := (admitted_iff ..).mp q.admitted
    exact (all i.val hi).2.2.2.1
  rw [Index.timerData,role]
  exact ⟨rfl,word64_val fit⟩

theorem Source.charges (q : Source a p rail hosts) (link : rate.val = rail.rate) :
    a.Charges rate (word64 p.reduceNs) := by
  have v := q.valid
  have hk := stripes_bound v
  have k : (word32 a.k.val).val = a.k.val := word32_val (by rw [q.stripes];omega)
  have hl : a.slots.length ≤ p.stripes := by
    rw [q.shape.headsLength,active_heads]; exact Nat.min_le_left ..
  have h := word32_val (show a.slots.length < 2^32 by omega)
  have hr : 0 < rate.val := by rw [link]; exact ((admitted_iff ..).mp q.admitted).2.2.2.2.2.2.2.2.1
  have rb := (limits v).2.2.2.2.2.2.2.2.2.1
  unfold Index.Charges
  apply (costs_iff hr (by rw [k,q.stripes]; exact hk)
    (by rw [h,q.shape.headsLength]; exact heads_pos q.shape.valid)
    (by rw [k,q.stripes]; exact stripes_pos v) (payload := a.payload (word64 p.reduceNs))
    (by
      intro i hi
      rw [k] at hi
      rw [q.payload i hi]
      exact range_pos v (q.stripes ▸ hi))).mpr
  refine ⟨by rw [word64_val rb]; exact (limits v).2.2.2.2.2.2.2.2.1,?_⟩
  intro i hi
  rw [k] at hi
  obtain ⟨one,time⟩ := q.timerData i hi
  refine ⟨one,?_⟩
  rw [time,link,word64_val rb,q.payload i hi,k,h,q.shape.headsLength,q.stripes]
  have share := canonical_share v (j := i.val) (q.stripes ▸ hi)
  rw [canonical_stripes v] at share
  rw [share]
  rfl

private theorem peak (f : Nat → Nat) {k : Nat} (hk : 0 < k) :
    ∃ i < k, ∀ j < k, f j ≤ f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases pos : 0 < k
    · obtain ⟨i,hi,all⟩ := ih pos
      rcases Nat.le_total (f k) (f i) with le | le
      · refine ⟨i,by omega,fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · exact all j lt
        · exact le
      · refine ⟨k,by omega,fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · exact (all j lt).trans le
        · exact Nat.le_refl _
    · exact ⟨0,by omega,fun j hj => by rw [show j = 0 by omega]⟩

theorem Source.measured (q : Source a p rail hosts) (b t : U64) :
    a.Measured (word64 p.reduceNs) b t ↔
      ∃ j < p.stripes, b.val = (p.range j).2 ∧ t.val = rail.service b.val := by
  constructor
  · rintro ⟨i,hi,rfl,rfl⟩
    have bound : i.val < p.stripes := q.stripes ▸ hi
    refine ⟨i.val,bound,q.payload i hi,?_⟩
    rw [q.payload i hi]
    exact q.delay i.val bound
  · rintro ⟨j,hj,size,time⟩
    have small : j < 2^32 := by have := stripes_bound q.valid; omega
    have active : (word32 j).val < a.k.val := by rw [word32_val small,q.stripes]; exact hj
    refine ⟨_,active,UScalar.eq_of_val_eq ?_,UScalar.eq_of_val_eq ?_⟩
    · rw [q.payload _ active,word32_val small,size]
    · rw [time,size,q.delay _ hj]

theorem Source.wires (q : Source a p rail hosts) (link : rate.val = rail.rate)
    (flight : prop.val = 2 * rail.prop) : a.Wires rate prop (word64 p.reduceNs) := by
  obtain ⟨_,_,_,_,_,_,_,_,hr,_,hm,fit,_,_⟩ := (admitted_iff ..).mp q.admitted
  obtain ⟨j,hj,large⟩ := peak (fun i => (p.range i).2) (stripes_pos q.valid)
  have small : j < 2^32 := by have := stripes_bound q.valid; omega
  let i := word32 j
  have hi : i.val < a.k.val := by rw [show i.val = j from word32_val small,q.stripes]; exact hj
  let b := a.payload (word64 p.reduceNs) i
  let d := a.delay b.val
  have hit : a.Measured (word64 p.reduceNs) b d := ⟨i,hi,rfl,rfl⟩
  have width : b.val = (p.range j).2 := (q.payload i hi).trans (by rw [show i.val = j from word32_val small])
  have big : ∀ y t, a.Measured (word64 p.reduceNs) y t → y.val ≤ b.val := by
    intro y t seen
    obtain ⟨l,hl,hy,_⟩ := (q.measured y t).mp seen
    rw [hy,width]
    exact large l hl
  refine ⟨b,d,hit,big,rail_mtu b rate prop d rail link flight hr hm fit
    (by rw [width]; exact range_pos q.valid hj) _ hit big ?_⟩
  intro y t seen
  obtain ⟨_,_,_,time⟩ := (q.measured y t).mp seen
  exact time.symm

/-- Re-import all observed rows with one physical service and one
positive reduction latency recovered from the same direct links. -/
theorem readmit (t : Table a) (q : Source a p rail hosts)
    (link : rate.val = rail.rate) (flight : prop.val = 2 * rail.prop) :
    let d := word64 p.reduceNs
    Accepted a d ∧ a.Charges rate d ∧ a.Wires rate prop d :=
  ⟨source_passes t q _,q.charges link,q.wires link flight⟩

end NvlsProof
