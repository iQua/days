import Proof.Nvls.Volume

/-! A head's concurrency comes from its own nonempty stripes. Its timer
charges the reduction and the shared serialization once. Different
directed lane minima may give different leads, but every recipient of
one stripe gets the result at the same time. -/

namespace NvlsSpec

variable {p : Profile} {a : Rail} {hosts : List Nat} {j k i m b r t : Nat}

/-- The slot of a head is its position modulo the length of the head list. -/
theorem in_share (hm : 0 < m) (hj : j < k) :
    i < sharing k m j ↔ j % m + m * i < k := by
  have lo := Nat.mod_le j m
  have less : i < sharing k m j ↔ i ≤ (k-1-j%m) / m := by
    unfold sharing
    omega
  rw [less,Nat.le_div_iff_mul_le hm,Nat.mul_comm i]
  omega

theorem sharing_exact (h : p.valid = true) (hj : j < p.stripes) :
    ((List.range p.stripes).filter (fun i => p.head i == p.head j)).length =
      sharing p.stripes p.heads.length j := by
  have progression :
      ((List.range p.stripes).filter (fun i => p.head i == p.head j)).Perm
        (List.range' (j % p.heads.length) (sharing p.stripes p.heads.length j) p.heads.length) := by
    have pos := heads_pos h
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range' _ pos)).mpr
    intro i
    rw [List.mem_filter,List.mem_range,beq_iff_eq,head_eq_iff h,List.mem_range']
    constructor
    · rintro ⟨hi,modEq⟩
      have eq := Nat.mod_add_div i p.heads.length
      rw [modEq] at eq
      exact ⟨_,(in_share pos hj).mpr (eq.symm ▸ hi),eq.symm⟩
    · rintro ⟨n,hn,rfl⟩
      exact ⟨(in_share pos hj).mp hn,by rw [Nat.add_mul_mod_self_left,Nat.mod_mod]⟩
  rw [progression.length_eq,List.length_range']

theorem sender_cost (h : p.valid = true) (hj : j < p.stripes) (a : Rail) :
    p.duration a j = p.reduceNs +
      serialize a.rate (((List.range p.stripes).filter (fun i => p.head i == p.head j)).length *
        (p.range j).2) := by
  rw [sharing_exact h hj]
  rfl

theorem serialization_bounds (hr : 0 < r) (b : Nat) :
    8000000000 * b ≤ serialize r b * r ∧
      serialize r b * r < 8000000000 * b + r := by
  refine ⟨ceilDiv_cover _ hr,?_⟩
  have high := Nat.div_mul_le_self (8000000000 * b + r - 1) r
  simp only [serialize,ceilDiv]
  omega

theorem service_pos (rate : 0 < a.rate) (mtu : 0 < a.mtu) (hb : 0 < b) :
    1 < a.service b := by
  have ser (x : Nat) (hx : 0 < x) : 0 < serialize a.rate x :=
    ceilDiv_pos (Nat.mul_pos (by decide) hx) rate
  have := ser b hb
  have := ser _ (Nat.lt_min.mpr ⟨hb,mtu⟩)
  unfold Rail.service
  omega

theorem duration_pos (h : p.valid = true) (rate : 0 < a.rate) (hj : j < p.stripes) :
    p.reduceNs < p.duration a j := by
  have pos : 0 < serialize a.rate (sharing p.stripes p.heads.length j * (p.range j).2) :=
    ceilDiv_pos (Nat.mul_pos (by decide) (Nat.mul_pos (sharing_bounds hj _).1 (range_pos h hj))) rate
  simp only [Profile.duration,timer]
  omega

/-- A head becomes enabled exactly when its entry and all nonhead inputs
have arrived. The waits are indexed by the actual actions of this stripe. -/
def gate (p : Profile) (j localNs : Nat) (time : Action → Nat) : Nat :=
  ((p.inputs j).map time).foldl max localNs

private theorem latest (xs : List Nat) (start t : Nat) :
    xs.foldl max start ≤ t ↔ start ≤ t ∧ ∀ x ∈ xs, x ≤ t := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.mem_cons,forall_eq_or_imp,Nat.max_le,and_assoc]

theorem gate_iff (p : Profile) (j localNs : Nat) (time : Action → Nat) (t : Nat) :
    gate p j localNs time ≤ t ↔ localNs ≤ t ∧ ∀ r < p.ranks, r ≠ p.head j → time (.send j r) ≤ t := by
  rw [gate,latest]
  constructor
  · rintro ⟨lo,bound⟩
    exact ⟨lo,fun r hr ne => bound _ (List.mem_map.mpr ⟨_,input_iff.mpr ⟨rfl,hr,ne⟩,rfl⟩)⟩
  · rintro ⟨lo,bound⟩
    refine ⟨lo,?_⟩
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,ne,rfl⟩ := mem_inputs.mp he
    exact bound r hr ne

theorem timer_ready (h : p.valid = true) (a : Rail) (j localNs : Nat) (time : Action → Nat) :
    p.ready a j localNs ((p.inputs j).map time) =
      let due := gate p j localNs time + p.duration a j
      if due < 2^64 then some due else none := by
  simp only [Profile.ready,List.length_map,input_length h,ite_true,gate]
  rfl

theorem refused_ready (p : Profile) (a : Rail) (j localNs : Nat) (xs : List Nat) :
    p.ready a j localNs xs = none ↔ xs.length ≠ p.ranks - 1 ∨
      2^64 ≤ xs.foldl max localNs + p.duration a j := by
  simp [Profile.ready]
  omega

theorem refused_arrival (p : Profile) (a : Rail) (j start : Nat) :
    p.arrival a j start = none ↔ 2^64 ≤ start + a.service (p.range j).2 := by
  simp [Profile.arrival]

theorem multicast_delivery (h : p.valid = true) (hj : j < p.stripes)
    {localNs due finish : Nat} {time : Action → Nat}
    (ready : p.ready a j localNs ((p.inputs j).map time) = some due)
    (arrived : p.arrival a j due = some finish) :
    let delay := a.service (p.range j).2
    due = gate p j localNs time + p.duration a j ∧
    finish = due + delay ∧ finish < 2^64 ∧
    ∀ r < p.ranks, r ≠ p.head j →
      Action.deliver j r ∈ p.actions ∧ (Action.deliver j r).localWaits = [.reduce j] ∧
      ∀ lane, 0 < lane → lane < delay → 0 < delay-lane ∧ due + (delay-lane) + lane = finish := by
  rw [timer_ready h] at ready
  simp only [Profile.arrival] at arrived
  dsimp only at ready ⊢
  split at ready <;> try contradiction
  split at arrived <;> try contradiction
  have head := (Option.some.inj ready).symm
  have result := (Option.some.inj arrived).symm
  refine ⟨head,result,by omega,fun r hr ne =>
    ⟨(mem_actions h).mpr ⟨hj,hr,ne⟩,rfl,?_⟩⟩
  intro lane lo hi
  omega

end NvlsSpec
