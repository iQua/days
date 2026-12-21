import Proof.Hierarchy.Laws

/-! A canonical rail rectangle may skip physical servers and physical rails.
The two coordinates must still identify exactly the corresponding server
and rail equivalence classes. Derive those facts from the linear cell scan. -/

namespace HierarchySpec

def hostAt (hosts : List Nat) (i : Nat) := hosts[i]?.getD 0

structure Rectangle (stride g : Nat) (hosts : List Nat) : Prop where
  positive : 0 < g
  width : g ≤ stride
  limit : stride < 65536
  ordered : ∀ i j, i < j → j < hosts.length → hostAt hosts i < hostAt hosts j
  server : ∀ i j, i < hosts.length → j < hosts.length →
    (hostAt hosts i / stride = hostAt hosts j / stride ↔ i / g = j / g)
  rail : ∀ i j, i < hosts.length → j < hosts.length →
    (hostAt hosts i % stride = hostAt hosts j % stride ↔ i % g = j % g)

variable {stride g i j : Nat} {hosts : List Nat} {p : Profile} {e : Edge}

theorem placement_iff_cells :
    placement stride g hosts = true ↔ 0 < g ∧ g ≤ stride ∧ stride < 65536 ∧
      ∀ i < hosts.length, cell stride i (hostAt hosts i) (hostAt hosts (i-1))
        (hostAt hosts (i-i%g)) (hostAt hosts (i%g)) = true := by
  simp only [placement, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, hostAt, and_assoc]

private theorem from_cells (scan : placement stride g hosts = true) : Rectangle stride g hosts := by
  obtain ⟨pos,width,limit,cells⟩ := placement_iff_cells.mp scan
  simp only [cell,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at cells
  have order : ∀ i j, i < j → j < hosts.length → hostAt hosts i < hostAt hosts j := by
    intro a b lt inside
    induction b with
    | zero => omega
    | succ b ih =>
      have next := ((cells (b+1) inside).1).resolve_left (Nat.succ_ne_zero _)
      by_cases eq : a = b
      · exact eq.symm ▸ next
      exact Nat.lt_trans (ih (by omega) (by omega)) next
  have inj {i j : Nat} (hi : i < hosts.length) (hj : j < hosts.length)
      (eq : hostAt hosts i = hostAt hosts j) : i = j := by
    rcases Nat.lt_trichotomy i j with lt | same | gt
    · exact False.elim (Nat.ne_of_lt (order _ _ lt hj) eq)
    · exact same
    · exact False.elim (Nat.ne_of_lt (order _ _ gt hi) eq.symm)
  have pair {i j : Nat} (hi : i < hosts.length) (hj : j < hosts.length)
      (same : hostAt hosts i / stride = hostAt hosts j / stride)
      (lane : hostAt hosts i % stride = hostAt hosts j % stride) : i = j := by
    apply inj hi hj
    rw [← Nat.div_add_mod' (hostAt hosts i) stride, same,lane,Nat.div_add_mod']
  have base (i : Nat) : i - i%g = i/g*g := by
    have := Nat.div_add_mod' i g
    omega
  have within {i : Nat} (hi : i < hosts.length) : i/g*g < hosts.length :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hi
  have server {i : Nat} (hi : i < hosts.length) :
      hostAt hosts i / stride = hostAt hosts (i/g*g) / stride := by
    rw [← base]
    exact (cells i hi).2.1
  have rail {i : Nat} (hi : i < hosts.length) :
      hostAt hosts i % stride = hostAt hosts (i%g) % stride := (cells i hi).2.2
  refine ⟨pos,width,limit,order,?_,?_⟩
  · intro i j hi hj
    rw [server hi,server hj]
    constructor
    · intro eq
      have ai := within hi
      have aj := within hj
      have lane := (rail ai).trans (show hostAt hosts (i/g*g%g) % stride =
          hostAt hosts (j/g*g) % stride by rw [rail aj,Nat.mul_mod_left,Nat.mul_mod_left])
      exact Nat.eq_of_mul_eq_mul_right pos (pair ai aj eq lane)
    · intro eq; rw [eq]
  · intro i j hi hj
    rw [rail hi,rail hj]
    constructor
    · intro eq
      have ai := Nat.lt_of_le_of_lt (Nat.mod_le i g) hi
      have aj := Nat.lt_of_le_of_lt (Nat.mod_le j g) hj
      apply pair ai aj _ eq
      rw [server ai,server aj,Nat.div_eq_of_lt (Nat.mod_lt i pos),
        Nat.div_eq_of_lt (Nat.mod_lt j pos)]
    · intro eq; rw [eq]

theorem placement_iff : placement stride g hosts = true ↔ Rectangle stride g hosts := by
  refine ⟨from_cells,fun rect => placement_iff_cells.mpr
    ⟨rect.positive,rect.width,rect.limit,?_⟩⟩
  intro i hi
  have pos := rect.positive
  have base : i - i%g = i/g*g := by have := Nat.div_add_mod' i g; omega
  simp only [cell,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]
  refine ⟨?_, (rect.server _ _ hi (by omega)).mpr ?_,
    (rect.rail _ _ hi (Nat.lt_of_le_of_lt (Nat.mod_le i g) hi)).mpr ?_⟩
  · by_cases z : i = 0
    · exact .inl z
    · exact .inr (rect.ordered _ _ (by omega) hi)
  · rw [base,Nat.mul_div_cancel _ pos]
  · rw [Nat.mod_mod]

theorem profile_iff :
    profile p stride hosts = some p ↔
      p.fits = true ∧ hosts.length = p.ranks ∧ Rectangle stride p.localRanks hosts := by
  simp [profile,placement_iff,and_assoc]

theorem Rectangle.injective (rect : Rectangle stride g hosts)
    (hi : i < hosts.length) (hj : j < hosts.length)
    (eq : hostAt hosts i = hostAt hosts j) : i = j := by
  have x := (rect.server i j hi hj).mp (congrArg (· / stride) eq)
  have y := (rect.rail i j hi hj).mp (congrArg (· % stride) eq)
  rw [← Nat.div_add_mod' i g,x,y,Nat.div_add_mod']

/-- Local hops stay on the same server. Routed hops stay on the same
physical rail and change servers, even for sparse rectangular selections. -/
theorem target_locality (hp : profile p stride hosts = some p) (he : e ∈ edges p) :
    let src := hostAt hosts e.rank
    let dst := hostAt hosts (e.target p)
    (src / stride = dst / stride ↔ e.rail p = false) ∧
      (src % stride = dst % stride ↔ e.rail p = true) := by
  obtain ⟨h,len,rect⟩ := profile_iff.mp hp
  have hr := (mem_edges.mp he).1
  have ht := target_lt h he
  have hi : e.rank < hosts.length := by omega
  have hj : e.target p < hosts.length := by omega
  have split : e.rank / p.localRanks ≠ e.target p / p.localRanks ∨
      e.rank % p.localRanks ≠ e.target p % p.localRanks := by
    by_cases eq : e.rank / p.localRanks = e.target p / p.localRanks
    · refine .inr fun same => (target_ne h he) ?_
      rw [← Nat.div_add_mod' (e.target p) p.localRanks,← eq,← same,Nat.div_add_mod']
    · exact .inl eq
  dsimp only
  rw [rect.server _ _ hi hj, rect.rail _ _ hi hj]
  have lt := Nat.mod_lt (e.coord p + 1) (Nat.lt_trans (by decide : 0 < 1) (width_pos he))
  cases rail : e.rail p with
  | false =>
    have pos := rect.positive
    have bound : (e.coord p + 1) % e.width p < p.localRanks :=
      Nat.lt_of_lt_of_le lt (by simp [Edge.width,rail])
    have eq : e.target p / p.localRanks = e.rank / p.localRanks := by
      rw [Edge.target,Edge.atCoord,rail,ite_eq_right Bool.false_ne_true,
        Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt bound,Nat.add_zero]
    simp [eq, split.resolve_left (fun ne => ne eq.symm)]
  | true =>
    have eq : e.target p % p.localRanks = e.rank % p.localRanks := by
      rw [Edge.target,Edge.atCoord,rail,ite_eq_left rfl,Nat.mul_add_mod_self_right,Nat.mod_mod]
    simp [eq, split.resolve_right (fun ne => ne eq.symm)]

end HierarchySpec
