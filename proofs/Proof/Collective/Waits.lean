import Proof.Collective.Follow

/-! The walk's model against the specification: the local and inbound keys it collects for a
dependent `g` at host `h` are exactly `Local P g h` and `Inbound P g h`, each once, with the
inbound bytes summed over them. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DependencySpec

theorem mem_insL_iff (d : Bool) (L : List DKey) (x k : DKey) : k ∈ insL d L x ↔ k ∈ L ∨ k = x := by
  constructor
  · exact mem_insL
  · rintro (h | rfl)
    · exact (insL_prefix d L _).subset h
    · unfold insL; split
      · next h => exact h.2
      · simp

/-- What the listed name `nm` contributes locally at `h`, unless `skip` names it. -/
def NameL (P : Plan) (skip direct : List String) (h : Nat) (nm : String) (k : DKey) : Prop :=
  nm ∉ skip ∧ ∃ q, find P nm = some q ∧ h ∈ q.hosts ∧ ContribL P direct q h k

theorem rankIn_iff {hosts : List Nat} {h : Nat} :
    (rankIn hosts h = none ↔ h ∉ hosts) ∧ ∀ r, rankIn hosts h = some r → h ∈ hosts ∧ r = hosts.idxOf h := by
  unfold rankIn
  constructor
  · split <;> simp_all
  · intro r e; split at e
    · next hm => cases e; exact ⟨hm, rfl⟩
    · cases e

theorem mem_stepC_local (P : Plan) (fuel : Nat) (direct : List String) (d : Bool) (q : Group)
    (C : CollectiveSpec.Collective) (r h : Nat) (st : St) (k : DKey)
    (IH : ∀ st' : St, k ∈ (mFollow P fuel direct direct true q h st').1 ↔
      k ∈ st'.1 ∨ ∃ q', ListedAt P q q' h ∧ q'.name ∉ direct ∧ ContribL P direct q' h k) :
    k ∈ (stepC P fuel direct d q C r h st).1 ↔ k ∈ st.1 ∨ k ∈ sentAt q.name C r ∨
      (silent C r ∧ ∃ q', ListedAt P q q' h ∧ q'.name ∉ direct ∧ ContribL P direct q' h k) := by
  unfold stepC
  split
  · next hs =>
    rw [IH]; simp only [mem_foldL]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨hs, h1⟩)
    · rintro (h1 | h1 | ⟨-, h1⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  · next hs =>
    simp only [mem_foldL]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · rintro (h1 | h1 | ⟨h2, -⟩)
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd h2 hs

/-- **Local keys of the model.** -/
theorem mem_mFollow_local (P : Plan) (depth : String → Nat) (hP : PlanOk P depth) :
    ∀ (fuel : Nat) (X : Group), X ∈ P → depth X.name < fuel →
    ∀ (skip direct : List String) (d : Bool) (h : Nat) (st : St) (k : DKey),
      k ∈ (mFollow P fuel skip direct d X h st).1 ↔
        k ∈ st.1 ∨ ∃ q, ListedAt P X q h ∧ q.name ∉ skip ∧ ContribL P direct q h k
  | 0, _, _, hd, _, _, _, _, _, _ => absurd hd (Nat.not_lt_zero _)
  | fuel + 1, X, hX, hd, skip, direct, d, h, st, k => by
    rw [mFollow_succ]
    have step : ∀ (nm : String), nm ∈ X.after → ∀ st : St,
        k ∈ (mStep P fuel skip direct d h st nm).1 ↔ k ∈ st.1 ∨ NameL P skip direct h nm k := by
      intro nm hnm st
      unfold mStep NameL
      by_cases hs : nm ∈ skip
      · rw [if_pos hs]; simp [hs]
      · rw [if_neg hs]
        cases hf : find P nm with
        | none => simp
        | some q =>
          obtain ⟨hqP, hqn⟩ := find_mem hf
          have hdq : depth q.name < fuel := by
            have := hP.down X hX nm hnm; rw [hqn]; omega
          simp only
          cases hr : rankIn q.hosts h with
          | none =>
            have hh := (rankIn_iff.1).mp hr
            simp only
            constructor
            · exact Or.inl
            · rintro (h1 | ⟨-, q', hq', hm, -⟩)
              · exact h1
              · cases hq'; exact absurd hm hh
          | some r =>
            obtain ⟨hm, rfl⟩ := (rankIn_iff.2) r hr
            simp only
            have one : (∃ q', some q = some q' ∧ h ∈ q'.hosts ∧ ContribL P direct q' h k) ↔
                ContribL P direct q h k := by
              constructor
              · rintro ⟨q', hq', -, hc⟩; cases hq'; exact hc
              · intro hc; exact ⟨q, rfl, hm, hc⟩
            rw [one]
            unfold ContribL
            cases hk : q.kind with
            | compute =>
              simp only [mem_insL_iff]
              constructor
              · rintro (h1 | rfl)
                · exact Or.inl h1
                · exact Or.inr ⟨hs, Or.inl ⟨trivial, rfl⟩⟩
              · rintro (h1 | ⟨-, ⟨-, rfl⟩ | ⟨C, hC, -⟩⟩)
                · exact Or.inl h1
                · exact Or.inr rfl
                · cases hC
            | collective C =>
              rw [mem_stepC_local P fuel direct d q C _ h st k (fun st' =>
                mem_mFollow_local P depth hP fuel q hqP hdq direct direct true h st' k)]
              simp only [hs, not_false_eq_true, true_and]
              have lsiff := localS_iff P direct q h k
              constructor
              · rintro (h1 | h1 | ⟨hsil, h1⟩)
                · exact Or.inl h1
                · exact Or.inr (Or.inr ⟨C, rfl, Or.inl h1⟩)
                · exact Or.inr (Or.inr ⟨C, rfl, Or.inr ⟨hsil, lsiff.mpr h1⟩⟩)
              · rintro (h1 | ⟨h2, -⟩ | ⟨C', hC', h1 | ⟨hsil, h1⟩⟩)
                · exact Or.inl h1
                · cases h2
                · cases hC'; exact Or.inr (Or.inl h1)
                · cases hC'; exact Or.inr (Or.inr ⟨hsil, lsiff.mp h1⟩)
    have fold : ∀ (names : List String), (∀ nm ∈ names, nm ∈ X.after) → ∀ st : St,
        k ∈ (names.foldl (mStep P fuel skip direct d h) st).1 ↔
          k ∈ st.1 ∨ ∃ nm ∈ names, NameL P skip direct h nm k := by
      intro names hsub
      induction names with
      | nil => intro st; simp
      | cons nm rest ih =>
        intro st
        simp only [List.foldl_cons]
        rw [ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)), step nm (hsub nm List.mem_cons_self)]
        simp only [List.mem_cons, exists_eq_or_imp]
        tauto
    rw [fold X.after (fun _ h => h) st]
    unfold NameL ListedAt
    constructor
    · rintro (h1 | ⟨nm, hnm, hs, q, hq, hm, hc⟩)
      · exact Or.inl h1
      · obtain ⟨-, hqn⟩ := find_mem hq
        exact Or.inr ⟨q, ⟨by rw [hqn]; exact hnm, by rw [hqn]; exact hq, hm⟩, by rw [hqn]; exact hs, hc⟩
    · rintro (h1 | ⟨q, ⟨hnm, hq, hm⟩, hs, hc⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨q.name, hnm, hs, q, hq, hm, hc⟩

/-! ## Inbound bytes are a function of the stage -/

/-- The bytes of the message a stage of a collective carries. -/
def msgBytes (C : CollectiveSpec.Collective) (pos : CollectiveSpec.Position) : Nat :=
  match C.algorithm with
  | .allToAll => C.pairs[pos.rank * C.n + (pos.rank + pos.step) % C.n]!
  | .sendRecv => C.total
  | _ => (CollectiveSpec.ringStage C (C.algorithm.phases.length - 1) pos.channel pos.rank pos.step).bytes

/-- The bytes of the message a key names, in plan `P`. -/
noncomputable def bytesOf (P : Plan) : DKey → Nat
  | .stage nm pos =>
    match find P nm with
    | some q => match q.kind with
      | .collective C => msgBytes C pos
      | .compute => 0
    | none => 0
  | .compute _ _ => 0

/-- Every pair of `I` carries its stage's bytes. -/
def Fn (P : Plan) (I : List (DKey × Nat)) : Prop := ∀ m ∈ I, m.2 = bytesOf P m.1

theorem recv_fn {P : Plan} {q : Group} {C : CollectiveSpec.Collective}
    (hf : find P q.name = some q) (hk : q.kind = .collective C) (r : Nat) (hr : r < C.n) :
    Fn P (receivedAt q.name C r) := by
  intro m hm
  unfold receivedAt at hm
  have bo : ∀ pos, bytesOf P (.stage q.name pos) = msgBytes C pos := by
    intro pos; simp [bytesOf, hf, hk]
  split at hm
  · next ha =>
    obtain ⟨⟨a, st, t, b⟩, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨rfl, h1, h2, ha', hb, -⟩ := (AllToAllProof.mem_receipts _ _ _ _ _ _ _).mp hx
    simp only
    rw [bo]; unfold msgBytes; rw [ha]
    simp only
    have : (a + st) % C.n = t := by
      rw [ha']
      have : t + C.n - st < 2 * C.n := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show t + C.n - st + st = t + C.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    rw [this, hb]
  · next ha hs =>
    split at hm
    · simp at hm; subst hm; simp only; rw [bo]; unfold msgBytes; rw [hs]
    · simp at hm
  · next ha hs =>
    obtain ⟨kk, -, rfl⟩ := List.mem_map.mp hm
    simp only; rw [bo]; unfold msgBytes
    split <;> simp_all

theorem mem_insI_iff {P : Plan} (d : Bool) (I : List (DKey × Nat)) (x m : DKey × Nat)
    (hI : Fn P I) (hx : x.2 = bytesOf P x.1) : m ∈ insI d I x ↔ m ∈ I ∨ m = x := by
  constructor
  · intro h; unfold insI at h; split at h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · simp at h; exact Or.inr h
  · rintro (h | rfl)
    · exact (insI_prefix d I _).subset h
    · unfold insI; split
      · next h =>
        obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h.2
        have : y = m := by
          obtain ⟨y1, y2⟩ := y
          obtain ⟨m1, m2⟩ := m
          simp only at hyx; subst hyx
          have := hI _ hy; simp only at this hx
          rw [this, hx]
        rw [← this]; exact hy
      · simp

theorem fn_insI {P : Plan} (d : Bool) (I : List (DKey × Nat)) (x : DKey × Nat) (hI : Fn P I)
    (hx : x.2 = bytesOf P x.1) : Fn P (insI d I x) := by
  intro m hm
  rcases (mem_insI_iff d I x m hI hx).mp hm with h | rfl
  · exact hI m h
  · exact hx

theorem fn_foldI {P : Plan} (d : Bool) : ∀ (K I : List (DKey × Nat)), Fn P I → Fn P K →
    Fn P (foldI d I K)
  | [], I, hI, _ => by simpa [foldI] using hI
  | x :: K, I, hI, hK => by
    rw [foldI]
    exact fn_foldI d K _ (fn_insI d I x hI (hK x List.mem_cons_self))
      (fun m hm => hK m (List.mem_cons_of_mem _ hm))

theorem mem_foldI_fn {P : Plan} (d : Bool) : ∀ (K I : List (DKey × Nat)), Fn P I → Fn P K →
    ∀ m, m ∈ foldI d I K ↔ m ∈ I ∨ m ∈ K
  | [], I, _, _, m => by simp [foldI]
  | x :: K, I, hI, hK, m => by
    rw [foldI, mem_foldI_fn d K _ (fn_insI d I x hI (hK x List.mem_cons_self))
      (fun m hm => hK m (List.mem_cons_of_mem _ hm)),
      mem_insI_iff d I x m hI (hK x List.mem_cons_self)]
    simp only [List.mem_cons]; tauto

/-- The model keeps inbound pairs with their stage's bytes. -/
theorem mFollow_fn {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) : ∀ (fuel : Nat) (skip direct : List String) (d : Bool) (X : Group)
    (h : Nat) (st : St), Fn P st.2 → Fn P (mFollow P fuel skip direct d X h st).2
  | 0, _, _, _, _, _, st, hst => by simpa [mFollow] using hst
  | fuel + 1, skip, direct, d, X, h, st, hst => by
    rw [mFollow_succ]
    induction X.after generalizing st with
    | nil => simpa using hst
    | cons nm rest ih =>
      simp only [List.foldl_cons]
      apply ih
      unfold mStep
      split
      · exact hst
      · split
        · exact hst
        · next q hfq =>
          obtain ⟨hqP, hqn⟩ := find_mem hfq
          split
          · exact hst
          · next r hr =>
            obtain ⟨rlt, -⟩ := rankIn_some hr
            split
            · exact hst
            · next C hk =>
              obtain ⟨key, layout, S, -, hco⟩ := hG.coll q hqP C hk
              have hf : find P q.name = some q := by rw [hqn]; exact hfq
              have fr := recv_fn hf hk r (by rw [← collOk_len hco]; exact rlt)
              have st1 : Fn P (foldI d st.2 (receivedAt q.name C r)) := fn_foldI d _ _ hst fr
              unfold stepC
              split
              · exact mFollow_fn hG hP fuel _ _ _ _ _ (_, _) st1
              · exact st1

/-- What the listed name `nm` contributes inbound at `h`, unless `skip` names it. -/
def NameI (P : Plan) (skip direct : List String) (h : Nat) (nm : String) (m : DKey × Nat) : Prop :=
  nm ∉ skip ∧ ∃ q, find P nm = some q ∧ h ∈ q.hosts ∧ ContribI P direct q h m

/-- **Inbound messages of the model.** -/
theorem mem_mFollow_inbound {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) :
    ∀ (fuel : Nat) (X : Group), X ∈ P → depth X.name < fuel →
    ∀ (skip direct : List String) (d : Bool) (h : Nat) (st : St), Fn P st.2 → ∀ (m : DKey × Nat),
      m ∈ (mFollow P fuel skip direct d X h st).2 ↔
        m ∈ st.2 ∨ ∃ q, ListedAt P X q h ∧ q.name ∉ skip ∧ ContribI P direct q h m
  | 0, _, _, hd, _, _, _, _, _, _, _ => absurd hd (Nat.not_lt_zero _)
  | fuel + 1, X, hX, hd, skip, direct, d, h, st, hfn, m => by
    rw [mFollow_succ]
    have step : ∀ (nm : String), nm ∈ X.after → ∀ st : St, Fn P st.2 →
        (m ∈ (mStep P fuel skip direct d h st nm).2 ↔ m ∈ st.2 ∨ NameI P skip direct h nm m) := by
      intro nm hnm st hfn
      unfold mStep NameI
      by_cases hs : nm ∈ skip
      · rw [if_pos hs]; simp [hs]
      · rw [if_neg hs]
        cases hf : find P nm with
        | none => simp
        | some q =>
          obtain ⟨hqP, hqn⟩ := find_mem hf
          have hdq : depth q.name < fuel := by
            have := hP.down X hX nm hnm; rw [hqn]; omega
          simp only
          cases hr : rankIn q.hosts h with
          | none =>
            have hh := (rankIn_iff.1).mp hr
            simp only
            constructor
            · exact Or.inl
            · rintro (h1 | ⟨-, q', hq', hm, -⟩)
              · exact h1
              · cases hq'; exact absurd hm hh
          | some r =>
            obtain ⟨hm, rfl⟩ := (rankIn_iff.2) r hr
            simp only
            have one : (∃ q', some q = some q' ∧ h ∈ q'.hosts ∧ ContribI P direct q' h m) ↔
                ContribI P direct q h m := by
              constructor
              · rintro ⟨q', hq', -, hc⟩; cases hq'; exact hc
              · intro hc; exact ⟨q, rfl, hm, hc⟩
            rw [one]
            unfold ContribI
            cases hk : q.kind with
            | compute =>
              simp only
              constructor
              · exact Or.inl
              · rintro (h1 | ⟨-, C, hC, -⟩)
                · exact h1
                · cases hC
            | collective C =>
              obtain ⟨key, layout, S, -, hco⟩ := hG.coll q hqP C hk
              have hfq : find P q.name = some q := by rw [hqn]; exact hf
              have rlt : q.hosts.idxOf h < C.n := by
                rw [← collOk_len hco]; exact List.idxOf_lt_length_of_mem hm
              have fr := recv_fn hfq hk _ rlt
              have lsiff := inboundS_iff P direct q h m
              show m ∈ (stepC P fuel direct d q C (q.hosts.idxOf h) h st).2 ↔ _
              unfold stepC
              split
              · next hsil =>
                rw [mem_mFollow_inbound hG hP fuel q hqP hdq direct direct true h _
                  (fn_foldI d _ _ hfn fr) m]
                simp only [mem_foldI_fn d _ _ hfn fr m, hs, not_false_eq_true, true_and]
                constructor
                · rintro ((h1 | h1) | h1)
                  · exact Or.inl h1
                  · exact Or.inr ⟨C, rfl, Or.inl h1⟩
                  · exact Or.inr ⟨C, rfl, Or.inr ⟨hsil, lsiff.mpr h1⟩⟩
                · rintro (h1 | ⟨C', hC', h1 | ⟨-, h1⟩⟩)
                  · exact Or.inl (Or.inl h1)
                  · cases hC'; exact Or.inl (Or.inr h1)
                  · cases hC'; exact Or.inr (lsiff.mp h1)
              · next hsil =>
                simp only [mem_foldI_fn d _ _ hfn fr m, hs, not_false_eq_true, true_and]
                constructor
                · rintro (h1 | h1)
                  · exact Or.inl h1
                  · exact Or.inr ⟨C, rfl, Or.inl h1⟩
                · rintro (h1 | ⟨C', hC', h1 | ⟨h2, -⟩⟩)
                  · exact Or.inl h1
                  · cases hC'; exact Or.inr h1
                  · cases hC'; exact absurd h2 hsil
    have fold : ∀ (names : List String), (∀ nm ∈ names, nm ∈ X.after) → ∀ st : St, Fn P st.2 →
        (m ∈ (names.foldl (mStep P fuel skip direct d h) st).2 ↔
          m ∈ st.2 ∨ ∃ nm ∈ names, NameI P skip direct h nm m) := by
      intro names hsub
      induction names with
      | nil => intro st _; simp
      | cons nm rest ih =>
        intro st hfn
        simp only [List.foldl_cons]
        have fn1 : Fn P (mStep P fuel skip direct d h st nm).2 := by
          have := mFollow_fn hG hP (fuel + 1) skip direct d ⟨"", [], [nm], .compute⟩ h st hfn
          rw [mFollow_succ] at this; simpa using this
        rw [ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) _ fn1,
          step nm (hsub nm List.mem_cons_self) st hfn]
        simp only [List.mem_cons, exists_eq_or_imp]
        tauto
    rw [fold X.after (fun _ h => h) st hfn]
    unfold NameI ListedAt
    constructor
    · rintro (h1 | ⟨nm, hnm, hs, q, hq, hm, hc⟩)
      · exact Or.inl h1
      · obtain ⟨-, hqn⟩ := find_mem hq
        exact Or.inr ⟨q, ⟨by rw [hqn]; exact hnm, by rw [hqn]; exact hq, hm⟩, by rw [hqn]; exact hs, hc⟩
    · rintro (h1 | ⟨q, ⟨hnm, hq, hm⟩, hs, hc⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨q.name, hnm, hs, q, hq, hm, hc⟩

end CollectiveProof
