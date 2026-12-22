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

theorem PlanOk.entryDepth_lt {P : Plan} {depth : String → Nat} (hP : PlanOk P depth)
    {q : Group} (hq : q ∈ P) {fuel : Nat} (hd : depth q.name < fuel) :
    entryDepth depth q.after < fuel :=
  Nat.lt_of_le_of_lt (entryDepth_le.mpr (hP.down q hq)) hd

/-- **Local keys of the model.** -/
theorem mem_mFollow_local (P : Plan) (depth : String → Nat) (hP : PlanOk P depth) :
    ∀ (fuel : Nat) (X : Group), entryDepth depth X.after < fuel →
    ∀ (skip direct : List String) (d : Bool) (h : Nat) (st : St) (k : DKey),
      k ∈ (mFollow P fuel skip direct d X h st).1 ↔
        k ∈ st.1 ∨ ∃ q, ListedAt P X q h ∧ q.name ∉ skip ∧ ContribL P direct q h k
  | 0, _, hd, _, _, _, _, _, _ => absurd hd (Nat.not_lt_zero _)
  | fuel + 1, X, hd, skip, direct, d, h, st, k => by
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
            rw [hqn]; exact entryDepth_le.mp (Nat.le_of_lt_succ hd) nm hnm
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
                mem_mFollow_local P depth hP fuel q (hP.entryDepth_lt hqP hdq) direct direct true h st' k)]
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
  | .nvls => ((nvlsProfile C).range (pos.channel - nvlsWidth C)).2
  | .broadcast => (BroadcastSpec.stripe C.total (broadcastProfile C).rings.length pos.channel).2
  | .hierarchy =>
    let e : HierarchySpec.Edge := ⟨pos.phase == .allGather, pos.rank, pos.step⟩
    (e.chunk (hierarchyProfile C)).2
  | .recursive op =>
    let e : RecursiveSpec.Edge := ⟨pos.phase == .allGather, pos.rank, pos.step⟩
    (e.chunk ⟨op, C.n, C.total⟩).2
  | .treeAllReduce => (CollectiveSpec.block C.total (treeProfile C).channels pos.channel).2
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
  · have ht : C.algorithm = .treeAllReduce := by assumption
    simp only [treeReceivedAt, hr, ↓reduceIte] at hm
    obtain ⟨_, _, he⟩ := List.mem_flatMap.mp hm
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp he
    simp only [bo, msgBytes, ht]
    rfl
  · rename_i op h
    unfold recursiveReceivedAt at hm
    split at hm
    · rename_i a b _
      simp at hm
      subst m
      simp only [bo, msgBytes, h, recursivePosition]
      cases b with
      | mk g _ _ => cases g <;> rfl
    · simp at hm
  · rename_i h
    unfold hierarchyReceivedAt at hm
    split at hm
    · rename_i a b _
      simp at hm
      subst m
      simp only [bo, msgBytes, h, hierarchyPosition]
      cases b with
      | mk g _ _ => cases g <;> rfl
    · simp at hm
  · rename_i h
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hm
    simp only [bo, msgBytes, h, broadcastPosition]
    rfl
  · rename_i h
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hm
    cases e <;> simp [bo, msgBytes, h, nvlsPosition, NvlsSpec.Action.index]
  · next ha hs ht hrec hhi hb hnv =>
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
    ∀ (fuel : Nat) (X : Group), entryDepth depth X.after < fuel →
    ∀ (skip direct : List String) (d : Bool) (h : Nat) (st : St), Fn P st.2 → ∀ (m : DKey × Nat),
      m ∈ (mFollow P fuel skip direct d X h st).2 ↔
        m ∈ st.2 ∨ ∃ q, ListedAt P X q h ∧ q.name ∉ skip ∧ ContribI P direct q h m
  | 0, _, hd, _, _, _, _, _, _, _ => absurd hd (Nat.not_lt_zero _)
  | fuel + 1, X, hd, skip, direct, d, h, st, hfn, m => by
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
            rw [hqn]; exact entryDepth_le.mp (Nat.le_of_lt_succ hd) nm hnm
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
                rw [mem_mFollow_inbound hG hP fuel q (hP.entryDepth_lt hqP hdq) direct direct true h _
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

/-! ## Each key once -/

theorem sentAt_group (nm : String) (C : CollectiveSpec.Collective) (r : Nat) :
    ∀ k ∈ sentAt nm C r, keyGroup k = nm := by
  intro k hk; unfold sentAt at hk
  split at hk
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hk; rfl
  · split at hk
    · simp at hk; subst hk; rfl
    · simp at hk
  · unfold treeSentAt at hk
    split at hk
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hk
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    · simp at hk
  · unfold recursiveSentAt at hk
    split at hk
    · simp at hk; subst hk; rfl
    · simp at hk
  · unfold hierarchySentAt at hk
    split at hk
    · simp at hk; subst hk; rfl
    · simp at hk
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hk; rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hk; rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hk; rfl

theorem receivedAt_group (nm : String) (C : CollectiveSpec.Collective) (r : Nat) :
    ∀ k ∈ (receivedAt nm C r).map Prod.fst, keyGroup k = nm := by
  intro k hk
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
  unfold receivedAt at hm
  split at hm
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm; rfl
  · split at hm
    · simp at hm; subst hm; rfl
    · simp at hm
  · unfold treeReceivedAt at hm
    split at hm
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hm
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
    · simp at hm
  · unfold recursiveReceivedAt at hm
    split at hm
    · simp at hm; subst hm; rfl
    · simp at hm
  · unfold hierarchyReceivedAt at hm
    split at hm
    · simp at hm; subst hm; rfl
    · simp at hm
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm; rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm; rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm; rfl

theorem sends_steps_nodup (P : List Nat) (n r : Nat) :
    ((SeededSpec.sends P n r).map fun x => (x.1, x.2.1)).Nodup := by
  rw [AllToAllProof.sends_eq]
  apply List.Nodup.map_on
  · intro x hx y hy e
    obtain ⟨a, ha, hxa⟩ := List.mem_filterMap.mp hx
    obtain ⟨b, hb, hyb⟩ := List.mem_filterMap.mp hy
    unfold AllToAllProof.sendStep at hxa hyb
    dsimp only at hxa hyb
    split at hxa <;> split at hyb <;> simp_all
    obtain ⟨rfl, rfl, -⟩ := hxa; obtain ⟨rfl, rfl, -⟩ := hyb; simp_all
  · apply List.Nodup.filterMap _ (List.nodup_range' _)
    intro a a' b ha ha'
    unfold AllToAllProof.sendStep at ha ha'
    dsimp only at ha ha'
    split at ha <;> split at ha' <;> simp_all
    rw [← ha] at ha'; simp at ha'; exact ha'.1.symm

theorem receipts_steps_nodup (P : List Nat) (n r : Nat) :
    ((SeededSpec.receipts P n r).map fun x => (x.1, x.2.1)).Nodup := by
  rw [AllToAllProof.receipts_eq]
  apply List.Nodup.map_on
  · intro x hx y hy e
    obtain ⟨a, ha, hxa⟩ := List.mem_filterMap.mp hx
    obtain ⟨b, hb, hyb⟩ := List.mem_filterMap.mp hy
    unfold AllToAllProof.receiptStep at hxa hyb
    dsimp only at hxa hyb
    split at hxa <;> split at hyb <;> simp_all
    obtain ⟨rfl, rfl, -⟩ := hxa; obtain ⟨rfl, rfl, -⟩ := hyb; simp_all
  · apply List.Nodup.filterMap _ (List.nodup_range' _)
    intro a a' b ha ha'
    unfold AllToAllProof.receiptStep at ha ha'
    dsimp only at ha ha'
    split at ha <;> split at ha' <;> simp_all
    rw [← ha] at ha'; simp at ha'; exact ha'.2.1.symm

/-- The cyclic step recovers the child once its parent is known. -/
private theorem tree_step_target {p : TreeSpec.Profile} {r k x : Nat}
    (hr : r < p.ranks) (hx : x ∈ TreeSpec.children p k r) :
    ((TreeSpec.Edge.mk true k x).step p + r) % p.ranks = x := by
  obtain ⟨hm, ht⟩ := List.mem_filter.mp hx
  have hl := List.mem_range.mp hm
  have hp : TreeSpec.parent p k x = r := by simpa using (Bool.and_eq_true_iff.mp ht).2
  simp only [TreeSpec.Edge.step, TreeSpec.Edge.source, TreeSpec.Edge.target, hp, ↓reduceIte]
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hl]

/-- Sibling broadcasts have distinct positions, and a reduction is in a
different phase. Different channels cannot share a position. -/
private theorem treeSent_nodup (nm : String) (C : CollectiveSpec.Collective) (r : Nat) :
    (treeSentAt nm C r).Nodup := by
  let p := treeProfile C
  let key := fun e => DependencySpec.Key.stage nm (treePosition p e)
  by_cases hr : r < C.n
  · simp only [treeSentAt, hr, ↓reduceIte]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro k _
      have hs : (((TreeSpec.children p k r).map (TreeSpec.Edge.mk true k)).map key).Nodup := by
        rw [List.map_map]
        apply List.Nodup.map_on _ (List.Nodup.filter _ List.nodup_range)
        intro x hx y hy he
        have eq := (CollectiveSpec.Position.mk.inj (DependencySpec.Key.stage.inj he).2).2.2.2
        rw [← tree_step_target hr hx, ← tree_step_target hr hy, eq]
      change ((treeSentOn p k r).map key).Nodup
      unfold treeSentOn
      rw [List.map_append]
      split
      · exact hs
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨?_, hs⟩
        simp [key, treePosition]
    · have channel : ∀ k, ∀ e ∈ treeSentOn p k r, e.channel = k := by
        intro k e hm
        unfold treeSentOn at hm
        split at hm <;> simp at hm
        · obtain ⟨_, _, rfl⟩ := hm; rfl
        · rcases hm with rfl | ⟨_, _, rfl⟩ <;> rfl
      apply List.Pairwise.imp _ List.nodup_range
      intro k l hkl x hx y hy he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      apply hkl
      rw [← channel k a ha, ← channel l b hb]
      exact (CollectiveSpec.Position.mk.inj (DependencySpec.Key.stage.inj he).2).2.1
  · simp [treeSentAt, hr]

private theorem treeReceived_nodup (nm : String) (C : CollectiveSpec.Collective) (r : Nat) :
    ((treeReceivedAt nm C r).map Prod.fst).Nodup := by
  by_cases hr : r < C.n
  · simp only [treeReceivedAt, hr, ↓reduceIte, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro k _
      unfold treeReceivedOn
      split <;> simp
    · apply List.Pairwise.imp _ List.nodup_range
      intro k l hkl x hx y hy he
      unfold treeReceivedOn at hx hy
      split at hx <;> simp at hx
      split at hy <;> simp at hy
      rw [hx, hy] at he
      exact hkl (CollectiveSpec.Position.mk.inj (DependencySpec.Key.stage.inj he).2).2.1
  · simp [treeReceivedAt, hr]

private theorem nvlsSent_nodup (nm : String) (p : NvlsSpec.Profile) (width r : Nat) :
    (nvlsSentAt nm p width r).Nodup := by
  unfold nvlsSentAt NvlsSpec.Profile.sends
  rw [List.map_flatMap]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    split
    · rw [NvlsSpec.Profile.returns,List.map_map]
      apply List.Nodup.map_on _ (List.Nodup.filter _ List.nodup_range)
      intro x hx y hy eq
      have e := (CollectiveSpec.Position.mk.inj (DependencySpec.Key.stage.inj eq).2).2.2.2
      change NvlsSpec.step (p.head j) x = NvlsSpec.step (p.head j) y at e
      rw [← NvlsSpec.peer_step (NvlsSpec.mem_peers.mp hx).2, e,
        NvlsSpec.peer_step (NvlsSpec.mem_peers.mp hy).2]
    · simp
  · apply List.nodup_range.imp
    intro i j ne a ha b hb same
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    split at he <;> try contradiction
    split at hf <;> try contradiction
    obtain ⟨_,_,_,rfl⟩ := NvlsSpec.mem_returns.mp he
    obtain ⟨_,_,_,rfl⟩ := NvlsSpec.mem_returns.mp hf
    exact ne (Nat.add_left_cancel
      (CollectiveSpec.Position.mk.inj (DependencySpec.Key.stage.inj same).2).2.1)

theorem sentAt_nodup (nm : String) (C : CollectiveSpec.Collective) (r : Nat) :
    (sentAt nm C r).Nodup := by
  unfold sentAt
  split
  · have h := sends_steps_nodup C.pairs C.n r
    have e : ((SeededSpec.sends C.pairs C.n r).map fun x =>
        DependencySpec.Key.stage nm ⟨.allToAll, 0, x.1, x.2.1⟩) =
        ((SeededSpec.sends C.pairs C.n r).map fun x => (x.1, x.2.1)).map
          (fun p => DependencySpec.Key.stage nm ⟨.allToAll, 0, p.1, p.2⟩) := by
      rw [List.map_map]; rfl
    rw [e]
    apply List.Nodup.map_on _ h
    intro x _ y _ ex
    simp only [DependencySpec.Key.stage.injEq, CollectiveSpec.Position.mk.injEq] at ex
    exact Prod.ext ex.2.2.2.1 ex.2.2.2.2
  · split <;> simp
  · exact treeSent_nodup nm C r
  · unfold recursiveSentAt; split <;> simp
  · unfold hierarchySentAt; split <;> simp
  · unfold broadcastSentAt BroadcastSpec.sends
    rw [List.map_filterMap]
    apply List.Nodup.filterMap _ List.nodup_range
    intro a b x ha hb
    simp only [BroadcastSpec.sent] at ha hb
    split at ha <;> split at hb <;> simp_all [broadcastPosition]
    exact (CollectiveSpec.Position.mk.inj (DependencySpec.Key.stage.inj (ha.trans hb.symm)).2).2.1
  · exact nvlsSent_nodup nm _ _ r
  · apply List.Nodup.map_on _ List.nodup_range
    intro x _ y _ e
    simp only [DependencySpec.Key.stage.injEq, CollectiveSpec.Position.mk.injEq] at e
    exact e.2.2.1

theorem receivedAt_nodup (nm : String) (C : CollectiveSpec.Collective) (r : Nat) :
    ((receivedAt nm C r).map Prod.fst).Nodup := by
  unfold receivedAt
  split
  · have h := receipts_steps_nodup C.pairs C.n r
    have e : (((SeededSpec.receipts C.pairs C.n r).map fun x =>
        (DependencySpec.Key.stage nm ⟨.allToAll, 0, x.1, x.2.1⟩, x.2.2.2)).map Prod.fst) =
        ((SeededSpec.receipts C.pairs C.n r).map fun x => (x.1, x.2.1)).map
          (fun p => DependencySpec.Key.stage nm ⟨.allToAll, 0, p.1, p.2⟩) := by
      rw [List.map_map, List.map_map]; rfl
    rw [e]
    apply List.Nodup.map_on _ h
    intro x _ y _ ex
    simp only [DependencySpec.Key.stage.injEq, CollectiveSpec.Position.mk.injEq] at ex
    exact Prod.ext ex.2.2.2.1 ex.2.2.2.2
  · split <;> simp
  · exact treeReceived_nodup nm C r
  · unfold recursiveReceivedAt; split <;> simp
  · unfold hierarchyReceivedAt; split <;> simp
  · unfold broadcastReceivedAt BroadcastSpec.receipts
    rw [List.map_map, List.map_filterMap]
    apply List.Nodup.filterMap _ List.nodup_range
    intro a b x ha hb
    simp only [BroadcastSpec.received] at ha hb
    split at ha <;> split at hb <;> simp_all [broadcastPosition]
    exact (CollectiveSpec.Position.mk.inj (DependencySpec.Key.stage.inj (ha.trans hb.symm)).2).2.1
  · unfold nvlsReceivedAt NvlsSpec.Profile.receipts
    rw [List.map_map, List.map_filterMap]
    apply List.Nodup.filterMap _ List.nodup_range
    intro i j x hi hj
    split at hi <;> split at hj <;> simp_all [nvlsPosition]
    exact Nat.add_left_cancel
      (CollectiveSpec.Position.mk.inj (DependencySpec.Key.stage.inj (hi.trans hj.symm)).2).2.1
  · rw [List.map_map]
    apply List.Nodup.map_on _ List.nodup_range
    intro x _ y _ e
    simp only [Function.comp, DependencySpec.Key.stage.injEq, CollectiveSpec.Position.mk.injEq] at e
    exact e.2.2.1

theorem localS_group {P : Plan} {S : List String} {X : Group} {h : Nat} {k : DKey}
    (hl : LocalS P S X h k) : keyGroup k ∉ S := by
  induction hl with
  | compute _ hn _ => exact hn
  | sent _ hn _ hk => rw [sentAt_group _ _ _ _ hk]; exact hn
  | release _ _ _ _ _ ih => exact ih

theorem inboundS_group {P : Plan} {S : List String} {X : Group} {h : Nat} {m : DKey × Nat}
    (hl : InboundS P S X h m) : keyGroup m.1 ∉ S := by
  induction hl with
  | received _ hn _ hk => rw [receivedAt_group _ _ _ _ (List.mem_map_of_mem hk)]; exact hn
  | release _ _ _ _ _ ih => exact ih

theorem insL_nodup_true (L : List DKey) (k : DKey) (h : L.Nodup) : (insL true L k).Nodup := by
  unfold insL; split
  · exact h
  · next hn =>
    apply List.nodup_append.mpr
    refine ⟨h, List.nodup_singleton _, ?_⟩
    intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hn ⟨rfl, ha⟩

/-- With deduplication the model keeps each key once. -/
theorem mFollow_nodup_true {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) : ∀ (fuel : Nat) (skip direct : List String) (X : Group) (h : Nat)
    (st : St), st.1.Nodup → (st.2.map Prod.fst).Nodup →
      (mFollow P fuel skip direct true X h st).1.Nodup ∧
        ((mFollow P fuel skip direct true X h st).2.map Prod.fst).Nodup
  | 0, _, _, _, _, st, h1, h2 => by simpa [mFollow] using ⟨h1, h2⟩
  | fuel + 1, skip, direct, X, h, st, h1, h2 => by
    rw [mFollow_succ]
    induction X.after generalizing st with
    | nil => exact ⟨h1, h2⟩
    | cons nm rest ih =>
      simp only [List.foldl_cons]
      apply ih
      all_goals (
        unfold mStep
        split
        · first | exact h1 | exact h2
        · split
          · first | exact h1 | exact h2
          · next q hfq =>
            split
            · first | exact h1 | exact h2
            · next r hr =>
              split
              · first | exact insL_nodup_true _ _ h1 | exact h2
              · next C hk =>
                have o1 : (foldL true st.1 (sentAt q.name C r)).Nodup :=
                  nodup_foldL true _ _ h1 (sentAt_nodup _ _ _) (Or.inl rfl)
                have o2 : ((foldI true st.2 (receivedAt q.name C r)).map Prod.fst).Nodup := by
                  rw [foldI_keys]; exact nodup_foldL true _ _ h2 (receivedAt_nodup _ _ _) (Or.inl rfl)
                unfold stepC
                split
                · first
                  | exact (mFollow_nodup_true hG hP fuel _ _ _ _ (_, _) o1 o2).1
                  | exact (mFollow_nodup_true hG hP fuel _ _ _ _ (_, _) o1 o2).2
                · first | exact o1 | exact o2)

theorem contribL_group {P : Plan} {S : List String} {q : Group} {h : Nat} {k : DKey}
    (hc : ContribL P S q h k) (hq : q.name ∉ S) : keyGroup k ∉ S := by
  rcases hc with ⟨-, rfl⟩ | ⟨C, -, hk | ⟨-, hl⟩⟩
  · exact hq
  · rw [sentAt_group _ _ _ _ hk]; exact hq
  · exact localS_group hl

theorem contribI_group {P : Plan} {S : List String} {q : Group} {h : Nat} {m : DKey × Nat}
    (hc : ContribI P S q h m) (hq : q.name ∉ S) : keyGroup m.1 ∉ S := by
  rcases hc with ⟨C, -, hk | ⟨-, hl⟩⟩
  · rw [receivedAt_group _ _ _ _ (List.mem_map_of_mem hk)]; exact hq
  · exact inboundS_group hl

/-- Where the keys of the top walk's state come from: groups already walked, or groups the
dependent does not list. -/
def GroupsIn (done after : List String) (L : List DKey) : Prop :=
  ∀ k ∈ L, keyGroup k ∈ done ∨ keyGroup k ∉ after

theorem mStep_fn {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (fuel : Nat) (skip direct : List String) (d : Bool) (h : Nat) (st : St)
    (nm : String) (hst : Fn P st.2) : Fn P (mStep P fuel skip direct d h st nm).2 := by
  have := mFollow_fn hG hP (fuel + 1) skip direct d ⟨"", [], [nm], .compute⟩ h st hst
  rw [mFollow_succ] at this; simpa using this

theorem top_step {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (fuel : Nat) (X : Group)
    (hd : entryDepth depth X.after ≤ fuel)
    (h : Nat) (done : List String) (nm : String) (hnm : nm ∈ X.after) (st : St)
    (h1 : st.1.Nodup) (h2 : (st.2.map Prod.fst).Nodup)
    (keyNew : ∀ L : List DKey, GroupsIn done X.after L → ∀ k, keyGroup k = nm → k ∉ L)
    (widen : ∀ L : List DKey, GroupsIn done X.after L → GroupsIn (done ++ [nm]) X.after L)
    (g1 : GroupsIn done X.after st.1) (g2 : GroupsIn done X.after (st.2.map Prod.fst))
    (hfn : Fn P st.2) :
    (mStep P fuel [] X.after false h st nm).1.Nodup ∧
      ((mStep P fuel [] X.after false h st nm).2.map Prod.fst).Nodup ∧
      GroupsIn (done ++ [nm]) X.after (mStep P fuel [] X.after false h st nm).1 ∧
      GroupsIn (done ++ [nm]) X.after ((mStep P fuel [] X.after false h st nm).2.map Prod.fst) := by
  have base : st.1.Nodup ∧ (st.2.map Prod.fst).Nodup ∧ GroupsIn (done ++ [nm]) X.after st.1 ∧
      GroupsIn (done ++ [nm]) X.after (st.2.map Prod.fst) := ⟨h1, h2, widen _ g1, widen _ g2⟩
  unfold mStep
  rw [if_neg (by simp)]
  cases hf : find P nm with
  | none => exact base
  | some q =>
    obtain ⟨hqP, hqn⟩ := find_mem hf
    have hdq : depth q.name < fuel := by rw [hqn]; exact entryDepth_le.mp hd nm hnm
    simp only
    cases hr : rankIn q.hosts h with
    | none => exact base
    | some r =>
      obtain ⟨hm, rfl⟩ := (rankIn_iff.2) r hr
      simp only
      cases hk : q.kind with
      | compute =>
        simp only
        have kn : DependencySpec.Key.compute q.name (q.hosts.idxOf h) ∉ st.1 :=
          keyNew _ g1 _ (by simp [keyGroup, hqn])
        have e : insL false st.1 (.compute q.name (q.hosts.idxOf h)) =
            st.1 ++ [.compute q.name (q.hosts.idxOf h)] := by unfold insL; simp
        rw [e]
        refine ⟨List.nodup_append.mpr ⟨h1, List.nodup_singleton _, ?_⟩, h2, ?_, widen _ g2⟩
        · intro a ha b hb; simp at hb; subst hb; intro e'; subst e'; exact kn ha
        · intro k hk'
          rcases List.mem_append.mp hk' with h' | h'
          · exact widen _ g1 k h'
          · simp at h'; subst h'; left; simp [keyGroup, hqn]
      | collective C =>
        obtain ⟨key, layout, S, -, hco⟩ := hG.coll q hqP C hk
        have hfq : find P q.name = some q := by rw [hqn]; exact hf
        have rlt : q.hosts.idxOf h < C.n := by
          rw [← collOk_len hco]; exact List.idxOf_lt_length_of_mem hm
        have fr := recv_fn hfq hk _ rlt
        have sg : ∀ k ∈ sentAt q.name C (q.hosts.idxOf h), keyGroup k = nm := by
          intro k hk'; rw [sentAt_group _ _ _ _ hk', hqn]
        have rg : ∀ k ∈ (receivedAt q.name C (q.hosts.idxOf h)).map Prod.fst, keyGroup k = nm := by
          intro k hk'; rw [receivedAt_group _ _ _ _ hk', hqn]
        have o1 : (foldL false st.1 (sentAt q.name C (q.hosts.idxOf h))).Nodup :=
          nodup_foldL false _ _ h1 (sentAt_nodup _ _ _)
            (Or.inr fun k hk' => keyNew _ g1 k (sg k hk'))
        have o2 : ((foldI false st.2 (receivedAt q.name C (q.hosts.idxOf h))).map Prod.fst).Nodup := by
          rw [foldI_keys]
          exact nodup_foldL false _ _ h2 (receivedAt_nodup _ _ _)
            (Or.inr fun k hk' => keyNew _ g2 k (rg k hk'))
        have gO1 : GroupsIn (done ++ [nm]) X.after (foldL false st.1 (sentAt q.name C (q.hosts.idxOf h))) := by
          intro k hk'
          rcases (mem_foldL false _ _ k).mp hk' with h' | h'
          · exact widen _ g1 k h'
          · left; rw [sg k h']; simp
        have gO2 : GroupsIn (done ++ [nm]) X.after
            ((foldI false st.2 (receivedAt q.name C (q.hosts.idxOf h))).map Prod.fst) := by
          intro k hk'
          rw [foldI_keys] at hk'
          rcases (mem_foldL false _ _ k).mp hk' with h' | h'
          · exact widen _ g2 k h'
          · left; rw [rg k h']; simp
        show (stepC P fuel X.after false q C (q.hosts.idxOf h) h st).1.Nodup ∧
          ((stepC P fuel X.after false q C (q.hosts.idxOf h) h st).2.map Prod.fst).Nodup ∧
          GroupsIn (done ++ [nm]) X.after (stepC P fuel X.after false q C (q.hosts.idxOf h) h st).1 ∧
          GroupsIn (done ++ [nm]) X.after
            ((stepC P fuel X.after false q C (q.hosts.idxOf h) h st).2.map Prod.fst)
        unfold stepC
        split
        · have fnO : Fn P (foldI false st.2 (receivedAt q.name C (q.hosts.idxOf h))) :=
            fn_foldI false _ _ hfn fr
          obtain ⟨n1, n2⟩ := mFollow_nodup_true hG hP fuel X.after X.after q h (_, _) o1 o2
          have below := hP.entryDepth_lt hqP hdq
          refine ⟨n1, n2, ?_, ?_⟩
          · intro k hk'
            rcases (mem_mFollow_local P depth hP fuel q below X.after X.after true h _ k).mp hk' with
              h' | ⟨q', hq', hn', hc⟩
            · exact gO1 k h'
            · exact Or.inr (contribL_group hc hn')
          · intro k hk'
            obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hk'
            rcases (mem_mFollow_inbound hG hP fuel q below X.after X.after true h _ fnO m).mp hm' with
              h' | ⟨q', hq', hn', hc⟩
            · exact gO2 _ (List.mem_map_of_mem h')
            · exact Or.inr (contribI_group hc hn')
        · exact ⟨o1, o2, gO1, gO2⟩

/-- **The top walk keeps each key once.** Without deduplication a listed group's own keys are
new: no earlier key names it, and a release adds only groups the dependent does not list. -/
theorem top_nodup {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (fuel : Nat) (X : Group)
    (hd : entryDepth depth X.after ≤ fuel)
    (hnd : X.after.Nodup) (h : Nat) :
    ∀ (rest done : List String) (st : St), done ++ rest = X.after → st.1.Nodup →
      (st.2.map Prod.fst).Nodup → GroupsIn done X.after st.1 →
      GroupsIn done X.after (st.2.map Prod.fst) → Fn P st.2 →
      (rest.foldl (mStep P fuel [] X.after false h) st).1.Nodup ∧
        ((rest.foldl (mStep P fuel [] X.after false h) st).2.map Prod.fst).Nodup
  | [], _, st, _, h1, h2, _, _, _ => ⟨h1, h2⟩
  | nm :: rest, done, st, he, h1, h2, g1, g2, hfn => by
    simp only [List.foldl_cons]
    have hnm : nm ∈ X.after := by rw [← he]; simp
    have notdone : nm ∉ done := by
      intro hm; rw [← he] at hnd
      exact (List.nodup_append.mp hnd).2.2 nm hm nm List.mem_cons_self rfl
    have he' : (done ++ [nm]) ++ rest = X.after := by rw [← he]; simp
    have keyNew : ∀ L : List DKey, GroupsIn done X.after L → ∀ k, keyGroup k = nm → k ∉ L := by
      intro L gL k hk hm
      rcases gL k hm with h' | h'
      · rw [hk] at h'; exact notdone h'
      · rw [hk] at h'; exact h' hnm
    have widen : ∀ L : List DKey, GroupsIn done X.after L → GroupsIn (done ++ [nm]) X.after L := by
      intro L gL k hk; rcases gL k hk with h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr h'
    obtain ⟨n1, n2, gg1, gg2⟩ := top_step hG hP fuel X hd h done nm hnm st h1 h2 keyNew widen
      g1 g2 hfn
    exact top_nodup hG hP fuel X hd hnd h rest (done ++ [nm]) _ he' n1 n2 gg1 gg2
      (mStep_fn hG hP fuel _ _ false h st nm hfn)

/-! ## The entry against the specification -/

/-- The top walk needs one step for this list, then only the parents' depths. -/
noncomputable def entryModel (P : Plan) (depth : String → Nat) (g : Group) (h : Nat) : St :=
  mFollow P (entryDepth depth g.after + 1) [] g.after false g h ([], [])

/-- **The walk's model is the specification.** A host waits on exactly the local and inbound
keys induced by the parent list, each once. The dependent need not be in the named plan. -/
theorem model_waits {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ordOf : String → U64} {depth : String → Nat} (hG : GroupsOk GI groups P ordOf)
    (hP : PlanOk P depth) (g : Group) (hnd : g.after.Nodup) (h : Nat) :
    EntryWaits P g.after h (entryModel P depth g h).1 (entryModel P depth g h).2
      (isum (entryModel P depth g h).2) := by
  let f := entryDepth depth g.after
  have nd := top_nodup hG hP f g (Nat.le_refl _) hnd h g.after [] ([], []) (by simp)
    List.nodup_nil List.nodup_nil (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h)
  rw [← mFollow_succ] at nd
  unfold entryModel
  refine ⟨fun q hq => ⟨nd.1, fun k => ?_, nd.2, fun m => ?_, rfl⟩, ?_⟩
  · rw [mem_mFollow_local P depth hP (f + 1) g (Nat.lt_succ_self _) [] g.after false h ([], []) k,
      local_iff]
    simp [ListedAt, hq]
  · rw [mem_mFollow_inbound hG hP (f + 1) g (Nat.lt_succ_self _) [] g.after false h ([], [])
      (fun _ h => by simp at h) m, inbound_iff]
    simp [ListedAt, hq]
  · intro he
    simp [mFollow_succ, he, isum]

end CollectiveProof
