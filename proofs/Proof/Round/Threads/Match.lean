import Proof.Round.Threads.Lead
import Proof.Round.Threads.Life

/-! # Each reply and each batch finds its round

The channels say only that a thread gets the first messages of each sender, in order (`Arrived`). From this and from the numbers in the messages: the replies that
the coordinator takes in a round are the replies of this round, one of each worker, and the batches that a worker merges before a command are among those that the
workers sent to it in the round before. -/

namespace ThreadCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof RoundProof RoundCode

/-! ## Lists -/

section
variable {n : Nat} {A : Type}

/-- A list with one element for each number. -/
theorem singles {G : List (Fin n × A)} (all : (G.map Prod.fst).Perm (List.finRange n)) :
    ∃ q : Fin n → A, G.Perm ((List.finRange n).map fun v => (v, q v)) ∧ ∀ v, G.filter (fun a => a.1 = v) = [(v, q v)] := by
  classical
  have once : (G.map Prod.fst).Nodup := all.nodup_iff.mpr (List.nodup_finRange n)
  have nodup : G.Nodup := List.Nodup.of_map _ once
  have here (v : Fin n) : ∃ a, (v, a) ∈ G := by
    obtain ⟨⟨_, a⟩, mem, rfl⟩ := List.mem_map.mp (all.mem_iff.mpr (List.mem_finRange v))
    exact ⟨a, mem⟩
  choose q mem using here
  have is (e : Fin n × A) (inside : e ∈ G) : e = (e.1, q e.1) := List.inj_on_of_nodup_map once inside (mem e.1) rfl
  refine ⟨q, (List.perm_ext_iff_of_nodup nodup ?_).mpr fun e => ⟨fun h => ?_, fun h => ?_⟩, fun v => ?_⟩
  · exact (List.nodup_finRange n).map fun a b eq => congrArg Prod.fst eq
  · exact List.mem_map.mpr ⟨e.1, List.mem_finRange _, (is e h).symm⟩
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h; exact mem v
  · refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup (nodup.filter _) (List.nodup_singleton _)).mpr fun e => ?_)
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
    constructor
    · rintro ⟨h, rfl⟩; exact is e h
    · rintro rfl; exact ⟨mem v, rfl⟩

/-- **Each group has the next message of each sender**, if it has one message of each. -/
theorem aligned : ∀ {Gs : List (List (Fin n × A))} {posted : Fin n → List A}, (∀ G ∈ Gs, (G.map Prod.fst).Perm (List.finRange n)) →
    (∀ v, (Gs.flatten.filter fun a => a.1 = v).map Prod.snd <+: posted v) → ∀ (j : Nat) (G : List (Fin n × A)), Gs[j]? = some G →
    ∃ q : Fin n → A, (∀ v, (posted v)[j]? = some (q v)) ∧ (G.map Prod.snd).Perm ((List.finRange n).map q) := by
  intro Gs
  induction Gs with
  | nil => intro _ _ _ j G at'; simp at at'
  | cons G Gs ih =>
    intro posted all first j G' at'
    obtain ⟨q, perm, one⟩ := singles (all G List.mem_cons_self)
    have next (v : Fin n) : ∃ rest, posted v = q v :: rest ∧ (Gs.flatten.filter fun a => a.1 = v).map Prod.snd <+: rest := by
      obtain ⟨rest, eq⟩ := first v
      rw [List.flatten_cons, List.filter_append, one, List.singleton_append, List.map_cons, List.cons_append] at eq
      exact ⟨_, eq.symm, rest, rfl⟩
    choose rest is ahead using next
    cases j with
    | zero =>
      cases at'
      refine ⟨q, fun v => by rw [is v]; rfl, ?_⟩
      have := perm.map Prod.snd
      rwa [List.map_map] at this
    | succ j =>
      obtain ⟨q', get, perm'⟩ := ih (fun G mem => all G (List.mem_cons_of_mem _ mem)) ahead j G' at'
      exact ⟨q', fun v => by rw [is v]; exact get v, perm'⟩

/-- A marked list splits as the list splits. -/
theorem unflatten {V : Type} : ∀ {segs : List (List A)} {l : List (V × A)}, l.map Prod.snd = segs.flatten → ∃ Gs, l = List.flatten Gs ∧ Gs.map (List.map Prod.snd) = segs := by
  intro segs
  induction segs with
  | nil => intro l is; exact ⟨[], by simpa using is, rfl⟩
  | cons s segs ih =>
    intro l is
    rw [List.flatten_cons] at is
    obtain ⟨a, b, rfl, one, two⟩ := List.map_eq_append_iff.mp is
    obtain ⟨Gs, rfl, eq⟩ := ih two
    exact ⟨a :: Gs, rfl, by rw [List.map_cons, one, eq]⟩

theorem all_marks {l : List (Fin n)} (once : l.Nodup) (len : l.length = n) : l.Perm (List.finRange n) :=
  (List.subperm_of_subset once fun v _ => List.mem_finRange v).perm_of_length_le (by rw [List.length_finRange, len])

/-- A list is made of the parts of its senders. -/
theorem parted (key : A → Fin n) (l : List A) : l.Perm ((List.finRange n).flatMap fun v => l.filter fun a => key a = v) := by
  let _ : DecidableEq A := Classical.decEq A
  refine List.perm_iff_count.mpr fun e => ?_
  rw [List.count_flatMap]
  have term : (List.count e ∘ fun v => l.filter fun a => key a = v) = fun v => if v = key e then l.count e else 0 := by
    funext v
    simp only [Function.comp]
    split
    · next h => exact List.count_filter (by simpa using h.symm)
    · next h => exact List.count_eq_zero.mpr fun mem => h (of_decide_eq_true (List.mem_filter.mp mem).2).symm
  have sum (k : Nat) : ∀ s : List (Fin n), (s.map fun v => if v = key e then k else 0).sum = k * s.count (key e) := by
    intro s
    induction s with
    | nil => simp
    | cons v s ih => rw [List.map_cons, List.sum_cons, ih, List.count_cons]; by_cases h : v = key e <;> simp [h, Nat.mul_add, Nat.add_comm]
  rw [term, sum, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange (key e)), Nat.mul_one]

theorem flat_sublist {B : Type} {f g : B → List A} (h : ∀ v, (f v).Sublist (g v)) : ∀ l : List B, (l.flatMap f).Sublist (l.flatMap g)
  | [] => .slnil
  | v :: l => by rw [List.flatMap_cons, List.flatMap_cons]; exact (h v).append (flat_sublist h l)

/-- The group with number `j`, if the elements of each group have its number. -/
theorem group {key : A → Nat} : ∀ {ls : List (List A)} {c : Nat}, (∀ i l, ls[i]? = some l → ∀ x ∈ l, key x = i + c) → ∀ j,
    ls.flatten.filter (fun x => key x = j + c) = ls[j]?.getD [] := by
  intro ls
  induction ls with
  | nil => intro c _ j; rfl
  | cons l ls ih =>
    intro c keys j
    have rest : ∀ i l, ls[i]? = some l → ∀ x ∈ l, key x = i + (c + 1) := fun i l' at' x mem => by
      have := keys (i + 1) l' at' x mem; omega
    rw [List.flatten_cons, List.filter_append]
    cases j with
    | zero =>
      have none' : ls.flatten.filter (fun x => key x = 0 + c) = [] := List.filter_eq_nil_iff.mpr fun x mem => by
        obtain ⟨l', mem', inside⟩ := List.mem_flatten.mp mem
        obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem'
        have := rest i l' at' x inside
        simp; omega
      rw [none', List.append_nil, List.filter_eq_self.mpr fun x mem => by simpa using keys 0 l rfl x mem]; rfl
    | succ j =>
      rw [List.filter_eq_nil_iff.mpr fun x mem => by have := keys 0 l rfl x mem; simp; omega, List.nil_append]
      have := ih rest j
      rw [show j + (c + 1) = j + 1 + c by omega] at this
      exact this
end

/-! ## The replies -/

section
variable {J : Type} {n : Nat}

/-- What a worker told the coordinator: that it is ready, one reply for each round, and its LPs. -/
def post (ready : Usize × Option U64) (rs : List cpu.rounds.RoundReply) (f : cpu.rounds.Report J) : List (cpu.rounds.Reply J) :=
  .Ready ready.1 ready.2 :: (rs.map .Round ++ [.Finished f])

open Classical in
/-- **The replies of each round.** The coordinator took groups of `n` replies that name different workers. The first group is what the workers told at the start, the last
    one has their LPs, and the group of round `j` is reply `j` of each worker. -/
theorem replies_match {ready : Fin n → Usize × Option U64} {rs : Fin n → List cpu.rounds.RoundReply} {fs : Fin n → cpu.rounds.Report J}
    {first last : List (cpu.rounds.Reply J)} {rounds : List (List (cpu.rounds.Reply J))}
    (names : ∀ v, (ready v).1.val = v.val ∧ (fs v).worker.val = v.val ∧ ∀ r ∈ rs v, r.worker.val = v.val % 2 ^ 32)
    (arrived : Arrived (fun v => post (ready v) (rs v) (fs v)) (first ++ rounds.flatten ++ last))
    (groups : ∀ G ∈ first :: (rounds ++ [last]), G.length = n ∧ (G.map who).Nodup ∧ ∀ r ∈ G, who r < n) (count : ∀ v, (rs v).length = rounds.length) :
    first.Perm ((List.finRange n).map fun v => .Ready (ready v).1 (ready v).2) ∧ last.Perm ((List.finRange n).map fun v => .Finished (fs v)) ∧
      ∀ (j : Nat) (G : List (cpu.rounds.Reply J)), rounds[j]? = some G → ∃ q : Fin n → cpu.rounds.RoundReply, (∀ v, (rs v)[j]? = some (q v)) ∧ G.Perm ((List.finRange n).map fun v => .Round (q v)) := by
  obtain ⟨marked, is, first'⟩ := arrived
  have ahead (v : Fin n) : (marked.filter fun a => a.1 = v).map Prod.snd <+: post (ready v) (rs v) (fs v) := by convert first' v
  clear first'
  obtain ⟨Gs, rfl, eq⟩ := unflatten (segs := first :: (rounds ++ [last])) (by rw [is]; simp)
  have posted {e : Fin n × cpu.rounds.Reply J} (mem : e ∈ Gs.flatten) : e.2 ∈ post (ready e.1) (rs e.1) (fs e.1) :=
    (ahead e.1).subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, by simp⟩))
  have group {G} (mem : G ∈ Gs) : G.length = n ∧ ((G.map Prod.snd).map who).Nodup ∧ ∀ e ∈ G, who e.2 < n := by
    obtain ⟨a, b, c⟩ := groups (G.map Prod.snd) (eq ▸ List.mem_map_of_mem mem)
    exact ⟨by simpa using a, b, fun e h => c _ (List.mem_map_of_mem h)⟩
  have size : Gs.length = rounds.length + 2 := by have := congrArg List.length eq; simpa using this
  -- a run with a round has at most `2 ^ 32` workers
  have few : rounds.length ≠ 0 → n ≤ 2 ^ 32 := by
    intro some'
    by_contra many
    obtain ⟨N, isN⟩ : ∃ N : Fin n, N.val = 2 ^ 32 := ⟨⟨2 ^ 32, by omega⟩, rfl⟩
    let odd : cpu.rounds.Reply J → Bool := fun | .Round _ => false | _ => true
    have each (G) (mem : G ∈ Gs) : ∃ e ∈ G, e.1 = N ∧ odd e.2 = true := by
      obtain ⟨len, once, less⟩ := group mem
      have inside : 2 ^ 32 ∈ (G.map Prod.snd).map who := by
        have := (List.subperm_of_subset once (l₂ := List.range n) fun i h => by
          simp only [List.mem_map] at h
          obtain ⟨_, ⟨e, h, rfl⟩, rfl⟩ := h
          exact List.mem_range.mpr (less e h)).perm_of_length_le (by simp [len])
        exact this.mem_iff.mpr (List.mem_range.mpr (by omega))
      rw [List.map_map] at inside
      obtain ⟨e, h, at'⟩ := List.mem_map.mp inside
      obtain ⟨one, two, three⟩ := names e.1
      have p := posted (List.mem_flatten_of_mem mem h)
      change who e.2 = 2 ^ 32 at at'
      refine ⟨e, h, ?_⟩
      unfold post at p
      rcases List.mem_cons.mp p with p | p
      · rw [p] at at' ⊢; exact ⟨Fin.ext ((one.symm.trans at').trans isN.symm), rfl⟩
      · rcases List.mem_append.mp p with p | p
        · obtain ⟨r, mem', p⟩ := List.mem_map.mp p
          rw [← p] at at'
          have := three r mem'
          change r.worker.val = _ at at'
          omega
        · rw [List.mem_singleton.mp p] at at' ⊢; exact ⟨Fin.ext ((two.symm.trans at').trans isN.symm), rfl⟩
    have low : Gs.length ≤ ((Gs.flatten.filter fun a => a.1 = N).map Prod.snd).countP odd := by
      clear is eq posted ahead group size
      induction Gs with
      | nil => simp
      | cons G Gs ih =>
        rw [List.flatten_cons, List.filter_append, List.map_append, List.countP_append, List.length_cons]
        have := ih fun G mem => each G (List.mem_cons_of_mem _ mem)
        obtain ⟨e, h, at', o⟩ := each G List.mem_cons_self
        have : 0 < ((G.filter fun a => a.1 = N).map Prod.snd).countP odd :=
          List.countP_pos_iff.mpr ⟨e.2, List.mem_map_of_mem (List.mem_filter.mpr ⟨h, by simpa using at'⟩), o⟩
        omega
    have high := (ahead N).sublist.countP_le (p := odd)
    have two : (post (ready N) (rs N) (fs N)).countP odd = 2 := by
      unfold post
      rw [List.countP_cons, List.countP_append, List.countP_map, List.countP_eq_zero.mpr (by simp [odd])]
      simp [odd]
    omega
  have named {e : Fin n × cpu.rounds.Reply J} (mem : e ∈ Gs.flatten) : who e.2 = e.1.val := by
    obtain ⟨one, two, three⟩ := names e.1
    have p := posted mem
    unfold post at p
    rcases List.mem_cons.mp p with p | p
    · rw [p]; exact one
    · rcases List.mem_append.mp p with p | p
      · obtain ⟨r, mem', p⟩ := List.mem_map.mp p
        rw [← p]
        change r.worker.val = _
        have : (rs e.1).length ≠ 0 := by have := List.length_pos_of_mem mem'; omega
        have := few (count e.1 ▸ this)
        rw [three r mem', Nat.mod_eq_of_lt (by have := e.1.isLt; omega)]
      · rw [List.mem_singleton.mp p]; exact two
  have marks (G) (mem : G ∈ Gs) : (G.map Prod.fst).Perm (List.finRange n) := by
    obtain ⟨len, once, _⟩ := group mem
    refine all_marks (List.Nodup.of_map (fun v : Fin n => v.val) ?_) (by simpa using len)
    rw [List.map_map] at once ⊢
    exact List.map_congr_left (fun e h => named (List.mem_flatten_of_mem mem h)) ▸ once
  have at' {j : Nat} {G} (here : (first :: (rounds ++ [last]))[j]? = some G) : ∃ q : Fin n → cpu.rounds.Reply J,
      (∀ v, (post (ready v) (rs v) (fs v))[j]? = some (q v)) ∧ G.Perm ((List.finRange n).map q) := by
    rw [← eq, List.getElem?_map] at here
    obtain ⟨G', get, rfl⟩ := Option.map_eq_some_iff.mp here
    exact aligned marks ahead j G' get
  refine ⟨?_, ?_, fun j G here => ?_⟩
  · obtain ⟨q, get, perm⟩ := at' (j := 0) rfl
    refine perm.trans (List.Perm.of_eq (List.map_congr_left fun v _ => ?_))
    exact (Option.some.inj (get v)).symm
  · obtain ⟨q, get, perm⟩ := at' (j := rounds.length + 1) (G := last) (by simp)
    refine perm.trans (List.Perm.of_eq (List.map_congr_left fun v _ => ?_))
    have := get v
    unfold post at this
    rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp [count v])] at this
    simpa [count v] using this.symm
  · have less := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨q, get, perm⟩ := at' (j := j + 1) (G := G) (by rw [List.getElem?_cons_succ, List.getElem?_append_left less]; exact here)
    have each (v : Fin n) : ∃ r, (rs v)[j]? = some r ∧ q v = .Round r := by
      have := get v
      unfold post at this
      rw [List.getElem?_cons_succ, List.getElem?_append_left (by simpa [count v] using less), List.getElem?_map] at this
      obtain ⟨r, a, b⟩ := Option.map_eq_some_iff.mp this
      exact ⟨r, a, b.symm⟩
    choose r one two using each
    exact ⟨r, one, perm.trans (List.Perm.of_eq (List.map_congr_left fun v _ => two v))⟩
end

/-! ## The batches -/

/-- The batches for worker `w` among those that a worker sent. -/
def sentFor (w : Nat) (os : List (Usize × cpu.rounds.Batch)) : List cpu.rounds.Batch := (os.filter fun a => a.1.val = w).map Prod.snd

/-- **The batches of each round.** A worker that merges batches with the number of a round got them from what the workers sent to it in this round. -/
theorem batches_match {n w c : Nat} {oss : Fin n → List (List (Usize × cpu.rounds.Batch))} {ms : List (List cpu.rounds.Batch)} {got left : List cpu.rounds.Batch}
    (arrived : Arrived (fun v => sentFor w (oss v).flatten) got) (all : got.Perm (ms.flatten ++ left)) (numbers : ∀ j m, ms[j]? = some m → ∀ b ∈ m, b.round.val + 1 = j + c)
    (rounds : ∀ v j os, (oss v)[j]? = some os → ∀ b ∈ os, b.2.round.val = j + c) {j : Nat} {m : List cpu.rounds.Batch} (here : ms[j + 1]? = some m) :
    m.Subperm ((List.finRange n).flatMap fun v => sentFor w ((oss v)[j]?.getD [])) := by
  classical
  obtain ⟨marked, rfl, ahead⟩ := arrived
  let P : cpu.rounds.Batch → Bool := fun b => b.round.val = j + c
  have one : m.Subperm ((marked.map Prod.snd).filter P) := by
    have keep : m.filter P = m := List.filter_eq_self.mpr fun b mem => by have := numbers _ _ here b mem; simp [P]; omega
    rw [← keep]
    refine List.Subperm.filter _ ?_
    refine List.Subperm.trans (List.Sublist.subperm ?_) all.symm.subperm
    exact (List.sublist_flatten_of_mem (List.mem_of_getElem? here)).trans (List.sublist_append_left _ _)
  refine one.trans ?_
  have two : ((marked.map Prod.snd).filter P).Perm ((List.finRange n).flatMap fun v => ((marked.filter fun a => a.1 = v).map Prod.snd).filter P) := by
    have := ((parted Prod.fst marked).map Prod.snd).filter P
    rwa [List.map_flatMap, List.filter_flatMap] at this
  refine two.subperm.trans (List.Sublist.subperm (flat_sublist (fun v => ?_) _))
  have three := ((ahead v).sublist.filter P)
  have four : (sentFor w (oss v).flatten).filter P = sentFor w ((oss v)[j]?.getD []) := by
    unfold sentFor
    rw [← group (key := fun b : Usize × cpu.rounds.Batch => b.2.round.val) (rounds v) j, List.filter_map, List.filter_filter, List.filter_filter]
    refine congrArg _ (List.filter_congr fun b _ => ?_)
    simp only [Function.comp, P]
    exact Bool.and_comm ..
  rw [← four]
  convert three

end ThreadCode
