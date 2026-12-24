import Proof.Round.Threads.Counts
import Proof.Round.Threads.Histories

/-! # The loop of the coordinator

`coordinate` as a sequence (`Leading`): in each round it takes the horizon from the reports, sends each worker its command with the number of batches to expect, and
takes one reply of each worker. The replies come in any order. -/

namespace ThreadCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof RoundProof RoundCode
open DispatchProof.Completion (bound same)

variable {J U : Type} {C : cpu.rounds.CoordinatorLinks U J} {told : U → List (Usize × cpu.rounds.Command)} {took : U → List (cpu.rounds.Reply J)}
  {s s' : cpu.rounds.Coordinator J} {t t' : U}

set_option hygiene false in
/-- The branch in which a call returned an error. -/
macro "breaks" : tactic => `(tactic| (cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run))

/-! ## One reply -/

/-- The worker that a reply names, the least time that it reports, the owners that get a batch, and the LPs that it brings. -/
def who : cpu.rounds.Reply J → Nat
  | .Ready w _ => w.val
  | .Round r => r.worker.val
  | .Finished f => f.worker.val
  | .Failed _ => 0
def reports : cpu.rounds.Reply J → Option (Option U64)
  | .Ready _ l => some l
  | .Round r => some r.least_ns
  | _ => none
def Owes (r : cpu.rounds.Reply J) (o : Nat) : Prop := match r with
  | .Round r => Has r.owners o
  | _ => False
def brings : cpu.rounds.Reply J → List J
  | .Finished f => f.lps.val
  | _ => []

/-- **The coordinator took one reply.** -/
structure Took (s : cpu.rounds.Coordinator J) (r : cpu.rounds.Reply J) (s' : cpu.rounds.Coordinator J) : Prop where
  fresh : s.replied.val[who r]? = some false
  replied : s'.replied.val = s.replied.val.set (who r) true
  size : s'.least_ns.val.length = s.least_ns.val.length
  least : ∀ l, reports r = some l → s'.least_ns.val[who r]? = some l
  others : ∀ i, i ≠ who r → s'.least_ns.val[i]? = s.least_ns.val[i]?
  batches : Adds s.batches.val s'.batches.val (Owes r)
  lps : s'.lps.val = s.lps.val ++ brings r
  round : s'.round = s.round

theorem took_reply {r : cpu.rounds.Reply J} (run : cpu.rounds.take_reply s r = ok (.Ok (), s')) : Took s r s' := by
  have set_least {v : alloc.vec.Vec (Option U64)} {i : Usize} {old l : Option U64} (here : v.val[i.val]? = some old) :
      (v.set i l).val.length = v.val.length ∧ (v.set i l).val[i.val]? = some l ∧ ∀ j, j ≠ i.val → (v.set i l).val[j]? = v.val[j]? := by
    rw [alloc.vec.Vec.set_val_eq]
    exact ⟨List.length_set, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1, fun j ne => List.getElem?_set_ne (Ne.symm ne)⟩
  have wide {w : U32} {i : Usize} (cast : (lift (UScalar.cast .Usize w) : Result Usize) = ok i) : i.val = w.val := by
    rw [← same cast, UScalar.cast_val_eq]
    have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le w.hBounds this)
  unfold cpu.rounds.take_reply at run
  cases r with
  | Failed e => cases same run
  | Ready w l =>
    dsimp only at run
    obtain ⟨b, read, run⟩ := bound run
    have read := read_is read
    split at run
    · cases same run
    next no =>
    have no : b = false := by simpa using no
    subst no
    obtain ⟨⟨_, back⟩, write, run⟩ := bound run
    obtain ⟨_, rfl⟩ := write_is write
    obtain ⟨⟨_, back⟩, write, run⟩ := bound run
    obtain ⟨here, rfl⟩ := write_is write
    cases same run
    obtain ⟨len, self, other⟩ := set_least (l := l) here
    exact ⟨read, alloc.vec.Vec.set_val_eq .., len, by rintro _ ⟨⟩; exact self, other, (Adds.none _).congr fun _ => Iff.rfl, by simp [brings], rfl⟩
  | Round q =>
    dsimp only at run
    split at run
    swap
    · cases same run
    obtain ⟨i, cast, run⟩ := bound run
    have cast : i.val = q.worker.val := wide cast
    obtain ⟨b, read, run⟩ := bound run
    have read := read_is read
    split at run
    · cases same run
    next no =>
    have no : b = false := by simpa using no
    subst no
    obtain ⟨i₁, cast₁, run⟩ := bound run
    obtain ⟨⟨_, back⟩, write, run⟩ := bound run
    obtain ⟨_, rfl⟩ := write_is write
    obtain ⟨i₂, cast₂, run⟩ := bound run
    obtain ⟨⟨_, back⟩, write, run⟩ := bound run
    obtain ⟨here, rfl⟩ := write_is write
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨v, back⟩, d, run⟩ := bound run
    obtain ⟨v', count, run⟩ := bound run
    cases same run
    have is₁ : i₁.val = q.worker.val := wide cast₁
    have is₂ : i₂.val = q.worker.val := wide cast₂
    obtain ⟨len, self, other⟩ := set_least (l := q.least_ns) here
    rw [is₂] at self other
    refine ⟨by rw [cast] at read; exact read, by change _ = s.replied.val.set q.worker.val true; rw [← is₁]; exact alloc.vec.Vec.set_val_eq .., len, by rintro _ ⟨⟩; exact self, other, ?_, by simp [brings], rfl⟩
    cases same d
    exact counted count
  | Finished f =>
    dsimp only at run
    obtain ⟨b, read, run⟩ := bound run
    have read := read_is read
    split at run
    · cases same run
    next no =>
    have no : b = false := by simpa using no
    subst no
    obtain ⟨⟨_, back⟩, write, run⟩ := bound run
    obtain ⟨_, rfl⟩ := write_is write
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨v, _⟩, join, run⟩ := bound run
    obtain ⟨x, list, join⟩ := bound join
    cases same join
    cases same run
    exact ⟨read, alloc.vec.Vec.set_val_eq .., rfl, nofun, fun _ _ => rfl, (Adds.none _).congr fun _ => Iff.rfl, list_is list, rfl⟩

/-! ## All replies of a round -/

open Classical in
/-- **The coordinator took these replies**, one of each worker that had not replied. -/
structure Taken (s : cpu.rounds.Coordinator J) (rs : List (cpu.rounds.Reply J)) (s' : cpu.rounds.Coordinator J) : Prop where
  once : (rs.map who).Nodup
  fresh : ∀ r ∈ rs, s.replied.val[who r]? = some false
  size : s'.least_ns.val.length = s.least_ns.val.length ∧ s'.batches.val.length = s.batches.val.length ∧ s'.replied.val.length = s.replied.val.length
  least : ∀ r ∈ rs, ∀ l, reports r = some l → s'.least_ns.val[who r]? = some l
  others : ∀ i, i ∉ rs.map who → s'.least_ns.val[i]? = s.least_ns.val[i]? ∧ s'.replied.val[i]? = s.replied.val[i]?
  owners : ∀ r ∈ rs, ∀ o, Owes r o → o < s.batches.val.length
  batches : ∀ o a, s.batches.val[o]? = some a → ∃ b, s'.batches.val[o]? = some b ∧ b.val = a.val + rs.countP fun r => Owes r o
  lps : s'.lps.val = s.lps.val ++ rs.flatMap brings

theorem Taken.nil (s : cpu.rounds.Coordinator J) : Taken s [] s :=
  ⟨.nil, by simp, ⟨rfl, rfl, rfl⟩, by simp, fun _ _ => ⟨rfl, rfl⟩, by simp, fun _ a at' => ⟨a, at', by simp⟩, by simp⟩

theorem Taken.cons {s s₁ s' : cpu.rounds.Coordinator J} {r : cpu.rounds.Reply J} {rs} (one : Took s r s₁) (rest : Taken s₁ rs s') : Taken s (r :: rs) s' := by
  classical
  have inside := (List.getElem?_eq_some_iff.mp one.fresh).1
  have new : who r ∉ rs.map who := by
    intro mem
    obtain ⟨q, mem, eq⟩ := List.mem_map.mp mem
    have := rest.fresh q mem
    rw [eq, one.replied, List.getElem?_set_self inside] at this
    cases this
  obtain ⟨a, b, c⟩ := rest.size
  refine ⟨List.nodup_cons.mpr ⟨new, rest.once⟩, fun q mem => ?_, ⟨a.trans one.size, b.trans one.batches.1, by rw [c, one.replied, List.length_set]⟩, fun q mem l is => ?_,
    fun i no => ?_, fun q mem o owes => ?_, fun o x at' => ?_, ?_⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact one.fresh
    · have := rest.fresh q mem
      rwa [one.replied, List.getElem?_set_ne fun eq => new (by rw [eq]; exact List.mem_map_of_mem mem)] at this
  · rcases List.mem_cons.mp mem with rfl | mem
    · rw [(rest.others _ new).1]; exact one.least l is
    · exact rest.least q mem l is
  · rw [List.map_cons, List.mem_cons, not_or] at no
    obtain ⟨one', two⟩ := rest.others i no.2
    exact ⟨one'.trans (one.others i no.1), two.trans (by rw [one.replied, List.getElem?_set_ne (Ne.symm no.1)])⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact one.batches.2.1 o owes
    · rw [← one.batches.1]; exact rest.owners q mem o owes
  · obtain ⟨y, at₁, is⟩ := one.batches.2.2 o x at'
    obtain ⟨z, at₂, is'⟩ := rest.batches o y at₁
    refine ⟨z, at₂, ?_⟩
    rw [is', is, List.countP_cons]
    simp only [decide_eq_true_eq]
    omega
  · rw [rest.lps, one.lps, List.flatMap_cons, List.append_assoc]

theorem taken_loop (leads : Leads C told took) : ∀ {left : Usize} {s : cpu.rounds.Coordinator J} {t : U}, cpu.rounds.take_replies_loop C s t left = ok (.Ok (), s', t') →
    ∃ rs, Taken s rs s' ∧ rs.length = left.val ∧ told t' = told t ∧ took t' = took t ++ rs := by
  intro left
  generalize size : left.val = k
  induction k generalizing left with
  | zero =>
    intro s t run
    rw [cpu.rounds.take_replies_loop.eq_def] at run
    have : left = 0#usize := UScalar.eq_of_val_eq size
    subst this
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at run
    cases same run
    exact ⟨[], .nil _, rfl, rfl, by simp⟩
  | succ k ih =>
    intro s t run
    rw [cpu.rounds.take_replies_loop.eq_def] at run
    rw [ite_eq_left (by simp only [bne_iff_ne, ne_eq]; rintro rfl; simp at size)] at run
    obtain ⟨⟨r, s₁, t₁⟩, next, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => breaks
    | Ok u =>
    cases same branch
    dsimp only at run
    obtain ⟨less, sub, run⟩ := bound run
    have sub : less.val = k := by
      have := UScalar.sub_equiv left 1#usize
      rw [sub] at this
      have : left.val = less.val + 1 := by simpa using this.2.1
      omega
    obtain ⟨⟨o, t₂⟩, take, next⟩ := bound next
    cases o with
    | none => cases same next
    | some reply =>
    obtain ⟨⟨r, s₂⟩, one, next⟩ := bound next
    cases same next
    obtain ⟨told₁, took₁⟩ := leads.next take
    obtain ⟨rs, taken, len, told₂, took₂⟩ := ih sub run
    exact ⟨reply :: rs, .cons (took_reply one) taken, by rw [List.length_cons, len], told₂.trans told₁, by rw [took₂, took₁]; simp⟩

theorem taken_all (leads : Leads C told took) (run : cpu.rounds.take_replies C s t = ok (.Ok (), s', t')) :
    ∃ rs, Taken s rs s' ∧ rs.length = s.replied.val.length ∧ told t' = told t ∧ took t' = took t ++ rs := by
  obtain ⟨rs, taken, len, rest⟩ := taken_loop leads run
  exact ⟨rs, taken, by simpa using len, rest⟩

/-! ## The commands of a round -/

/-- The command for a horizon, or the last one. -/
def order (h : Option U64) (n : U64) : cpu.rounds.Command := match h with
  | some h => .Run h n
  | none => .Finish n

/-- **The coordinator sent each worker its command**, with the number of batches that wait for it, and forgot these numbers and who had replied. -/
structure Commanded (s : cpu.rounds.Coordinator J) (h : Option U64) (cs : List (Usize × cpu.rounds.Command)) (s' : cpu.rounds.Coordinator J) : Prop where
  each : ∀ i a, s.batches.val[i]? = some a → (cs.filter fun e => e.1.val = i).map Prod.snd = [order h a]
  batches : s'.batches.val = List.replicate s.batches.val.length 0#u64
  replied : s'.replied.val = List.replicate s.replied.val.length false
  rest : s'.least_ns = s.least_ns ∧ s'.lps = s.lps ∧ s'.round = s.round

theorem commanded_loop (leads : Leads C told took) {h : Option U64} : ∀ {k : Usize} {s : cpu.rounds.Coordinator J} {t t' : U} {v v₁ v₂ i o i₁ i₂ v₃ x},
    s.batches.val.length = s.replied.val.length → cpu.rounds.command_all_loop C s t h k = ok (.Ok (), v, v₁, v₂, i, o, i₁, i₂, v₃, x, t') →
    ∃ cs, told t' = told t ++ cs ∧ took t' = took t ∧ v = s.least_ns ∧ i = s.round ∧ v₃ = s.lps ∧ (∀ e ∈ cs, k.val ≤ e.1.val) ∧
      (∀ i a, k.val ≤ i → s.batches.val[i]? = some a → (cs.filter fun e => e.1.val = i).map Prod.snd = [order h a]) ∧
      v₁.val = s.batches.val.take k.val ++ List.replicate (s.batches.val.length - k.val) 0#u64 ∧
      v₂.val = s.replied.val.take k.val ++ List.replicate (s.replied.val.length - k.val) false := by
  intro k s
  generalize size : s.replied.val.length - k.val = n
  induction n generalizing k s with
  | zero =>
    intro t t' v v₁ v₂ i o i₁ i₂ v₃ x len run
    rw [cpu.rounds.command_all_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (by simp; omega)] at run
    cases same run
    refine ⟨[], by simp, rfl, rfl, rfl, rfl, by simp, fun i a le at' => ?_, ?_, ?_⟩
    · have := (List.getElem?_eq_some_iff.mp at').1; omega
    · rw [List.take_of_length_le (by omega), show s.batches.val.length - k.val = 0 by omega]; simp
    · rw [List.take_of_length_le (by omega)]; simp
  | succ n ih =>
    intro t t' v v₁ v₂ i o i₁ i₂ v₃ x len run
    rw [cpu.rounds.command_all_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp; omega)] at run
    obtain ⟨a, read, run⟩ := bound run
    have read := read_is read
    obtain ⟨⟨_, back⟩, write, run⟩ := bound run
    obtain ⟨_, rfl⟩ := write_is write
    obtain ⟨⟨u, command⟩, which, run⟩ := bound run
    have which : u = s.batches.set k 0#u64 ∧ command = order h a := by cases h <;> cases same which <;> exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := which
    obtain ⟨⟨yes, t₁⟩, send, run⟩ := bound run
    simp only [uncurry] at run
    split at run
    swap
    · cases same run
    next is =>
    subst is
    obtain ⟨told₁, took₁⟩ := leads.command send
    obtain ⟨⟨_, back⟩, write, run⟩ := bound run
    obtain ⟨here, rfl⟩ := write_is write
    obtain ⟨next, inc, run⟩ := bound run
    have inc := step_is inc
    obtain ⟨cs, told₂, took₂, rfl, rfl, rfl, above, each, is₁, is₂⟩ := ih (by simp; omega) (by simp [len]) run
    simp only [alloc.vec.Vec.set_val_eq, List.length_set] at each is₁ is₂
    have in₁ := (List.getElem?_eq_some_iff.mp read).1
    have in₂ := (List.getElem?_eq_some_iff.mp here).1
    have cut {α : Type} {l : List α} {e : α} (inside : k.val < l.length) :
        (l.set k.val e).take next.val ++ List.replicate (l.length - next.val) e = l.take k.val ++ List.replicate (l.length - k.val) e := by
      rw [inc, List.take_add_one, List.getElem?_set_self inside, List.take_set_of_le (Nat.le_refl _), show l.length - k.val = (l.length - (k.val + 1)) + 1 by omega, List.replicate_succ]
      simp
    refine ⟨(k, order h a) :: cs, by rw [told₂, told₁]; simp, took₂.trans took₁, rfl, rfl, rfl, fun e mem => ?_, fun i b le at' => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · have := above e mem; omega
    · by_cases eq : i = k.val
      · subst eq
        rw [read] at at'; cases at'
        rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr fun e mem => by have := above e mem; simp; omega]
        rfl
      · rw [List.filter_cons_of_neg (by simpa using Ne.symm eq)]
        exact each i b (by omega) (by rw [List.getElem?_set_ne (Ne.symm eq)]; exact at')
    · rw [is₁]; exact cut in₁
    · rw [is₂]
      have := cut (e := false) in₂
      rwa [size, show s.replied.val.length - next.val = n by omega] at this

theorem commanded_all (leads : Leads C told took) {h : Option U64} (len : s.batches.val.length = s.replied.val.length)
    (run : cpu.rounds.command_all C s t h = ok (.Ok (), s', t')) : ∃ cs, Commanded s h cs s' ∧ told t' = told t ++ cs ∧ took t' = took t := by
  obtain ⟨⟨r, v, v₁, v₂, i, o, i₁, i₂, v₃, x, t₁⟩, loop, run⟩ := bound run
  cases same run
  obtain ⟨cs, told₁, took₁, rfl, rfl, rfl, _, each, is₁, is₂⟩ := commanded_loop leads len loop
  exact ⟨cs, ⟨fun i a => each i a (Nat.zero_le _), by simpa using is₁, by simpa using is₂, rfl, rfl, rfl⟩, told₁, took₁⟩

/-! ## The rounds -/

/-- **The rounds of the coordinator** from the state `s` to the state `s'`, with the commands and the replies of each round. -/
inductive Leading (delay : Option U64) (stop : U128) : cpu.rounds.Coordinator J → List (List (Usize × cpu.rounds.Command)) → List (List (cpu.rounds.Reply J)) →
    cpu.rounds.Coordinator J → Prop
  | over {s : cpu.rounds.Coordinator J} (done : cpu.next_horizon s.least_ns.deref delay stop = ok none) : Leading delay stop s [] [] s
  | round {s s₁ s₂ s₃ last : cpu.rounds.Coordinator J} {cs rs css rss first horizon} (next : cpu.next_horizon s.least_ns.deref delay stop = ok (some (first, horizon)))
      (sent : Commanded s (some (UScalar.cast .U64 horizon)) cs s₁) (got : Taken s₁ rs s₂) (all : rs.length = s.replied.val.length)
      (kept : s₃.least_ns = s₂.least_ns ∧ s₃.batches = s₂.batches ∧ s₃.replied = s₂.replied ∧ s₃.lps = s₂.lps)
      (rest : Leading delay stop s₃ css rss last) : Leading delay stop s (cs :: css) (rs :: rss) last

/-- The counts stay as many as the workers. -/
theorem Leading.sizes {delay stop} {css rss} (leading : Leading delay stop s css rss s') (len : s.batches.val.length = s.replied.val.length) :
    s'.batches.val.length = s'.replied.val.length := by
  induction leading with
  | over => exact len
  | round _ sent got _ kept _ ih =>
    exact ih (by rw [kept.2.1, kept.2.2.1, got.size.2.1, got.size.2.2, sent.batches, sent.replied]; simpa using len)

theorem led_round (leads : Leads C told took) {first h : U64} (len : s.batches.val.length = s.replied.val.length)
    (run : cpu.rounds.command_round C s t first h = ok (.Ok (), s', t')) :
    ∃ cs rs s₁ s₂, Commanded s (some h) cs s₁ ∧ Taken s₁ rs s₂ ∧ rs.length = s.replied.val.length ∧
      (s'.least_ns = s₂.least_ns ∧ s'.batches = s₂.batches ∧ s'.replied = s₂.replied ∧ s'.lps = s₂.lps) ∧ told t' = told t ++ cs ∧ took t' = took t ++ rs := by
  obtain ⟨⟨_, t₁⟩, now, run⟩ := bound run
  obtain ⟨told₁, took₁⟩ := leads.now now
  dsimp only at run
  obtain ⟨⟨r, s₁, t₂⟩, command, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => breaks
  | Ok u =>
  cases same branch
  dsimp only at run
  obtain ⟨cs, commanded, told₂, took₂⟩ := commanded_all leads len command
  obtain ⟨⟨_, t₃⟩, now, run⟩ := bound run
  obtain ⟨told₃, took₃⟩ := leads.now now
  obtain ⟨⟨r, s₂, t₄⟩, take, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => breaks
  | Ok u =>
  cases same branch
  dsimp only at run
  obtain ⟨rs, taken, all, told₄, took₄⟩ := taken_all leads take
  obtain ⟨⟨_, t₅⟩, now, run⟩ := bound run
  obtain ⟨told₅, took₅⟩ := leads.now now
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨t₆, done, run⟩ := bound run
  obtain ⟨told₆, took₆⟩ := leads.completed done
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  refine ⟨cs, rs, s₁, s₂, commanded, taken, by rw [all, commanded.replied]; simp, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rw [told₆, told₅, told₄, told₃, told₂, told₁]
  · rw [took₆, took₅, took₄, took₃, took₂, took₁]

section
open Lean.Order

/-- **`command_rounds` is `Leading`.** -/
theorem led_rounds (leads : Leads C told took) {delay : Option U64} {stop : U128} : ∀ (s : cpu.rounds.Coordinator J) (t : U),
    Says (fun v => v.1 = .Ok () → s.batches.val.length = s.replied.val.length →
      ∃ css rss, Leading delay stop s css rss v.2.1 ∧ told v.2.2 = told t ++ css.flatten ∧ took v.2.2 = took t ++ rss.flatten)
      (cpu.rounds.command_rounds_loop C s t delay stop) := by
  refine cpu.rounds.command_rounds_loop.fixpoint_induct C delay stop
    (fun loop => ∀ (s : cpu.rounds.Coordinator J) (t : U), Says (fun v => v.1 = .Ok () → s.batches.val.length = s.replied.val.length →
      ∃ css rss, Leading delay stop s css rss v.2.1 ∧ told v.2.2 = told t ++ css.flatten ∧ took v.2.2 = took t ++ rss.flatten) (loop s t)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_apply (fun _ => Says _) _ (limits _) | apply admissible_pi; intro)
  · intro loop ih s t v run fine len
    dsimp only at run
    obtain ⟨o, next, run⟩ := bound run
    cases o with
    | none => cases same run; exact ⟨[], [], .over next, by simp, by simp⟩
    | some x =>
    obtain ⟨first, horizon⟩ := x
    dsimp only at run
    obtain ⟨h, cast, run⟩ := bound run
    cases same cast
    obtain ⟨⟨r, s₁, t₁⟩, round, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases fine
    | Ok u =>
    cases same branch
    obtain ⟨cs, rs, s₂, s₃, sent, got, all, kept, told₁, took₁⟩ := led_round leads len round
    obtain ⟨css, rss, rest, told₂, took₂⟩ := ih s₁ t₁ v run fine (by
      rw [kept.2.1, kept.2.2.1, got.size.2.1, got.size.2.2, sent.batches, sent.replied]; simpa using len)
    exact ⟨cs :: css, rs :: rss, .round next sent got all kept rest, by rw [told₂, told₁]; simp, by rw [took₂, took₁]; simp⟩
end

/-- **`coordinate`**: the first replies, the rounds, the last command and the last replies. -/
theorem led (leads : Leads C told took) {delay : Option U64} {stop : U128} (len : s.batches.val.length = s.replied.val.length)
    (run : cpu.rounds.coordinate C s t delay stop = ok (.Ok (), s', t')) :
    ∃ rs₀ s₀ css rss s₁ cs s₂ rs, Taken s rs₀ s₀ ∧ rs₀.length = s.replied.val.length ∧ Leading delay stop s₀ css rss s₁ ∧ Commanded s₁ none cs s₂ ∧ Taken s₂ rs s' ∧
      rs.length = s₂.replied.val.length ∧ told t' = told t ++ css.flatten ++ cs ∧ took t' = took t ++ rs₀ ++ rss.flatten ++ rs := by
  obtain ⟨⟨r, s₀, t₁⟩, take, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => breaks
  | Ok u =>
  cases same branch
  dsimp only at run
  obtain ⟨rs₀, taken₀, all₀, told₁, took₁⟩ := taken_all leads take
  have len₀ : s₀.batches.val.length = s₀.replied.val.length := by rw [taken₀.size.2.1, taken₀.size.2.2, len]
  obtain ⟨⟨r, s₁, t₂⟩, rounds, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => breaks
  | Ok u =>
  cases same branch
  dsimp only at run
  obtain ⟨css, rss, leading, told₂, took₂⟩ := led_rounds leads s₀ t₁ _ rounds rfl len₀
  have len₁ := leading.sizes len₀
  obtain ⟨⟨r, s₂, t₃⟩, command, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => breaks
  | Ok u =>
  cases same branch
  dsimp only at run
  obtain ⟨cs, commanded, told₃, took₃⟩ := commanded_all leads len₁ command
  obtain ⟨rs, taken, all, told₄, took₄⟩ := taken_all leads run
  exact ⟨rs₀, s₀, css, rss, s₁, cs, s₂, rs, taken₀, all₀, leading, commanded, taken, all, by rw [told₄, told₃, told₂, told₁], by rw [took₄, took₃, took₂, took₁]⟩

end ThreadCode
