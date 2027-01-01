import Proof.Round.Threads.Frames

/-! # The life of a worker

`work` as a sequence of rounds (`Life`): before each command the worker merges the batches of the round before, as many as the command says, then it runs the
round. A batch that comes one round early waits, and the worker merges it after its own round, so it is among the batches before the next command. Nothing
is said here about LPs or events. -/

namespace ThreadCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof LocalProof RoundProof RoundCode
open DispatchProof.Completion (bound same)

variable {H M A T : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S PORTS : Bool} {w w' : cpu.rounds.Worker H M} {t t' : T}
  {L : cpu.rounds.WorkerLinks T} {out : T → List (Usize × cpu.rounds.Batch)} {said : T → List cpu.rounds.RoundReply} {heard : T → List cpu.rounds.Inbound}

/-- The commands and the batches among the messages. -/
def orders (l : List cpu.rounds.Inbound) : List cpu.rounds.Command := l.filterMap fun | .Command c => some c | .Batch _ => none
def loads (l : List cpu.rounds.Inbound) : List cpu.rounds.Batch := l.filterMap fun | .Batch b => some b | .Command _ => none

/-- The number of batches that a command waits for. -/
def amount : cpu.rounds.Command → U64
  | .Run _ n => n
  | .Finish n => n

section
variable (c p HPCC S PORTS L out said)

/-- **The worker merges these batches**, all of the round before its own. In between it may take a command, and batches that wait. -/
inductive Merging : cpu.rounds.Worker H M → List cpu.rounds.Batch → cpu.rounds.Worker H M → Prop
  | done (w : cpu.rounds.Worker H M) : Merging w [] w
  | aside {w w' : cpu.rounds.Worker H M} {bs} (command early) (rest : Merging { w with command := command, early := early } bs w') : Merging w bs w'
  | batch {w w₁ w' : cpu.rounds.Worker H M} {b bs} {past : U64} {t t₁ : T} (before : b.round.val + 1 = w.round.val)
      (run : cpu.rounds.merge_batch HPCC S PORTS c.store.heap c.store.map c.search.ops L w b past p t = ok (.Ok (), w₁, t₁)) (rest : Merging w₁ bs w') : Merging w (b :: bs) w'

/-- **The life of a worker** from the state `w`: the commands, the batches that it merges before each command, the batches that it sends in each round, and its
    replies. -/
inductive Life : cpu.rounds.Worker H M → List cpu.rounds.Command → List (List cpu.rounds.Batch) → List (List (Usize × cpu.rounds.Batch)) →
    List cpu.rounds.RoundReply → cpu.rounds.Worker H M → Prop
  | finish {w last : cpu.rounds.Worker H M} {bs a} (merge : Merging c p HPCC S PORTS L w bs last) (all : last.merged = a) : Life w [.Finish a] [bs] [] [] last
  | round {w w₁ w₂ last : cpu.rounds.Worker H M} {bs h a os r cs ms oss rs} {t t₁ : T} (merge : Merging c p HPCC S PORTS L w bs w₁) (all : w₁.merged = a)
      (run : cpu.rounds.run_round HPCC S PORTS c.store.heap c.store.map c.search.ops L w₁ h p t = ok (.Ok (), w₂, t₁)) (sent : out t₁ = out t ++ os) (told : said t₁ = said t ++ [r])
      (rest : Life w₂ cs ms oss rs last) : Life w (.Run h a :: cs) (bs :: ms) (os :: oss) (r :: rs) last
end

theorem Merging.trans {w₁ w₂ w₃ : cpu.rounds.Worker H M} {bs cs} (a : Merging c p HPCC S PORTS L w₁ bs w₂) (b : Merging c p HPCC S PORTS L w₂ cs w₃) : Merging c p HPCC S PORTS L w₁ (bs ++ cs) w₃ := by
  induction a with
  | done => exact b
  | aside command early _ ih => exact .aside command early (ih b)
  | batch before run _ ih => exact .batch before run (ih b)

/-- A life starts with merges. -/
theorem Life.before {w w₁ last : cpu.rounds.Worker H M} {bs cs ms oss rs} (merge : Merging c p HPCC S PORTS L w bs w₁) (life : Life c p HPCC S PORTS L out said w₁ cs ms oss rs last) :
    ∃ b rest, ms = b :: rest ∧ Life c p HPCC S PORTS L out said w cs ((bs ++ b) :: rest) oss rs last := by
  cases life with
  | finish merge' all => exact ⟨_, _, rfl, .finish (merge.trans merge') all⟩
  | round merge' all run sent told rest => exact ⟨_, _, rfl, .round (merge.trans merge') all run sent told rest⟩

/-- What a sequence of merges leaves. -/
theorem Merging.counts (links : Links L out said) {bs} (merging : Merging c p HPCC S PORTS L w bs w') :
    w'.worker = w.worker ∧ w'.round = w.round ∧ w'.merged.val = w.merged.val + bs.length ∧ ∀ b ∈ bs, b.round.val + 1 = w.round.val := by
  induction merging with
  | done => exact ⟨rfl, rfl, rfl, by simp⟩
  | aside _ _ _ ih => exact ih
  | batch before run _ ih =>
    obtain ⟨one, _⟩ := merge_counts links run
    obtain ⟨a, b, c, d⟩ := ih
    refine ⟨a.trans one.worker, b.trans one.round, by rw [c, one.merged, List.length_cons]; omega, fun e mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact before
    · rw [← one.round]; exact d e mem

/-! ## The loop -/

/-- `ready` returns the command if all its batches are merged. -/
theorem ready_is {o : Option cpu.rounds.Command} {n : U64} {a} (run : cpu.rounds.ready o n = ok (.Ok (some a))) : o = some a ∧ n = amount a := by
  unfold cpu.rounds.ready at run
  cases o with
  | none => cases same run
  | some b =>
    dsimp only at run
    obtain ⟨m, is, run⟩ := bound run
    have is : m = amount b := by cases b <;> exact (same is).symm
    split at run
    · cases same run
    · split at run
      · next eq => cases same run; exact ⟨rfl, eq.trans is⟩
      · cases same run

/-- `merge_early` merges all batches that wait, from the last to the first. -/
theorem merged_early (hears : Hears L out said heard) {past : U64} : ∀ {l : List cpu.rounds.Batch} {w : cpu.rounds.Worker H M} {t : T}, w.early.val = l →
    (∀ b ∈ l, b.round.val + 1 = w.round.val) → cpu.rounds.merge_early_loop HPCC S PORTS c.store.heap c.store.map c.search.ops L w past p t = ok (.Ok (), w', t') →
    Merging c p HPCC S PORTS L w l.reverse w' ∧ w'.early.val = [] ∧ w'.command = w.command ∧ out t' = out t ∧ said t' = said t ∧ heard t' = heard t := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro w t is _ run
    rw [cpu.rounds.merge_early_loop.eq_def] at run
    obtain ⟨⟨o, v⟩, pop, run⟩ := bound run
    cases o with
    | some b => rw [popped pop] at is; simp at is
    | none => cases same run; exact ⟨.aside w.command v (.done _), (popped_none pop).2, rfl, rfl, rfl, rfl⟩
  | append_singleton l b ih =>
    intro w t is number run
    rw [cpu.rounds.merge_early_loop.eq_def] at run
    obtain ⟨⟨o, v⟩, pop, run⟩ := bound run
    cases o with
    | none => rw [(popped_none pop).1] at is; simp at is
    | some b' =>
    have split := popped pop
    rw [is] at split
    obtain ⟨rfl, eq⟩ := List.append_inj' split rfl
    cases eq
    obtain ⟨⟨r, w₁, t₁⟩, merge, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => fails
    | Ok u =>
    cases same branch
    obtain ⟨one, out₁, said₁⟩ := merge_counts hears.toLinks merge
    have heard₁ := merge_quiet hears merge
    obtain ⟨merging, nil, command, out₂, said₂, heard₂⟩ := ih (w := w₁) (congrArg _ one.early) (fun e mem => by rw [one.round]; exact number e (List.mem_append_left _ mem)) run
    rw [List.reverse_append]
    exact ⟨.aside w.command v (.batch (number b (by simp)) merge merging), nil, command.trans one.command, out₂.trans out₁, said₂.trans said₁, heard₂.trans heard₁⟩

section
open Lean.Order

/-- What the loop of a worker says if it returns `Ok`, from the state `w`. The batches `left` came and were not merged. -/
def Lived (c : Containers H M A) (p : cpu.StaticPlacement) (HPCC S PORTS : Bool) (L : cpu.rounds.WorkerLinks T) (out : T → List (Usize × cpu.rounds.Batch))
    (said : T → List cpu.rounds.RoundReply) (heard : T → List cpu.rounds.Inbound) (w : cpu.rounds.Worker H M) (t : T)
    (v : core.result.Result Unit scalar.ExecutionError × cpu.rounds.Worker H M × T) : Prop :=
  v.1 = .Ok () → (∀ b ∈ w.early.val, b.round = w.round) →
    ∃ cs ms oss rs left, Life c p HPCC S PORTS L out said w (w.command.toList ++ cs) ms oss rs v.2.1 ∧
      orders (heard v.2.2) = orders (heard t) ++ cs ∧ (∃ more, loads (heard v.2.2) = loads (heard t) ++ more ∧ (w.early.val ++ more).Perm (ms.flatten ++ left)) ∧
      out v.2.2 = out t ++ oss.flatten ∧ said v.2.2 = said t ++ rs

/-- **`work` is the life of a worker.** -/
theorem lived (hears : Hears L out said heard) : ∀ (w : cpu.rounds.Worker H M) (t : T),
    Says (Lived c p HPCC S PORTS L out said heard w t) (cpu.rounds.work_loop HPCC S PORTS c.store.heap c.store.map c.search.ops L w p t) := by
  refine cpu.rounds.work_loop.fixpoint_induct HPCC S PORTS c.store.heap c.store.map c.search.ops L p
    (fun loop => ∀ (w : cpu.rounds.Worker H M) (t : T), Says (Lived c p HPCC S PORTS L out said heard w t) (loop w t)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_apply (fun _ => Says _) _ (limits _) | apply admissible_pi; intro)
  · intro loop ih w t v run fine wait
    obtain ⟨r, ready, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases fine
    | Ok o =>
    cases same branch
    cases o with
    | none =>
      -- the worker waits for a message
      dsimp only at run
      obtain ⟨⟨o, t₁⟩, next, run⟩ := bound run
      cases o with
      | none => cases same run; cases fine
      | some message =>
      obtain ⟨heard₁, out₁, said₁⟩ := hears.next next
      obtain ⟨⟨r, w₂, t₂⟩, take, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases fine
      | Ok u =>
      cases same branch
      dsimp only at run
      have ih := ih w₂ t₂ v run fine
      unfold cpu.rounds.take at take
      cases message with
      | Command a =>
        dsimp only at take
        split at take
        swap
        · cases same take
        next none' =>
        cases same take
        have none' : w.command = none := by cases h : w.command <;> simp_all
        obtain ⟨cs, ms, oss, rs, left, life, order, ⟨more, load, perm⟩, sent, told⟩ := ih wait
        obtain ⟨b, rest, rfl, begun⟩ := Life.before (w := w) (.aside (some a) w.early (.done _)) life
        refine ⟨a :: cs, _, oss, rs, left, by rw [none']; exact begun, ?_, ⟨more, ?_, perm⟩, by rw [sent, out₁], by rw [told, said₁]⟩
        · rw [order, heard₁]; simp [orders]
        · rw [load, heard₁]; simp [loads]
      | Batch b =>
        dsimp only at take
        have push {v'} (put : alloc.vec.Vec.push w.early b = ok v') (now : b.round = w.round)
            (take : (ok (.Ok (), { w with early := v' }, t₁) : Result (core.result.Result Unit scalar.ExecutionError × cpu.rounds.Worker H M × T)) = ok (.Ok u, w₂, t₂)) :
            ∃ cs ms oss rs left, Life c p HPCC S PORTS L out said w (w.command.toList ++ cs) ms oss rs v.2.1 ∧
              orders (heard v.2.2) = orders (heard t) ++ cs ∧ (∃ more, loads (heard v.2.2) = loads (heard t) ++ more ∧ (w.early.val ++ more).Perm (ms.flatten ++ left)) ∧
              out v.2.2 = out t ++ oss.flatten ∧ said v.2.2 = said t ++ rs := by
          cases same take
          have put := push_is put
          obtain ⟨cs, ms, oss, rs, left, life, order, ⟨more, load, perm⟩, sent, told⟩ := ih (by
            intro e mem
            change e ∈ v'.val at mem
            rw [put] at mem
            rcases List.mem_append.mp mem with mem | mem
            · exact wait e mem
            · cases List.mem_singleton.mp mem; exact now)
          obtain ⟨b', rest, rfl, begun⟩ := Life.before (w := w) (.aside w.command v' (.done _)) life
          refine ⟨cs, _, oss, rs, left, begun, ?_, ⟨b :: more, ?_, ?_⟩, by rw [sent, out₁], by rw [told, said₁]⟩
          · rw [order, heard₁]; simp [orders]
          · rw [load, heard₁]; simp [loads]
          · change (v'.val ++ more).Perm _ at perm
            rw [put, List.append_assoc] at perm; exact perm
        cases was : w.past_ns with
        | none =>
          simp only [was] at take
          split at take
          · next now => obtain ⟨v', put, take⟩ := bound take; rw [← was] at take; exact push put now take
          · cases same take
        | some past =>
          simp only [was] at take
          obtain ⟨i, inc, take⟩ := bound take
          have more' : i.val = b.round.val + 1 := by
            have := UScalar.add_equiv b.round 1#u64
            rw [inc] at this; simpa using this.2.1
          split at take
          · next now =>
            obtain ⟨one, out₂, said₂⟩ := merge_counts hears.toLinks take
            have heard₂ := merge_quiet hears take
            obtain ⟨cs, ms, oss, rs, left, life, order, ⟨more, load, perm⟩, sent, told⟩ := ih (by rw [one.early, one.round]; exact wait)
            obtain ⟨b', rest, rfl, begun⟩ := Life.before (w := w) (.batch (by rw [← more', now]) take (.done _)) life
            refine ⟨cs, _, oss, rs, left, by rw [← one.command]; exact begun, ?_, ⟨b :: more, ?_, ?_⟩, by rw [sent, out₂, out₁], by rw [told, said₂, said₁]⟩
            · rw [order, heard₂, heard₁]; simp [orders]
            · rw [load, heard₂, heard₁]; simp [loads]
            · rw [one.early] at perm
              exact List.perm_middle.trans (perm.cons b)
          · split at take
            · next now => obtain ⟨v', put, take⟩ := bound take; rw [← was] at take; exact push put now take
            · cases same take
    | some a =>
      obtain ⟨has, all⟩ := ready_is ready
      cases a with
      | Finish n =>
        cases same run
        refine ⟨[], [[]], [], [], w.early.val, by rw [has]; exact .finish (.done _) all, by simp, ⟨[], by simp, by simp⟩, by simp, by simp⟩
      | Run h n =>
        dsimp only at run
        obtain ⟨⟨r, w₁, t₁⟩, round, run⟩ := bound run
        obtain ⟨cf, branch, run⟩ := bound run
        cases r with
        | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases fine
        | Ok u =>
        cases same branch
        dsimp only at run
        obtain ⟨⟨r, w₂, t₂⟩, early, run⟩ := bound run
        obtain ⟨cf, branch, run⟩ := bound run
        cases r with
        | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases fine
        | Ok u =>
        cases same branch
        dsimp only at run
        obtain ⟨os, r, turned, out₁, said₁⟩ := round_turned hears.toLinks round
        have heard₁ := round_quiet hears round
        obtain ⟨merging, nil, command, out₂, said₂, heard₂⟩ := merged_early hears (l := w.early.val) (congrArg _ turned.early)
          (fun b mem => by rw [wait b mem, turned.round]) early
        obtain ⟨cs, ms, oss, rs, left, life, order, ⟨more, load, perm⟩, sent, told⟩ := ih w₂ t₂ v run fine (by rw [nil]; simp)
        rw [command, turned.command] at life
        obtain ⟨b, rest, rfl, begun⟩ := Life.before (w := w₁) merging life
        refine ⟨cs, _, os :: oss, r :: rs, left, by rw [has]; exact .round (.done _) all round out₁ said₁ begun, ?_, ⟨more, ?_, ?_⟩, ?_, ?_⟩
        · rw [order, heard₂, heard₁]
        · rw [load, heard₂, heard₁]
        · rw [nil, List.nil_append] at perm
          simp only [List.flatten_cons, List.nil_append, List.append_assoc] at perm ⊢
          exact (List.reverse_perm _).symm.append perm
        · rw [sent, out₂, out₁]; simp
        · rw [told, said₂, said₁]; simp
end

end ThreadCode
