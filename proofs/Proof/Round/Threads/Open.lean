import Proof.Round.Threads.Whole

/-! # The start of the threads, and the theorem

`open_worker` puts the LPs of a worker in place: its index has the least pending time of each. Then `Threads`, the statement of
[Histories.lean](Histories.lean), is a theorem. -/

namespace ThreadCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof RoundCode
open DispatchProof.Completion (bound same)
open HorizonProof (Valid slots)

variable {H M A T U : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S : Bool} {pin : Node → Nat → Prop} {x : Node → Seat}

/-! ## A worker opens -/

theorem empty_loop {n : Usize} : ∀ {v v' : alloc.vec.Vec cpu.rounds.Batch}, cpu.rounds.empty_batches_loop n v = ok v' →
    (∀ b ∈ v.val, b.envelopes.val = [] ∧ sprayed b = [] ∧ telemetry b = [] ∧ RoundProof.options b = []) →
    ∀ b ∈ v'.val, b.envelopes.val = [] ∧ sprayed b = [] ∧ telemetry b = [] ∧ RoundProof.options b = [] := by
  intro v
  generalize size : n.val - v.val.length = k
  induction k generalizing v with
  | zero =>
    intro v' run all
    rw [cpu.rounds.empty_batches_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (by simp; omega)] at run
    cases same run; exact all
  | succ k ih =>
    intro v' run all
    rw [cpu.rounds.empty_batches_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp; omega)] at run
    obtain ⟨b, empty, run⟩ := bound run
    obtain ⟨v₁, push, run⟩ := bound run
    have is := push_is push
    refine ih (by rw [is, List.length_append, List.length_singleton]; omega) run fun e mem => ?_
    rw [is] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact all e mem
    · rw [List.mem_singleton.mp mem]
      cases same empty
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- `fill_index` writes the least time of each LP into the index. -/
theorem fill_loop : ∀ {w w' : cpu.rounds.Worker H M} {slot : Usize}, cpu.rounds.fill_index_loop c.store.heap c.store.map c.search.ops w slot = ok (.Ok (), w') →
    Valid w.index → (∀ lp ∈ w.lps.val, Lists c lp.futures (x lp.node).events) →
    Valid w'.index ∧ slots w'.index = slots w.index ∧ (∀ s, s < slot.val → least w'.index s = least w.index s) ∧
      (∀ s lp, slot.val ≤ s → w.lps.val[s]? = some lp → least w'.index s = (x lp.node).events.head?.map (·.key.timeNs)) ∧
      w' = { w with index := w'.index, counters := w'.counters } := by
  intro w w' slot
  generalize size : w.lps.val.length - slot.val = k
  induction k generalizing w slot with
  | zero =>
    intro run valid _
    rw [cpu.rounds.fill_index_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (by simp; omega)] at run
    cases same run
    exact ⟨valid, rfl, fun _ _ => rfl, fun s lp le at' => by have := (List.getElem?_eq_some_iff.mp at').1; omega, rfl⟩
  | succ k ih =>
    intro run valid lists
    rw [cpu.rounds.fill_index_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp; omega)] at run
    obtain ⟨⟨r, w₁⟩, enter, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok u =>
    cases same branch
    obtain ⟨next, step, run⟩ := bound run
    have step := step_is step
    obtain ⟨lp, read, enter⟩ := bound enter
    have here := read_is read
    obtain ⟨key, peek, enter⟩ := bound enter
    obtain ⟨⟨r, index, probes⟩, update, enter⟩ := bound enter
    cases same enter
    obtain ⟨valid₁, size₁, is⟩ := updated valid update
    obtain ⟨key', peek', head⟩ := peeks (lists_iff.mp (lists lp (List.mem_of_getElem? here)))
    cases same (peek.symm.trans peek')
    have head : key.map (·.time_ns.val) = (x lp.node).events.head?.map (·.key.timeNs) := by
      have := congrArg (Option.map (·.timeNs)) head
      simp only [Option.map_map] at this
      exact this
    obtain ⟨valid', size', before, after, eq⟩ := ih (w := { w with index := index, counters := { w.counters with probes := probes } }) (slot := next) (by dsimp only; omega) run valid₁ lists
    refine ⟨valid', size'.trans size₁, fun s less => ?_, fun s lq le at' => ?_, by rw [eq]⟩
    · rw [before s (by omega), is, ite_eq_right (by omega)]
    · by_cases eq : s = slot.val
      · subst eq
        rw [here] at at'; cases at'
        rw [before _ (by omega), is, ite_eq_left rfl]; exact head
      · exact after s lq (by omega) at'

/-- **A worker that opened has its LPs.** -/
theorem begins {w n : Usize} {lps : alloc.vec.Vec (cpu.CpuLp H M)} {opened : cpu.rounds.Worker H M} (placed : Placed c p w lps x pin)
    (run : cpu.rounds.open_worker c.store.heap c.store.map c.search.ops w n lps = ok (.Ok opened)) :
    Holds c p opened x pin ∧ opened.worker = w ∧ opened.lps = lps ∧ opened.round = 0#u64 ∧ opened.merged = 0#u64 ∧ opened.command = none ∧ opened.early.val = [] := by
  obtain ⟨index, new, run⟩ := bound run
  obtain ⟨v, empty, run⟩ := bound run
  obtain ⟨counters, _, run⟩ := bound run
  obtain ⟨⟨r, w'⟩, fill, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, no⟩ := broke run; cases no
  | Ok u =>
  cases same branch
  cases same run
  obtain ⟨index', new', valid, size, _⟩ := HorizonProof.new_refines (alloc.vec.Vec.len lps)
  cases same (new.symm.trans new')
  have empty := empty_loop empty (by intro b mem; cases mem)
  obtain ⟨valid', size', _, after, eq⟩ := fill_loop (c := c) (x := x) fill valid fun lp mem => by
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
    have less := (List.getElem?_eq_some_iff.mp at').1
    have small := lps.property
    exact (placed (Usize.ofNatCore i (by scalar_tac)) lp (by simpa using at')).2.2.1
  rw [eq]
  refine ⟨⟨fun s lp at' => ?_, ⟨valid', ?_⟩, ⟨rfl, rfl, rfl⟩, fun b mem => ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨own, state, lists, pins⟩ := placed s lp at'
    exact ⟨own, state, lists, pins, after s.val lp (Nat.zero_le _) at'⟩
  · rw [size', size]; simp
  · rcases List.mem_append.mp mem with mem | mem
    · exact empty b mem
    · cases mem

/-! ## The coordinator -/

variable {J : Type} {delay : Option U64} {stop : U128}

/-- Each round has one reply of each worker. -/
theorem Taken.group {s s' : cpu.rounds.Coordinator J} {rs} (taken : Taken s rs s') {n : Nat} (len : s.replied.val.length = n) (full : rs.length = n) :
    rs.length = n ∧ (rs.map who).Nodup ∧ ∀ r ∈ rs, who r < n :=
  ⟨full, taken.once, fun r mem => len ▸ (List.getElem?_eq_some_iff.mp (taken.fresh r mem)).1⟩

theorem Leading.groups {s s' : cpu.rounds.Coordinator J} {css rss} (leading : Leading delay stop s css rss s') {n : Nat} (len : s.replied.val.length = n) :
    s'.replied.val.length = n ∧ (∀ G ∈ rss, G.length = n ∧ (G.map who).Nodup ∧ ∀ r ∈ G, who r < n) ∧ s'.lps.val = s.lps.val ++ rss.flatten.flatMap brings := by
  induction leading with
  | over => exact ⟨len, by simp, by simp⟩
  | round _ sent got full kept _ ih =>
    have len₁ : List.length _ = n := (congrArg List.length sent.replied).trans (by simpa using len)
    obtain ⟨one, two, three⟩ := ih (by rw [kept.2.2.1, got.size.2.2]; exact len₁)
    refine ⟨one, fun G mem => ?_, by rw [three, kept.2.2.2, got.lps, sent.rest.2.1]; simp⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact got.group len₁ (full.trans len)
    · exact two G mem

/-! ## The theorem -/

/-- **The threads make rounds.** -/
theorem threads : Threads (T := T) (U := U) c p HPCC S := by
  classical
  intro L out said heard C told took n PORTS lps all x pin delay stop h k ends last push hears leads fits placed split suited selected runs ⟨start, u, u', least₀, batches₀, replied₀, _, lps₀, told₀, took₀, run, isK⟩ delivered
  have links := hears.toLinks
  -- A worker with an LP has the specialization of the common image.
  unfold Worker.Thread at runs
  choose B running using runs
  have mode (v : Fin n.val) (active : (lps v).val ≠ []) : B v = PORTS := by
    obtain ⟨_, _, _, _, _, shared, _⟩ := running v
    cases row : (lps v).val with
    | nil => exact absurd row active
    | cons lp rest =>
      have at' : (lps v).val[(0#usize).val]? = some lp := by rw [row]; rfl
      have mem := List.mem_of_getElem? at'
      have listed : lp.node ∈ all := split.mem_iff.mpr (List.mem_flatMap.mpr ⟨v, List.mem_finRange _, List.mem_map_of_mem mem⟩)
      have choice := selected lp.node listed
      rw [(placed v _ _ at').2.1] at choice
      exact same ((shared lp mem).symm.trans choice)
  -- the workers
  have each (v : Fin n.val) : ∃ W : cpu.rounds.Worker H M, ∃ (least : Option U64) (f : cpu.rounds.Report (cpu.CpuLp H M)) (cs : List cpu.rounds.Command) (ms : List (List cpu.rounds.Batch)) (oss : List (List (Usize × cpu.rounds.Batch)))
      (rs : List cpu.rounds.RoundReply) (left : List cpu.rounds.Batch), Holds c p W x pin ∧ W.worker = number v ∧ W.lps = lps v ∧ W.round = 0#u64 ∧ W.merged = 0#u64 ∧
      Soonest least (fun t => ∃ k ∈ nodes W, ∃ e ∈ (x k).events, e.key.timeNs = t) ∧ f.worker = number v ∧ f.lps = (ends v).lps ∧
      Life c p HPCC S (B v) L out said W cs ms oss rs (ends v) ∧ (h v).commands = cs ∧ (h v).batches.Perm (ms.flatten ++ left) ∧ (h v).out = oss.flatten ∧
      (h v).posted = post (number v, least) rs f := by
    obtain ⟨opened, ready, least, t, t', _, opens, pending, out₀, said₀, heard₀, work, is⟩ := running v
    obtain ⟨holds, worker, isLps, round, merged, command, early⟩ := begins (placed v) opens
    obtain ⟨isLeast, isReady⟩ := pending_is pending
    have first := (holds_iff.mp holds).1.first
    rw [← isLeast] at first
    obtain ⟨cs, ms, oss, rs, left, life, order, ⟨more, load, perm⟩, sent, told'⟩ := lived (c := c) (p := p) (HPCC := HPCC) (S := S) hears _ t _ work rfl (by
      rw [isReady]; intro b mem; rw [show ({ opened with counters := ready.counters } : cpu.rounds.Worker H M).early.val = [] from early] at mem; cases mem)
    rw [isReady] at life perm
    dsimp only at life perm order load sent told'
    rw [show opened.command.toList ++ cs = cs by rw [command]; rfl] at life
    rw [early] at perm
    rw [heard₀] at order load
    rw [out₀] at sent
    rw [said₀] at told'
    refine ⟨{ opened with counters := { ready.counters with probes := 0#u64 } }, least, ⟨number v, (ends v).lps, { (ends v).counters with envelopes := (ends v).outgoing.envelopes }⟩,
      cs, ms, oss, rs, left, ⟨holds.lps, holds.index, holds.buffers, holds.outgoing⟩, worker, isLps, round, merged, first, rfl, rfl, life, ?_, ?_, ?_, ?_⟩
    · rw [is]; exact order
    · rw [is]
      change (loads (heard t')).Perm _
      rw [load]; exact perm
    · rw [is]; exact sent
    · rw [is, told']; rfl
  choose W least f cs ms oss rs left holds workers isLps round fresh first isF isFL lives isCs loads' outs posts using each
  have numbers (v : Fin n.val) := (lives v).numbers links
  -- the coordinator
  obtain ⟨rs₀, s₀, css, rss, s₁, ds, s₂, rsₑ, taken₀, full₀, leading, finish, takenₑ, fullₑ, isTold, isTook⟩ := led leads (by rw [batches₀, replied₀]; simp) run
  rw [told₀, List.nil_append] at isTold
  rw [took₀, List.nil_append] at isTook
  have size₀ : s₀.least_ns.val.length = n.val ∧ s₀.batches.val.length = n.val ∧ s₀.replied.val.length = n.val := by
    rw [taken₀.size.1, taken₀.size.2.1, taken₀.size.2.2, least₀, batches₀, replied₀]; simp
  have startSize : start.replied.val.length = n.val := by rw [replied₀]; simp
  obtain ⟨size₁, groups, lps₁⟩ := leading.groups size₀.2.2
  have size₂ : s₂.replied.val.length = n.val := by rw [finish.replied]; simpa using size₁
  -- the commands
  have commands (v : Fin n.val) : cs v = ordersFor v.val (css.flatten ++ ds) ∧ (rs v).length = rss.length := by
    obtain ⟨_, _, runs', a, is, count, no⟩ := leading.commands finish (by rw [size₀.2.1, size₀.2.2]) (i := v.val) (by rw [size₀.2.2]; exact v.isLt)
    obtain ⟨runs, b, is', _⟩ := (numbers v).ends
    have part := delivered.commands v
    rw [isCs v, isK, isTold] at part
    have eq : cs v = ordersFor v.val (css.flatten ++ ds) := whole_prefix part is' is no
    refine ⟨eq, ?_⟩
    have one := (numbers v).sizes
    rw [eq] at one
    have two := congrArg List.length is
    simp only [List.length_append, List.length_singleton, count] at two
    omega
  -- the replies
  have arrived : Arrived (fun v => post (number v, least v) (rs v) (f v)) (rs₀ ++ rss.flatten ++ rsₑ) := by
    have := delivered.replies
    rw [isK, isTook] at this
    simpa only [posts] using this
  obtain ⟨readies, finals, replies⟩ := replies_match (ready := fun v => (number v, least v)) (fun v => ⟨by simp [number], by rw [isF v]; simp [number], fun r mem => by
      rw [(numbers v).replies r mem, workers v]; simp [number]⟩) arrived (fun G mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact taken₀.group startSize (full₀.trans startSize)
    · rcases List.mem_append.mp mem with mem | mem
      · exact groups G mem
      · rw [List.mem_singleton.mp mem]; exact takenₑ.group size₂ (fullₑ.trans size₂)) fun v => (commands v).2
  have perm : all.Perm ((List.finRange n.val).flatMap fun v => nodes (W v)) := by
    have eq (v : Fin n.val) : nodes (W v) = (lps v).val.map (·.node) := by unfold nodes; rw [isLps v]
    simpa only [eq] using split
  -- the start
  have minima (t : U64) : some t ∈ s₀.least_ns.val ↔ ∃ v, least v = some t := by
    rw [taken₀.minima full₀ (by rw [least₀, replied₀]; simp) fun r mem => ?_]
    · constructor
      · rintro ⟨r, mem, is⟩
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp (readies.mem_iff.mp mem)
        exact ⟨v, Option.some.inj is⟩
      · rintro ⟨v, is⟩
        exact ⟨_, readies.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange v)), congrArg some is⟩
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp (readies.mem_iff.mp mem)
      exact ⟨_, rfl⟩
  have between : Between c p HPCC S PORTS L out said B all pin ends s₀ (css.flatten ++ ds) rss W x (fun _ => []) [] ms oss rs := by
    refine ⟨size₀, holds, suited, selected, fun v active => mode v (by simpa [nodes, isLps] using active), fresh, workers, perm, fun v => (commands v).1 ▸ lives v, fun v a here m _ len => ?_, by simp, replies, fun v j m here => ?_, ?_, ?_, by simp⟩
    · obtain ⟨b, here', sum⟩ := taken₀.batches v.val 0#u64 (by rw [batches₀, List.getElem?_replicate, ite_eq_left v.isLt])
      rw [here'] at here
      cases here
      rw [readies.countP_eq, List.countP_eq_zero.mpr (by simp only [List.mem_map]; rintro _ ⟨v, _, rfl⟩ yes; simp only [decide_eq_true_eq] at yes; exact yes)] at sum
      have : m = [] := List.eq_nil_of_length_eq_zero (by rw [len, sum]; rfl)
      subst this
      exact ⟨[], .nil, .refl _⟩
    · refine batches_match (w := v.val) (c := 0) (oss := oss) (ms := ms v) (got := (h v).batches) (left := left v) ?_ (loads' v) (fun j m at' b mem => ?_) (fun u j os at' b mem => ?_) here
      · have := delivered.batches v
        simp only [outs] at this
        exact this
      · have := (numbers v).merged j m at' b mem
        rw [round v] at this; exact this
      · have := (numbers u).sent j os at' b mem
        rw [round u] at this; exact this
    · intro t mem
      obtain ⟨v, is⟩ := (minima t).mp mem
      have := first v
      rw [is] at this
      obtain ⟨⟨k, inside, e, here, eq⟩, _⟩ := this
      exact .inl ⟨k, perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, inside⟩), e, here, eq⟩
    · intro k mem e here
      obtain ⟨v, _, inside⟩ := List.mem_flatMap.mp (perm.mem_iff.mp mem)
      have := first v
      cases is : least v with
      | none => rw [is] at this; exact absurd ⟨k, inside, e, here, rfl⟩ (this _)
      | some t => rw [is] at this; exact ⟨t, (minima t).mpr ⟨v, is⟩, this.2 _ ⟨k, inside, e, here, rfl⟩⟩
  obtain ⟨z, z', merged, rounds, final, deals⟩ := all_rounds push links fits leading finish between
  rw [Merged.nil merged] at rounds
  suffices got : last.lps.val.Perm ((List.finRange n.val).flatMap fun w => (ends w).lps.val) by
    refine ⟨z', rounds, final, got, (got.map _).trans (.trans (.of_eq ?_) deals.symm)⟩
    rw [List.map_flatMap]; rfl
  -- the LPs
  have none₀ : rs₀.flatMap brings = [] := List.flatMap_eq_nil_iff.mpr fun r mem => by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp (readies.mem_iff.mp mem); rfl
  have none₁ : rss.flatten.flatMap brings = [] := List.flatMap_eq_nil_iff.mpr fun r mem => by
    obtain ⟨G, inside, mem⟩ := List.mem_flatten.mp mem
    obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨q, _, perm⟩ := replies j G at'
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp mem); rfl
  rw [takenₑ.lps, finish.rest.2.1, lps₁, none₁, taken₀.lps, none₀, lps₀, List.append_nil, List.append_nil, List.nil_append]
  have := finals.flatMap_right brings
  rw [List.flatMap_map] at this
  refine this.trans (List.Perm.of_eq (List.flatMap_congr fun v _ => ?_))
  change (f v).lps.val = _
  rw [isFL v]

end ThreadCode
