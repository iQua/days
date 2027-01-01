import Proof.Round.Code.Rounds

/-! # `run_round` is a round

`run_round` opens the batches, runs all LPs up to the horizon, sends the batches and replies. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Completion (bound same)

variable {H M A T : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S PORTS : Bool} {w w' : cpu.rounds.Worker H M} {x : Node → Seat} {pin : Node → Nat → Prop}

theorem to_iff {i : Usize} {f : Mail} : To p i.val f ↔ Belongs p f.event.target i := by
  constructor
  · rintro ⟨o, t, run, is⟩
    cases UScalar.eq_of_val_eq is; exact ⟨t, run⟩
  · rintro ⟨t, run⟩; exact ⟨i, t, run, rfl⟩

/-- A batch without envelopes carries nothing. -/
theorem carries_nil {b : cpu.rounds.Batch} {fs : List Mail} (h : Carries b fs) (nil : b.envelopes.val = []) :
    fs = [] ∧ sprayed b = [] ∧ telemetry b = [] ∧ RoundProof.options b = [] := by
  obtain ⟨one, two, three, four⟩ := h
  rw [nil] at one
  cases List.map_eq_nil_iff.mp one.symm
  exact ⟨rfl, three.eq_nil, two.1.eq_nil, four.eq_nil⟩

/-- Empty batches hold no message. -/
theorem Filled.nil {o : cpu.rounds.Outgoing} (clear : Clear o) (least : o.least_ns = none) : Filled p o [] where
  carries i b at' := by
    obtain ⟨env, choices, records, blocks⟩ := clear b (List.mem_append_left _ (List.mem_of_getElem? at'))
    simp [Carries, env, choices, records, blocks]
  inside f mem := by cases mem
  least := by rw [least]; rintro t ⟨f, mem, _⟩; cases mem
  spare b mem := clear b (List.mem_append_right _ mem)

/-- The first entry of the index is what `least_pending` returns. -/
theorem pending_is {o : Option U64} (run : cpu.rounds.least_pending c.store.heap c.store.map c.search.ops w = ok (o, w')) :
    o = w.index.heap.val.head?.map (·.time_ns) ∧ w' = { w with counters := w'.counters } := by
  obtain ⟨⟨first, index, pops, probes⟩, peek, run⟩ := bound run
  obtain ⟨probes', peek'⟩ := HorizonProof.peek (x := w.index) w.counters.pops w.counters.probes
  cases same (peek.symm.trans peek')
  simp only [uncurry] at run
  cases head : w.index.heap.val.head? with
  | none => rw [head] at run; cases same run; exact ⟨rfl, rfl⟩
  | some f => rw [head] at run; cases same run; exact ⟨rfl, rfl⟩

/-- **`run_round` is a round.** -/
theorem run_round : RunRound (T := T) c p HPCC S PORTS := by
  intro L out said w w' x pin horizon t t' push links holds suited run
  obtain ⟨X, buffers, clear⟩ := holds_iff.mp holds
  obtain ⟨first, _, run⟩ := bound run
  obtain ⟨t₁, start, run⟩ := bound run
  obtain ⟨⟨began, t₂⟩, now, run⟩ := bound run
  dsimp only at run
  obtain ⟨o₁, op, run⟩ := bound run
  obtain ⟨out₁, said₁⟩ := links.started start
  obtain ⟨out₂, said₂⟩ := links.now now
  obtain ⟨len₁, zero, clear₁⟩ := opened op fun b => b.envelopes.val = [] ∧ sprayed b = [] ∧ telemetry b = [] ∧ RoundProof.options b = []
  obtain ⟨⟨r, w₁, t₃⟩, all, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok u =>
  cases same branch
  obtain ⟨z, fs, hs, turns, Z, empty, F, perm, ran, out₃, said₃⟩ :=
    ran_processes push links { w with outgoing := o₁ } t₂ _ all x [] rfl ⟨X.lps, X.index⟩ buffers (Filled.nil (clear₁ clear) zero) suited
  rw [List.nil_append] at F
  obtain ⟨⟨o₂, w₂⟩, peek, run⟩ := bound run
  obtain ⟨is₂, w₂is⟩ := pending_is peek
  obtain ⟨early, both, run⟩ := bound run
  have soon : Soonest early fun u => (∃ n ∈ nodes w₁, ∃ e ∈ (z n).events, e.key.timeNs = u) ∨ ∃ f ∈ hs, f.event.key.time_ns.val = u := by
    refine earlier_is (is₂ ▸ Z.first) ?_ both
    rw [w₂is]; exact F.least
  obtain ⟨b, check, run⟩ := bound run
  have late : b = false → ∀ u, early = some u → horizon.val ≤ u.val := by
    rintro rfl u rfl
    have := of_decide_eq_false (same check)
    exact Nat.le_of_not_lt fun lt => this ((UScalar.lt_equiv u horizon).mpr lt)
  split at run
  · cases same run
  next no =>
  have late := late (by simpa using no)
  obtain ⟨⟨r, w₃, t₄⟩, send, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok owners =>
  cases same branch
  obtain ⟨own₀, fresh, send⟩ := bound send
  obtain ⟨⟨r, v, k, t₅⟩, loop, send⟩ := bound send
  cases same send
  obtain ⟨bs, out₄, said₄, len₂, order, each, every, has, _, clean⟩ := sent_batches links loop
  obtain ⟨⟨ended, t₆⟩, now', run⟩ := bound run
  obtain ⟨out₅, said₅⟩ := links.now now'
  dsimp only at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨id, cast, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨next, inc, run⟩ := bound run
  obtain ⟨⟨yes, t₇⟩, reply, run⟩ := bound run
  simp only [uncurry] at run
  split at run
  swap
  · cases same run
  next is =>
  subst is
  obtain ⟨out₆, said₆⟩ := links.reply reply
  obtain ⟨r, said₆, isWorker, isRound, isLeast, isOwners⟩ : ∃ r : cpu.rounds.RoundReply, said t₇ = said t₆ ++ [r] ∧ r.worker = id ∧ r.round = w₂.round ∧
    r.least_ns = early ∧ r.owners = owners := ⟨_, said₆, rfl, rfl, rfl, rfl⟩
  cases same run
  -- what the worker has kept
  obtain ⟨ranEq, nodes₁, len₃⟩ := ran
  have worker : w₂.worker = w.worker := by rw [w₂is]; exact congrArg (·.worker) ranEq
  have round : w₂.round = w.round := by rw [w₂is]; exact congrArg (·.round) ranEq
  have early' : w₂.early = w.early := by rw [w₂is]; exact congrArg (·.early) ranEq
  have batches : w₂.outgoing = w₁.outgoing := by rw [w₂is]
  have lps : w₂.lps = w₁.lps := by rw [w₂is]
  have index : w₂.index = w₁.index := by rw [w₂is]
  have buffers₂ : w₂.buffers = w₁.buffers := by rw [w₂is]
  have worker₁ : w₁.worker = w₂.worker := by rw [w₂is]
  have nodes₁ : nodes w₁ = nodes w := nodes₁
  rw [batches] at each every len₂ clean
  have more : next.val = w₂.round.val + 1 := by
    have := UScalar.add_equiv w₂.round 1#u64
    rw [inc] at this; simpa using this.2.1
  -- the messages of the LPs
  have here {lp : cpu.CpuLp H M} (mem : lp ∈ w.lps.val) : lp.node ∈ nodes w := List.mem_map_of_mem mem
  have mails (f : Mail) : f ∈ hs ↔ ∃ lp ∈ w.lps.val, f ∈ fs lp.node := by
    rw [perm.mem_iff, List.mem_flatMap]
    unfold nodes
    simp only [List.mem_map, exists_exists_and_eq_and]
  have all' {f : Mail} (mem : f ∈ hs) : ∃ e ∈ bs, Belongs p f.event.target e.1 := by
    obtain ⟨i, inside, o, s, own, rfl⟩ := F.inside f mem
    have at' := List.getElem?_eq_getElem inside
    have full : (w₁.outgoing.batches.val[o.val]).envelopes.val ≠ [] := fun nil => by
      have none' := (carries_nil (F.carries _ _ at') nil).1
      have : f ∈ hs.filter fun f => To p o.val f := List.mem_filter.mpr ⟨mem, decide_eq_true ⟨o, s, own, rfl⟩⟩
      rw [none'] at this; cases this
    obtain ⟨e, mem', eq⟩ := every o _ (Nat.zero_le _) at' full
    exact ⟨e, mem', s, by rw [eq]; exact own⟩
  refine ⟨z, fs, bs, r, fun lp mem => turns _ (here mem), holds_iff.mpr ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ⟨worker, ?_, ?_, early'⟩, rfl, ?_, rfl, rfl⟩
  · intro s lp at'
    change w₂.lps.val[s.val]? = some lp at at'
    change cpu.rounds.owner_of p lp.node.id = ok (.Ok (w₂.worker, s)) ∧ _ ∧ _ ∧ _ ∧ least w₂.index s.val = _
    rw [lps] at at'; rw [index, ← worker₁]
    exact Z.lps s lp at'
  · change HorizonProof.Valid w₂.index ∧ HorizonProof.slots w₂.index = w₂.lps.val.length
    rw [index, lps]; exact Z.index
  · change Empty w₂.buffers
    rw [buffers₂]; exact empty
  · intro b mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨nil, fresh | kept⟩ := clean i b (Nat.zero_le _) at'
      · simp [nil, RoundProof.sprayed, telemetry, RoundProof.options, fresh]
      · exact ⟨nil, (carries_nil (F.carries i b kept) nil).2⟩
    · change b ∈ w₂.outgoing.spare.val at mem
      rw [batches] at mem; exact F.spare b mem
  · rw [out₆, out₅, out₄, out₃, out₂, out₁]
  · rw [said₆, said₅, said₄, said₃, said₂, said₁]
  · refine ⟨order, fun e mem => ?_, fun e mem => ?_, fun lp mem f mem' => all' ((mails f).mpr ⟨lp, mem, mem'⟩), fun lp mem f mem' => ?_, ⟨isRound.trans round, ?_, fun o => ?_⟩, ?_⟩
    · obtain ⟨_, b₀, _, full, is⟩ := each e mem
      rw [is]; exact ⟨round, full⟩
    · obtain ⟨_, b₀, at', full, is⟩ := each e mem
      refine ⟨hs.filter fun f => To p e.1.val f, by rw [is]; exact F.carries _ b₀ at', ?_⟩
      unfold sentTo
      rw [show (w.lps.val.flatMap fun lp => fs lp.node) = (nodes w).flatMap fs from (List.flatMap_map ..).symm]
      refine (perm.filter _).trans (List.Perm.of_eq (List.filter_congr fun f _ => ?_))
      exact decide_eq_decide.mpr to_iff
    · have mem := (mails f).mpr ⟨lp, mem, mem'⟩
      cases early with
      | none => exact absurd (.inr ⟨f, mem, rfl⟩) (soon _)
      | some u => exact (late u rfl).trans (soon.2 _ (.inr ⟨f, mem, rfl⟩))
    · rw [isWorker, ← same cast, worker]; simp [UScalar.cast_val_eq]
    · rw [isOwners, has]
      exact ⟨fun h => h.resolve_left (no_owner fresh o), .inr⟩
    · rw [isLeast]
      have there {lp : cpu.CpuLp H M} (mem : lp ∈ w.lps.val) : lp.node ∈ nodes w₁ := nodes₁ ▸ here mem
      cases early with
      | none =>
        refine fun lp mem => ⟨List.eq_nil_iff_forall_not_mem.mpr fun e mem' => soon _ (.inl ⟨_, there mem, e, mem', rfl⟩),
          List.eq_nil_iff_forall_not_mem.mpr fun f mem' => soon _ (.inr ⟨f, (mails f).mpr ⟨lp, mem, mem'⟩, rfl⟩)⟩
      | some u =>
        refine ⟨fun lp mem => ⟨fun e mem' => soon.2 _ (.inl ⟨_, there mem, e, mem', rfl⟩), fun f mem' => soon.2 _ (.inr ⟨f, (mails f).mpr ⟨lp, mem, mem'⟩, rfl⟩)⟩, ?_⟩
        rcases soon.1 with ⟨n, mem, h⟩ | ⟨f, mem, h⟩
        · rw [nodes₁] at mem
          obtain ⟨lp, mem₁, rfl⟩ := List.mem_map.mp mem
          exact ⟨lp, mem₁, .inl h⟩
        · obtain ⟨lp, mem, mem'⟩ := (mails f).mp mem
          exact ⟨lp, mem, .inr ⟨f, mem', h⟩⟩
  · change w₂.lps.val.map (·.node) = _
    rw [lps]; exact nodes₁
  · change v.val.length = _
    rw [len₂, len₃]; exact len₁
  · rw [← round]; exact more

end RoundCode
