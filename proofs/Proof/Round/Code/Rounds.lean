import Proof.Round.Code.Merges

/-! # A round of a worker

`run_processes` runs each due LP once and stops when the index has no LP before the horizon. `send_batches` sends each batch that has a message.
Together they are `RunRound`. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Completion (bound same)
open HorizonProof (Valid slots entries)

variable {H M A T : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S : Bool} {w w' : cpu.rounds.Worker H M} {x : Node → Seat} {pin : Node → Nat → Prop}

/-! ## One LP -/

/-- The worker changed LPs, its index, its buffers, its batches and its counters, and nothing else. -/
def Ran (w w' : cpu.rounds.Worker H M) : Prop :=
  w' = { w with lps := w'.lps, index := w'.index, buffers := w'.buffers, outgoing := w'.outgoing, counters := w'.counters } ∧ nodes w' = nodes w ∧
    w'.outgoing.batches.val.length = w.outgoing.batches.val.length

theorem Ran.trans {w₁ w₂ w₃ : cpu.rounds.Worker H M} (a : Ran w₁ w₂) (b : Ran w₂ w₃) : Ran w₁ w₃ := by
  obtain ⟨a, a', a''⟩ := a
  obtain ⟨b, b', b''⟩ := b
  refine ⟨?_, b'.trans a', b''.trans a''⟩
  rw [b, a]

/-- `run_first` after it chose the flag `W` for Swift. -/
def one (HPCC S W : Bool) (c : Containers H M A) (p : cpu.StaticPlacement) (L : cpu.rounds.WorkerLinks T) (state : cpu.rounds.Worker H M) (slot : Usize) (horizon_ns : U64)
    (links : T) (cl : cpu.CpuLp H M) (index_mut_back : cpu.CpuLp H M → alloc.vec.Vec (cpu.CpuLp H M)) :
    Result (core.result.Result Unit scalar.ExecutionError × cpu.rounds.Worker H M × T) := do
  let (r, lp, b, o) ← cpu.rounds.run_process (cpu.CpuLp.Insts.Days_executorCpuRoundsProcess HPCC S W c.store.heap c.store.map c.search.ops) cl horizon_ns
    state.buffers p state.outgoing
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (events, continuations) := val
    let next ← cpu.CpuLp.next_key c.store.heap c.store.map lp
    let (r1, ofi, i) ← cpu.OwnerFrontierIndex.update state.index slot lp.node.id next state.counters.probes
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 ← state.counters.active + 1#u64
      let i2 ← state.counters.events + events
      let i3 ← state.counters.continuations + continuations
      let i4 ← lift (core.cmp.impls.OrdU64.max state.counters.most_events events)
      let i5 ← o.envelopes - state.outgoing.envelopes
      let (r2, links1) ← L.ran links lp.node.id events continuations i5
      let v := index_mut_back lp
      ok (r2, { state with
          lps := v, index := ofi, buffers := b, outgoing := o,
          counters := { state.counters with active := i1, events := i2, most_events := i4, continuations := i3, probes := i } }, links1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) residual
      let v := index_mut_back lp
      ok (r2, { state with lps := v, index := ofi, buffers := b, outgoing := o, counters := { state.counters with probes := i } }, links)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) residual
    let v := index_mut_back lp
    ok (r1, { state with lps := v, buffers := b, outgoing := o }, links)

/-- In a run with HPCC a turn does not depend on the flag for Swift. -/
theorem flagless {W W' : Bool} {h : Nat} {q : Nat → Prop} {n : Node} {m : Mark} {x y : Seat} {fs} (on : HPCC = true) (t : Turns m HPCC S W h q n x fs y) : Turns m HPCC S W' h q n x fs y := by
  subst on
  induction t with
  | over late => exact .over late
  | turn early one _ ih => exact .turn early one ih

/-- What an LP leaves for the next one. -/
theorem suited_put {ns : List Node} {n : Node} {y : Seat} {W : Bool} {h : Nat} {q : Nat → Prop} {m : Mark} {fs} (s : Suited HPCC S ns x) (t : Turns m HPCC S W h q n (x n) fs y) :
    Suited HPCC S ns (put x n y) := fun on => by
  obtain ⟨off, all⟩ := s on
  refine ⟨off, fun k mem => ?_⟩
  by_cases is : k = n
  · subst is
    rw [put_self, turns_image t]
    exact ⟨(all k mem).1, turns_mine t (all k mem).2⟩
  · rw [put_other is]; exact all k mem

/-- **`run_first` does the events of one LP before the horizon**, and writes its next time into the index. -/
theorem ran_first (push : Pushes c)
    {L : cpu.rounds.WorkerLinks T} {out said} (links : Links L out said) {slot : Usize} {horizon : U64} {t t' : T} {gs : List Mail}
    (X : Seats c p w x pin) (empty : Empty w.buffers) (F : Filled p w.outgoing gs) (suited : Suited HPCC S (nodes w) x)
    (run : cpu.rounds.run_first HPCC S c.store.heap c.store.map c.search.ops L w slot horizon p t = ok (.Ok (), w', t')) :
    ∃ lp y fs, w.lps.val[slot.val]? = some lp ∧ Turns c.marks HPCC S (flag S (x lp.node).state) horizon.val (pin lp.node) lp.node (x lp.node) fs y ∧
      Seats c p w' (put x lp.node y) pin ∧ Empty w'.buffers ∧ Filled p w'.outgoing (gs ++ fs) ∧ Ran w w' ∧ out t' = out t ∧ said t' = said t := by
  obtain ⟨⟨lp, back⟩, read, run⟩ := bound run
  obtain ⟨here, rfl⟩ := write_is read
  obtain ⟨_, state, lists, pins, _⟩ := X.lps slot lp here
  have start : x lp.node = ⟨lp.transitions, (x lp.node).events⟩ := by rw [← state]
  have all {W : Bool} (is : HPCC = false → W = flag S (x lp.node).state) (no : HPCC = true → W = false) (run : one HPCC S W c p L w slot horizon t lp (w.lps.set slot) = ok (.Ok (), w', t')) :
      ∃ lp y fs, w.lps.val[slot.val]? = some lp ∧ Turns c.marks HPCC S (flag S (x lp.node).state) horizon.val (pin lp.node) lp.node (x lp.node) fs y ∧
        Seats c p w' (put x lp.node y) pin ∧ Empty w'.buffers ∧ Filled p w'.outgoing (gs ++ fs) ∧ Ran w w' ∧ out t' = out t ∧ said t' = said t := by
    obtain ⟨⟨r, lp₁, b, o⟩, process, run⟩ := bound run
    dsimp only at run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok v =>
    cases same branch
    have own := List.mem_map_of_mem (f := fun lp : cpu.CpuLp H M => lp.node) (List.mem_of_getElem? here)
    obtain ⟨es, fs, turns, lists₁, F₁, len, empty₁, stay⟩ := processed push lp w.buffers w.outgoing 0#u64 0#u64 none _ process _ gs [] v rfl lists pins ⟨empty.1, empty.2.1⟩
      (by rw [List.map_nil, List.append_nil]; exact F) ⟨by rw [empty.2.2]; exact .nil, by simp, fun _ => empty.2.2⟩ (by simp)
      ⟨fun on => ⟨(suited on).1, no on, state ▸ ((suited on).2 _ own).1⟩, fun on e mem => ((suited on).2 _ own).2 e mem⟩
    dsimp only at run
    obtain ⟨next, peek, run⟩ := bound run
    obtain ⟨⟨r, index, probes⟩, update, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok u =>
    cases same branch
    dsimp only at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨r, t₁⟩, ran, run⟩ := bound run
    cases same run
    obtain ⟨key, peek', head⟩ := peeks (lists_iff.mp lists₁)
    cases same (peek.symm.trans peek')
    obtain ⟨valid, size, is'⟩ := updated X.index.1 update
    refine ⟨lp, ⟨lp₁.transitions, es⟩, fs, here, ?_, ?_, empty₁, F₁, ⟨rfl, ?_, len⟩, links.ran ran⟩
    · rw [start]
      cases on : HPCC with
      | true => rw [on] at turns; exact flagless rfl turns
      | false => rw [on] at turns; rw [show flag S _ = W from (state ▸ is on).symm]; exact turns
    · refine X.set here stay rfl lists₁ rfl (alloc.vec.Vec.set_val_eq ..) valid size fun s => ?_
      rw [is']
      split
      · have := congrArg (Option.map (·.timeNs)) head
        simp only [Option.map_map] at this
        exact this
      · rfl
    · change (w.lps.set slot lp₁).val.map _ = _
      rw [alloc.vec.Vec.set_val_eq]; exact nodes_set here stay
  by_cases on : HPCC = true
  · subst on
    exact all (by simp) (fun _ => rfl) run
  have off : HPCC = false := by simpa using on
  subst off
  simp only [Bool.false_eq_true, ite_false] at run
  cases S with
  | true => exact all (fun _ => rfl) (by simp) run
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨b, has, run⟩ := bound run
    have is : b = flag false (x lp.node).state := by
      rw [state]
      unfold scalar.TransitionState.has_swift at has
      unfold flag swifted
      cases h : lp.transitions.hosts <;> rw [h] at has <;> cases same has <;> rfl
    cases b with
    | true => exact all (fun _ => is) (by simp) run
    | false => exact all (fun _ => is) (by simp) run

/-! ## All LPs -/

theorem _root_.RoundProof.Turns.late {W : Bool} {h : Nat} {q : Nat → Prop} {n : Node} {m : Mark} {x y : Seat} {fs} (t : Turns m HPCC S W h q n x fs y) : ∀ e ∈ y.events, h ≤ e.key.timeNs := by
  induction t with
  | over stop => exact stop
  | turn _ _ _ ih => exact ih

/-- An LP without a due event does nothing. -/
theorem _root_.RoundProof.Turns.rest {W : Bool} {h : Nat} {q : Nat → Prop} {n : Node} {m : Mark} {x y : Seat} {fs} (t : Turns m HPCC S W h q n x fs y) (late : ∀ e ∈ x.events, h ≤ e.key.timeNs) :
    fs = [] ∧ y = x := by
  cases t with
  | over => exact ⟨rfl, rfl⟩
  | turn early turn rest =>
    obtain ⟨_, _, _, _, _, head, _⟩ := turn
    have := late _ (List.mem_of_mem_head? head)
    exact absurd early (Nat.not_lt.mpr this)

/-- One LP of the list has these messages, and had none in the rest of the round. -/
theorem flat_put {fs : Node → List Mail} {n : Node} {gs : List Mail} (none' : fs n = []) : ∀ {l : List Node}, l.Nodup → n ∈ l →
    (l.flatMap (Function.update fs n gs)).Perm (gs ++ l.flatMap fs)
  | m :: l, once, mem => by
    obtain ⟨out, once⟩ := List.nodup_cons.mp once
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases is : m = n
    · subst is
      have : l.flatMap (Function.update fs m gs) = l.flatMap fs := by
        refine List.flatMap_congr fun k mem' => Function.update_of_ne ?_ ..
        rintro rfl; exact out mem'
      rw [Function.update_self, none', this, List.nil_append]
    · rw [Function.update_of_ne is]
      have := flat_put (gs := gs) none' once ((List.mem_cons.mp mem).resolve_left (Ne.symm is))
      refine (this.append_left _).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

theorem Seats.nodup (X : Seats c p w x pin) : (nodes w).Nodup := by
  unfold nodes
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j lt inside is
  rw [List.length_map] at inside
  simp only [List.getElem?_map] at is
  have small := w.lps.property
  have get (k : Nat) (less : k < w.lps.val.length) : ∃ s : Usize, s.val = k ∧ w.lps.val[s.val]? = some w.lps.val[k] :=
    ⟨Usize.ofNatCore k (by scalar_tac), by simp, by simp [less]⟩
  obtain ⟨s, isS, hs⟩ := get i (by omega)
  obtain ⟨u, isU, hu⟩ := get j inside
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem inside] at is
  have := X.once hs hu (by simpa using congrArg (·.map (·.id)) is)
  have := congrArg (fun a : Usize => a.val) this
  omega

/-- If the index has no time before the horizon, no LP has an event before it. -/
theorem Seats.late (X : Seats c p w x pin) {h : Nat} (late : ∀ s t, least w.index s = some t → h ≤ t) : ∀ n ∈ nodes w, ∀ e ∈ (x n).events, h ≤ e.key.timeNs := by
  intro n mem e there
  obtain ⟨lp, mem₁, rfl⟩ := List.mem_map.mp mem
  obtain ⟨s, here⟩ := slot_of mem₁
  obtain ⟨_, _, lists, _, is⟩ := X.lps s lp here
  cases es : (x lp.node).events with
  | nil => rw [es] at there; cases there
  | cons f fs =>
    have order := lists.2.1
    rw [es] at order there is
    exact (late s _ is).trans (time_le (order.first e there))

/-- The first entry of the index has the least time of all LPs. -/
theorem Seats.first (X : Seats c p w x pin) : Soonest (w.index.heap.val.head?.map (·.time_ns)) fun t => ∃ n ∈ nodes w, ∃ e ∈ (x n).events, e.key.timeNs = t := by
  have least' := X.index.1.least
  cases head : w.index.heap.val.head? with
  | none =>
    rw [head] at least'
    rintro t ⟨n, mem, e, there, _⟩
    have := X.late (h := e.key.timeNs + 1) (fun s u is => by unfold least at is; rw [least' s] at is; cases is) n mem e there
    omega
  | some f =>
    rw [head] at least'
    obtain ⟨at', before⟩ := least'
    have is : least w.index f.owner_slot.val = some f.time_ns.val := by unfold least; rw [at']; rfl
    refine ⟨?_, ?_⟩
    · have inside : f.owner_slot.val < w.lps.val.length := by
        rw [← X.index.2]
        obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_head? head)
        have := (List.getElem?_eq_some_iff.mp (X.index.1.placed i f get).1).1
        rwa [X.index.1.active] at this
      have here := List.getElem?_eq_getElem inside
      obtain ⟨_, _, _, _, time⟩ := X.lps _ _ here
      rw [is] at time
      obtain ⟨e, first, eq⟩ := Option.map_eq_some_iff.mp time.symm
      exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? here), e, List.mem_of_mem_head? first, eq⟩
    · rintro u ⟨n, mem, e, there, rfl⟩
      refine X.late (h := f.time_ns.val) (fun s t eq => ?_) n mem e there
      unfold least at eq
      obtain ⟨⟨time, node⟩, get, rfl⟩ := Option.map_eq_some_iff.mp eq
      have inside : ∃ g : HorizonProof.Entry, g ∈ w.index.heap.val ∧ g.owner_slot.val = s ∧ g.time_ns = time := by
        unfold entries at get
        obtain ⟨g, found, eq⟩ := Option.map_eq_some_iff.mp get
        cases eq
        exact ⟨g, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, rfl⟩
      obtain ⟨g, mem, _, rfl⟩ := inside
      have := before g (X.index.1.entry mem)
      unfold HorizonProof.Before at this
      change f.time_ns.val ≤ g.time_ns.val
      omega

section
open Lean.Order

/-- **All LPs of a worker up to the horizon.** The worker starts at `w`, and `v` is what the loop returns. -/
def Emptied (HPCC S : Bool) (c : Containers H M A) (p : cpu.StaticPlacement) (pin : Node → Nat → Prop) (out : T → List (Usize × cpu.rounds.Batch))
    (said : T → List cpu.rounds.RoundReply) (horizon : U64) (w : cpu.rounds.Worker H M) (t : T)
    (v : core.result.Result Unit scalar.ExecutionError × cpu.rounds.Worker H M × T) : Prop :=
  ∀ x gs, v.1 = .Ok () → Seats c p w x pin → Empty w.buffers → Filled p w.outgoing gs → Suited HPCC S (nodes w) x →
    ∃ (z : Node → Seat) (fs : Node → List Mail) (hs : List Mail),
      (∀ n ∈ nodes w, Turns c.marks HPCC S (flag S (x n).state) horizon.val (pin n) n (x n) (fs n) (z n)) ∧
      Seats c p v.2.1 z pin ∧ Empty v.2.1.buffers ∧ Filled p v.2.1.outgoing (gs ++ hs) ∧ hs.Perm ((nodes w).flatMap fs) ∧ Ran w v.2.1 ∧
      out v.2.2 = out t ∧ said v.2.2 = said t

/-- **`run_processes` does all events before the horizon.** -/
theorem ran_processes (push : Pushes c) {L : cpu.rounds.WorkerLinks T} {out said} (links : Links L out said) {horizon : U64} : ∀ (w : cpu.rounds.Worker H M) (t : T),
    Says (Emptied HPCC S c p pin out said horizon w t) (cpu.rounds.run_processes_loop HPCC S c.store.heap c.store.map c.search.ops L horizon w p t) := by
  refine cpu.rounds.run_processes_loop.fixpoint_induct HPCC S c.store.heap c.store.map c.search.ops L horizon p
    (fun loop => ∀ (w : cpu.rounds.Worker H M) (t : T), Says (Emptied HPCC S c p pin out said horizon w t) (loop w t)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_apply (fun _ => Says _) _ (limits _) | apply admissible_pi; intro)
  · intro loop ih w t v run x gs fine X empty F suited
    obtain ⟨⟨o, w₁⟩, due, run⟩ := bound run
    obtain ⟨⟨first, index, pops, probes⟩, peek, due⟩ := bound due
    obtain ⟨probes', peek'⟩ := HorizonProof.peek (x := w.index) w.counters.pops w.counters.probes
    cases same (peek.symm.trans peek')
    have soon := X.first
    have ⟨same', is⟩ : (∃ k, w₁ = { w with counters := k }) ∧
        (o = none → ∀ n ∈ nodes w, ∀ e ∈ (x n).events, horizon.val ≤ e.key.timeNs) := by
      cases head : w.index.heap.val.head? with
      | none =>
        rw [head] at due soon
        cases same due
        exact ⟨⟨_, rfl⟩, fun _ n mem e there => absurd ⟨n, mem, e, there, rfl⟩ (soon e.key.timeNs)⟩
      | some f =>
        rw [head] at due soon
        simp only [uncurry] at due
        split at due
        · cases same due; exact ⟨⟨_, rfl⟩, nofun⟩
        · next late =>
          cases same due
          refine ⟨⟨_, rfl⟩, fun _ n mem e there => ?_⟩
          have : f.time_ns.val ≤ e.key.timeNs := soon.2 _ ⟨n, mem, e, there, rfl⟩
          have late := (UScalar.lt_equiv f.time_ns horizon).not.mp late
          omega
    obtain ⟨k, rfl⟩ := same'
    have X₁ : Seats c p { w with counters := k } x pin := ⟨X.lps, X.index⟩
    cases o with
    | none =>
      cases same run
      exact ⟨x, fun _ => [], [], fun n mem => .over (is rfl n mem), X₁, empty, by rw [List.append_nil]; exact F, by simp, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    | some slot =>
      obtain ⟨⟨r, w₂, t₂⟩, one, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases fine
      | Ok u =>
      cases same branch
      obtain ⟨lp, y, fs, here, turns, X₂, empty₂, F₂, ran, out₂, said₂⟩ := ran_first push links X₁ empty F suited one
      obtain ⟨z, rest, hs, all, Z, empty₃, F₃, perm, ran₃, out₃, said₃⟩ := ih w₂ t₂ v run _ _ fine X₂ empty₂ F₂ (by rw [ran.2.1]; exact suited_put suited turns)
      have ran₁ : Ran w { w with counters := k } := ⟨rfl, rfl, rfl⟩
      have mem : lp.node ∈ nodes w := List.mem_map_of_mem (List.mem_of_getElem? here)
      have nodes₂ : nodes w₂ = nodes w := ran.2.1
      have none' := all lp.node (by rw [nodes₂]; exact mem)
      rw [put_self] at none'
      obtain ⟨no, stop⟩ := none'.rest turns.late
      refine ⟨z, Function.update rest lp.node fs, fs ++ hs, fun n mem' => ?_, Z, empty₃, by rw [← List.append_assoc]; exact F₃, ?_,
        (ran₁.trans ran).trans ran₃, out₃.trans out₂, said₃.trans said₂⟩
      · by_cases eq : n = lp.node
        · subst eq; rw [Function.update_self, stop]; exact turns
        · have := all n (by rw [nodes₂]; exact mem')
          rw [put_other eq] at this
          rw [Function.update_of_ne eq]; exact this
      · rw [nodes₂] at perm
        exact (perm.append_left _).trans (flat_put no X.nodup mem).symm
end

/-! ## The set of owners -/

theorem shift_is {o : Usize} {k : U64} (run : (1#u64 <<< o : Result U64) = ok k) : o.val < 64 ∧ ∀ i, k.bv.getLsbD i = decide (i = o.val) := by
  change UScalar.shiftLeft 1#u64 o.val = ok k at run
  unfold UScalar.shiftLeft at run
  split at run
  · next less =>
    have less : o.val < 64 := less
    cases same run
    refine ⟨less, fun i => ?_⟩
    change (1#64 <<< o.val).getLsbD i = _
    rw [BitVec.getLsbD_shiftLeft, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, BitVec.getLsbD_one]
    omega
  · simp at run

theorem inserted {s s' : cpu.OwnerSet} {o : Usize} (run : cpu.OwnerSet.insert s o = ok s') (i : Nat) : Has s' i ↔ Has s i ∨ i = o.val := by
  have or_is (a b : U64) (i : Nat) : (a ||| b).bv.getLsbD i = (a.bv.getLsbD i || b.bv.getLsbD i) := by
    rw [show (a ||| b).bv = a.bv ||| b.bv from rfl, BitVec.getLsbD_or]
  cases s with
  | Inline bits =>
    obtain ⟨k, shift, run⟩ := bound run
    obtain ⟨u, orr, run⟩ := bound run
    cases same orr; cases same run
    simp only [RoundProof.Has, or_is, (shift_is shift).2, Bool.or_eq_true, decide_eq_true_eq]
  | Wide words =>
    obtain ⟨r, rem, run⟩ := bound run
    obtain ⟨k, shift, run⟩ := bound run
    obtain ⟨q, div, run⟩ := bound run
    obtain ⟨⟨u, back⟩, write, run⟩ := bound run
    dsimp only at run
    obtain ⟨u', orr, run⟩ := bound run
    cases same orr; cases same run
    obtain ⟨here, rfl⟩ := write_is write
    have isR : r.val = o.val % 64 := by
      obtain ⟨r', eq, is⟩ := HorizonProof.success (UScalar.rem_spec o (y := 64#usize) (by simp))
      rw [eq] at rem; cases same rem; simpa using is
    have isQ : q.val = o.val / 64 := by
      obtain ⟨q', eq, is⟩ := UScalar.div_spec o (y := 64#usize) (by simp)
      rw [eq] at div; cases same div; simpa using is
    have inside := (List.getElem?_eq_some_iff.mp here).1
    simp only [RoundProof.Has, alloc.vec.Vec.set_val_eq]
    by_cases eq : i / 64 = q.val
    · rw [eq, List.getElem?_set_self inside, here]
      simp only [Option.some.injEq, exists_eq_left', or_is, (shift_is shift).2, Bool.or_eq_true, decide_eq_true_eq]
      refine or_congr_right ?_
      omega
    · rw [List.getElem?_set_ne (Ne.symm eq)]
      exact ⟨.inl, fun h => h.resolve_right (by rintro rfl; exact eq isQ.symm)⟩

theorem no_owner {n : Usize} {s : cpu.OwnerSet} (run : cpu.OwnerSet.new n = ok s) (i : Nat) : ¬Has s i := by
  unfold cpu.OwnerSet.new at run
  split at run
  · cases same run
    change ¬(0#64).getLsbD i = true
    simp
  · obtain ⟨k, _, run⟩ := bound run
    obtain ⟨v, make, run⟩ := bound run
    cases same run
    obtain ⟨v', make', is, _⟩ := HorizonProof.success (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 k rfl)
    rw [make'] at make; cases same make
    rintro ⟨u, get, on⟩
    rw [is, List.getElem?_replicate] at get
    split at get
    · cases get
      change (0#64).getLsbD _ = true at on
      simp at on
    · cases get

/-! ## The batches of a round -/

/-- **`send_batches` sends each batch with a message**, in the order of the owners, and leaves empty batches. -/
theorem sent_batches {L : cpu.rounds.WorkerLinks T} {out said} (links : Links L out said) {n : U64} : ∀ {v v' : alloc.vec.Vec cpu.rounds.Batch} {k k' : cpu.rounds.Counters}
    {t t' : T} {s s' : cpu.OwnerSet} {o : Usize}, cpu.rounds.send_batches_loop L v k n t s o = ok (.Ok s', v', k', t') →
    ∃ bs, out t' = out t ++ bs ∧ said t' = said t ∧ v'.val.length = v.val.length ∧ (bs.Pairwise fun a b => a.1.val < b.1.val) ∧
      (∀ b ∈ bs, o.val ≤ b.1.val ∧ ∃ b₀, v.val[b.1.val]? = some b₀ ∧ b₀.envelopes.val ≠ [] ∧ b.2 = { b₀ with round := n }) ∧
      (∀ (i : Usize) b, o.val ≤ i.val → v.val[i.val]? = some b → b.envelopes.val ≠ [] → ∃ e ∈ bs, e.1 = i) ∧ (∀ i, Has s' i ↔ Has s i ∨ ∃ b ∈ bs, b.1.val = i) ∧
      (∀ i, i < o.val → v'.val[i]? = v.val[i]?) ∧ ((∀ b ∈ v.val, b.envelopes.val = [] → sprayed b = [] ∧ telemetry b = []) →
        ∀ i b, o.val ≤ i → v'.val[i]? = some b → b.envelopes.val = [] ∧ sprayed b = [] ∧ telemetry b = []) := by
  intro v v' k k' t t' s s' o
  generalize size : v.val.length - o.val = j
  induction j generalizing v k t s o with
  | zero =>
    intro run
    rw [cpu.rounds.send_batches_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (by simp; omega)] at run
    cases same run
    refine ⟨[], by simp, rfl, rfl, .nil, by simp, fun i b le get => ?_, by simp, fun _ _ => rfl, fun _ i b le get => ?_⟩ <;>
    · have := (List.getElem?_eq_some_iff.mp get).1; omega
  | succ j ih =>
    intro run
    rw [cpu.rounds.send_batches_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp; omega)] at run
    obtain ⟨b, here, run⟩ := bound run
    have here := read_is here
    obtain ⟨none', empty, run⟩ := bound run
    have empty : none' = decide (b.envelopes.val = []) := by
      rw [← same empty]; simp [List.length_eq_zero_iff]
    rw [empty] at run
    split at run
    · next is =>
      have is := of_decide_eq_true is
      obtain ⟨o', inc, run⟩ := bound run
      have inc := step_is inc
      obtain ⟨bs, sent, say, len, order, each, every, owners, low, clear⟩ := ih (by omega) run
      refine ⟨bs, sent, say, len, order, fun e mem => ⟨by have := (each e mem).1; omega, (each e mem).2⟩, fun i b' le get some' => ?_, owners,
        fun i lt => low i (by omega), fun calm i b' le get => ?_⟩
      · by_cases eq : i = o
        · subst eq; rw [here] at get; cases get; exact absurd is some'
        · exact every i b' (by have : i.val ≠ o.val := fun h => eq (UScalar.eq_of_val_eq h); omega) get some'
      · by_cases eq : i = o.val
        · subst eq
          rw [low o.val (by omega), here] at get; cases get
          exact ⟨is, calm b (List.mem_of_getElem? here) is⟩
        · exact clear calm i b' (by omega) get
    · next some' =>
      have some' : b.envelopes.val ≠ [] := by simpa using some'
      obtain ⟨⟨b', back⟩, write, run⟩ := bound run
      obtain ⟨here', rfl⟩ := write_is write
      rw [here] at here'; cases here'
      obtain ⟨b₀, make, run⟩ := bound run
      cases same make
      obtain ⟨⟨yes, t₁⟩, send, run⟩ := bound run
      simp only [uncurry] at run
      split at run
      swap
      · cases same run
      next is =>
      subst is
      obtain ⟨out₁, said₁⟩ := links.send send
      obtain ⟨s₁, insert, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨o', inc, run⟩ := bound run
      have inc := step_is inc
      have inside := (List.getElem?_eq_some_iff.mp here).1
      obtain ⟨bs, sent, say, len, order, each, every, owners, low, clear⟩ := ih (by rw [alloc.vec.Vec.set_val_eq, List.length_set]; omega) run
      have other {i : Nat} {e : cpu.rounds.Batch} (lt : o.val < i) : (v.val.set o.val e)[i]? = v.val[i]? := List.getElem?_set_ne (by omega)
      simp only [alloc.vec.Vec.set_val_eq] at each every low len clear
      refine ⟨(o, { b with round := n }) :: bs, by rw [sent, out₁]; simp, say.trans said₁, by rw [len, List.length_set],
        List.pairwise_cons.mpr ⟨fun e mem => by have := (each e mem).1; change o.val < e.1.val; omega, order⟩, fun e mem => ?_, fun i b' le get full => ?_, fun i => ?_,
        fun i lt => ?_, fun calm i b' le get => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨le_rfl, b, here, some', rfl⟩
        · obtain ⟨le, b₁, get, rest⟩ := each e mem
          rw [other (by omega)] at get
          exact ⟨by omega, b₁, get, rest⟩
      · by_cases eq : i = o
        · exact ⟨_, List.mem_cons_self, eq.symm⟩
        · have lt : o.val < i.val := by have : i.val ≠ o.val := fun h => eq (UScalar.eq_of_val_eq h); omega
          obtain ⟨e, mem, is⟩ := every i b' (by omega) (by rw [other lt]; exact get) full
          exact ⟨e, List.mem_cons_of_mem _ mem, is⟩
      · rw [owners, inserted insert]
        simp only [List.mem_cons, exists_eq_or_imp]
        rw [or_assoc, eq_comm (a := i)]
      · rw [low i (by omega), List.getElem?_set_ne (by omega)]
      · by_cases eq : i = o.val
        · subst eq
          rw [low o.val (by omega), List.getElem?_set_self inside] at get
          cases get; exact ⟨rfl, rfl, rfl⟩
        · refine clear (fun e mem nil => ?_) i b' (by omega) get
          rcases List.mem_or_eq_of_mem_set mem with mem | rfl
          · exact calm e mem nil
          · exact ⟨rfl, rfl⟩

end RoundCode
