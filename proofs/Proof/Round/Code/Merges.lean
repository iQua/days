import Proof.Round.Code.Seats

/-! # A worker merges a batch

`merge_batch` puts the telemetry records of the batch into the tables, then its path choices, both from the last to the first, and then each envelope: its packet into the table of
the LP, its event into the list, and its time into the index. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Completion (bound same)
open HorizonProof (Valid slots entries)

variable {H M A T : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S : Bool} {w w' : cpu.rounds.Worker H M} {x : Node → Seat} {pin : Node → Nat → Prop}

/-- The LPs of the worker. -/
def nodes (w : cpu.rounds.Worker H M) : List Node := w.lps.val.map (·.node)

/-- The worker changed LPs, its index and its counters, and nothing else. -/
def Kin (w w' : cpu.rounds.Worker H M) : Prop :=
  w' = { w with lps := w'.lps, index := w'.index, counters := w'.counters } ∧ nodes w' = nodes w

theorem Kin.trans {w₁ w₂ w₃ : cpu.rounds.Worker H M} (a : Kin w₁ w₂) (b : Kin w₂ w₃) : Kin w₁ w₃ := by
  obtain ⟨a, a'⟩ := a
  obtain ⟨b, b'⟩ := b
  refine ⟨?_, b'.trans a'⟩
  rw [b, a]

/-! ## Path choices -/

theorem owned_is {t : event.NodeId} {lp : cpu.CpuLp H M} {back} (run : cpu.rounds.owned c.store.heap c.store.map c.search.ops w t p = ok (.Ok lp, back)) :
    ∃ s : Usize, w.lps.val[s.val]? = some lp ∧ lp.node.id = t ∧ ∀ lp', ∃ v, back (.Ok lp') = { w with lps := v } ∧ v.val = w.lps.val.set s.val lp' := by
  obtain ⟨r, own, run⟩ := bound run
  cases r with
  | Err => cases same run
  | Ok v =>
  obtain ⟨o, s⟩ := v
  dsimp only at run
  obtain ⟨⟨sl, deref⟩, d, run⟩ := bound run
  cases same d
  obtain ⟨⟨l, get⟩, g, run⟩ := bound run
  have g : (w.lps.slice[s]?, w.lps.slice.set_opt s) = (l, get) := same g
  cases g
  dsimp only at run
  cases here : w.lps.slice[s]? with
  | none => rw [here] at run; cases same run
  | some lq =>
    simp only [here] at run
    split at run
    · obtain ⟨b, eq, run⟩ := bound run
      cases node_is eq
      split at run
      · next is =>
        cases same run
        exact ⟨s, (Slice.getElem?_Usize_eq w.lps.slice s).symm.trans here, of_decide_eq_true is, fun lp' => ⟨_, rfl, put_back⟩⟩
      · cases same run
    · cases same run

/-- The path choice of a pair in a batch. -/
def entry (e : event.NodeId × spray.SprayPacketChoice) : scalar.SprayPacketEntry := ⟨e.2.payload, e.2.value⟩

/-- `merge_choice` gives one path choice to the LP that it names. -/
theorem merged_choice (X : Seats c p w x pin) {e : event.NodeId × spray.SprayPacketChoice}
    (run : cpu.rounds.merge_choice c.store.heap c.store.map c.search.ops w e p = ok (.Ok (), w')) :
    ∃ n ∈ nodes w, n.id = e.1 ∧ (∀ m ∈ nodes w, m.id = e.1 → m = n) ∧ ∃ l, Picks (x n).state l (entry e) ∧ Seats c p w' (put x n ⟨l, (x n).events⟩) pin ∧ Kin w w' := by
  obtain ⟨t, e⟩ := e
  obtain ⟨⟨r, back⟩, own, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err => cases same run
  | Ok lp =>
  obtain ⟨ts, install, run⟩ := bound run
  cases same run
  obtain ⟨s, here, id, back⟩ := owned_is own
  obtain ⟨v, is, set⟩ := back { lp with transitions := ts }
  rw [is]
  obtain ⟨_, state, lists, _, least'⟩ := X.lps s lp here
  refine ⟨lp.node, List.mem_map_of_mem (List.mem_of_getElem? here), id, fun m mem is => ?_, ts, ?_, ?_, rfl, ?_⟩
  · obtain ⟨lq, mem₁, rfl⟩ := List.mem_map.mp mem
    obtain ⟨s', there⟩ := slot_of mem₁
    cases X.once there here (is.trans id.symm)
    rw [here] at there; cases there; rfl
  · rw [state]; exact picks (e := entry (t, e)) install
  · refine X.set here (lp' := { lp with transitions := ts }) ⟨rfl, rfl⟩ rfl lists rfl set X.index.1 rfl fun q => ?_
    split
    · next eq => rw [eq]; exact least'
    · rfl
  · change v.val.map _ = _
    rw [set]; exact nodes_set here ⟨rfl, rfl⟩

/-- `merge_choices` gives all path choices, from the last to the first. -/
theorem merged_choices : ∀ {v v' : alloc.vec.Vec (event.NodeId × spray.SprayPacketChoice)} {w : cpu.rounds.Worker H M} {x : Node → Seat}, Seats c p w x pin →
    cpu.rounds.merge_choices_loop c.store.heap c.store.map c.search.ops v w p = ok (.Ok (), w', v') →
    ∃ z, Seats c p w' z pin ∧ Kin w w' ∧ v'.val = [] ∧ ∀ n ∈ nodes w, (z n).events = (x n).events ∧
      Chosen (((v.val.filter (·.1 = n.id)).map entry).reverse) (x n).state (z n).state := by
  intro v
  generalize size : v.val.length = k
  induction k generalizing v with
  | zero =>
    intro v' w x X run
    rw [cpu.rounds.merge_choices_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | some t => rw [popped pop] at size; simp at size
    | none =>
      cases same run
      obtain ⟨a, b⟩ := popped_none pop
      exact ⟨x, X, ⟨rfl, rfl⟩, b, fun n _ => ⟨rfl, by rw [a]; exact .nil _⟩⟩
  | succ k ih =>
    intro v' w x X run
    rw [cpu.rounds.merge_choices_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | none => rw [(popped_none pop).1] at size; simp at size
    | some e =>
    have split := popped pop
    obtain ⟨⟨r, w₁⟩, one, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok u' =>
    cases same branch
    obtain ⟨n, mem, id, alone, l, pick, X₁, kin⟩ := merged_choice X one
    obtain ⟨z, Z, kin', nil, all⟩ := ih (by rw [split] at size; simpa using size) X₁ run
    refine ⟨z, Z, kin.trans kin', nil, fun m mem' => ?_⟩
    obtain ⟨events, chosen⟩ := all m (by rw [kin.2]; exact mem')
    by_cases is : m = n
    · subst is
      rw [put_self] at events chosen
      refine ⟨events, ?_⟩
      rw [split, List.filter_append, List.map_append, List.reverse_append, List.filter_cons_of_pos (by simpa using id.symm)]
      exact .cons pick chosen
    · rw [put_other is] at events chosen
      refine ⟨events, ?_⟩
      rw [split, List.filter_append, List.map_append, List.filter_cons_of_neg (fun eq => is (alone m mem' (of_decide_eq_true eq).symm))]
      simpa using chosen

/-! ## Records -/

/-- `merge_record` gives one record to the LP that it names. -/
theorem merged_record (X : Seats c p w x pin) {m : scalar.hpcc.OutboundHpccInt} (run : cpu.rounds.merge_record c.store.heap c.store.map c.search.ops w m p = ok (.Ok (), w')) :
    ∃ n ∈ nodes w, n.id = m.target ∧ (∀ k ∈ nodes w, k.id = m.target → k = n) ∧ ∃ l, scalar.TransitionState.install_hpcc_int (x n).state m.packet m.record = ok (.Ok (), l) ∧
      Seats c p w' (put x n ⟨l, (x n).events⟩) pin ∧ Kin w w' := by
  obtain ⟨⟨r, back⟩, own, run⟩ := bound run
  dsimp only at run
  cases r with
  | Err => cases same run
  | Ok lp =>
  obtain ⟨⟨r, ts⟩, install, run⟩ := bound run
  cases same run
  obtain ⟨s, here, id, back⟩ := owned_is own
  obtain ⟨v, is, set⟩ := back { lp with transitions := ts }
  rw [is]
  obtain ⟨_, state, lists, _, least'⟩ := X.lps s lp here
  refine ⟨lp.node, List.mem_map_of_mem (List.mem_of_getElem? here), id, fun k mem is => ?_, ts, ?_, ?_, rfl, ?_⟩
  · obtain ⟨lq, mem₁, rfl⟩ := List.mem_map.mp mem
    obtain ⟨s', there⟩ := slot_of mem₁
    cases X.once there here (is.trans id.symm)
    rw [here] at there; cases there; rfl
  · rw [state]; exact install
  · refine X.set here (lp' := { lp with transitions := ts }) ⟨rfl, rfl⟩ rfl lists rfl set X.index.1 rfl fun q => ?_
    split
    · next eq => rw [eq]; exact least'
    · rfl
  · change v.val.map _ = _
    rw [set]; exact nodes_set here ⟨rfl, rfl⟩

/-- `merge_telemetry` gives all records, from the last to the first. -/
theorem merged_telemetry : ∀ {v v' : alloc.vec.Vec scalar.hpcc.OutboundHpccInt} {w : cpu.rounds.Worker H M} {x : Node → Seat}, Seats c p w x pin →
    cpu.rounds.merge_telemetry_loop c.store.heap c.store.map c.search.ops v w p = ok (.Ok (), w', v') →
    ∃ z, Seats c p w' z pin ∧ Kin w w' ∧ v'.val = [] ∧ (∀ n ∈ nodes w, (z n).events = (x n).events ∧ Noted ((v.val.filter (·.target = n.id)).reverse) (x n).state (z n).state) ∧
      ∀ m ∈ v.val, ∃ n ∈ nodes w, n.id = m.target := by
  intro v
  generalize size : v.val.length = k
  induction k generalizing v with
  | zero =>
    intro v' w x X run
    rw [cpu.rounds.merge_telemetry_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | some t => rw [popped pop] at size; simp at size
    | none =>
      cases same run
      obtain ⟨a, b⟩ := popped_none pop
      exact ⟨x, X, ⟨rfl, rfl⟩, b, fun n _ => ⟨rfl, by rw [a]; exact .nil _⟩, by simp [a]⟩
  | succ k ih =>
    intro v' w x X run
    rw [cpu.rounds.merge_telemetry_loop.eq_def] at run
    obtain ⟨⟨o, u⟩, pop, run⟩ := bound run
    cases o with
    | none => rw [(popped_none pop).1] at size; simp at size
    | some m =>
    have split := popped pop
    obtain ⟨⟨r, w₁⟩, one, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok u' =>
    cases same branch
    obtain ⟨n, mem, id, alone, l, note, X₁, kin⟩ := merged_record X one
    obtain ⟨z, Z, kin', nil, all, every⟩ := ih (by rw [split] at size; simpa using size) X₁ run
    refine ⟨z, Z, kin.trans kin', nil, fun q mem' => ?_, fun q mem' => ?_⟩
    · obtain ⟨events, noted⟩ := all q (by rw [kin.2]; exact mem')
      by_cases is : q = n
      · subst is
        rw [put_self] at events noted
        refine ⟨events, ?_⟩
        rw [split, List.filter_append, List.reverse_append, List.filter_cons_of_pos (by simpa using id.symm)]
        exact .cons note noted
      · rw [put_other is] at events noted
        refine ⟨events, ?_⟩
        rw [split, List.filter_append, List.filter_cons_of_neg (fun eq => is (alone q mem' (of_decide_eq_true eq).symm))]
        simpa using noted
    · rw [split] at mem'
      rcases List.mem_append.mp mem' with mem' | mem'
      · rw [← kin.2]; exact every q mem'
      · cases List.mem_singleton.mp mem'; exact ⟨n, mem, id⟩

/-! ## Envelopes -/

/-- `merge_envelope` gives the packet and the event to the LP of the target. -/
theorem merged_envelope (push : Pushes c) (X : Seats c p w x pin) {e : cpu.RemoteEnvelope} {past : U64}
    (run : cpu.rounds.merge_envelope c.store.heap c.store.map c.search.ops w e past p = ok (.Ok (), w')) :
    ∃ n ∈ nodes w, n.id = e.event.target ∧ (∀ m ∈ nodes w, m.id = e.event.target → m = n) ∧ ∃ l, Puts (x n).state l e.packet ∧
      Seats c p w' (put x n ⟨l, insertEvents [project c.marks e.event] (x n).events⟩) pin ∧ Kin w w' := by
  obtain ⟨r, own, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok v =>
  obtain ⟨o, s⟩ := v
  cases same branch
  dsimp only at run
  simp only [uncurry] at run
  split at run
  · cases same run
  split at run
  · obtain ⟨_, _, run⟩ := bound run; cases same run
  obtain ⟨⟨sl, deref⟩, d, run⟩ := bound run
  cases same d
  obtain ⟨⟨lo, get⟩, g, run⟩ := bound run
  have g : (w.lps.slice[s]?, w.lps.slice.set_opt s) = (lo, get) := same g
  cases g
  cases at' : w.lps.slice[s]? with
  | none => simp only [at'] at run; cases same run
  | some lp =>
  simp only [at'] at run
  have here : w.lps.val[s.val]? = some lp := (Slice.getElem?_Usize_eq w.lps.slice s).symm.trans at'
  obtain ⟨b, eq, run⟩ := bound run
  cases node_is eq
  split at run
  swap
  · cases same run
  next id =>
  have id : lp.node.id = e.event.target := of_decide_eq_true id
  obtain ⟨⟨r, ts⟩, install, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok u =>
  cases same branch
  dsimp only at run
  obtain ⟨⟨r, fe⟩, insert, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok u' =>
  cases same branch
  dsimp only at run
  obtain ⟨⟨r, index, probes⟩, lower, run⟩ := bound run
  cases same run
  obtain ⟨_, state, lists, _, least'⟩ := X.lps s lp here
  obtain ⟨valid, size, is⟩ := lowered X.index.1 lower
  refine ⟨lp.node, List.mem_map_of_mem (List.mem_of_getElem? here), id, fun m mem is => ?_, ts, ?_, ?_, rfl, ?_⟩
  · obtain ⟨lq, mem₁, rfl⟩ := List.mem_map.mp mem
    obtain ⟨s', there⟩ := slot_of mem₁
    cases X.once there here (is.trans id.symm)
    rw [here] at there; cases there; rfl
  · rw [state]; exact installed install
  · refine X.set here (lp' := { lp with transitions := ts, futures := fe }) ⟨rfl, rfl⟩ rfl
      (lists_iff.mpr (inserts push (lists_iff.mp lists) insert)) rfl put_back valid size fun q => ?_
    rw [is]
    split
    · next eq => rw [eq, least']; exact (insert_head (e := project c.marks e.event) lists.2.1).symm
    · rfl
  · change List.map _ _ = _
    rw [show List.map _ _ = List.map _ _ from congrArg _ put_back]
    exact nodes_set here ⟨rfl, rfl⟩

/-- `merge_envelopes` gives all envelopes, in their order. -/
theorem merged_envelopes (push : Pushes c) {v : Slice cpu.RemoteEnvelope} {past : U64} : ∀ {fs : List Mail} {w : cpu.rounds.Worker H M} {x : Node → Seat} {read : Usize},
    Seats c p w x pin → v.val.drop read.val = fs.map (fun f => ⟨f.event, f.packet⟩) →
    cpu.rounds.merge_envelopes_loop c.store.heap c.store.map c.search.ops w v past p read = ok (.Ok (), w') →
    ∃ z, Seats c p w' z pin ∧ Kin w w' ∧ (∀ n ∈ nodes w, Enters c.marks (fs.filter fun f => f.event.target = n.id) (x n) (z n)) ∧
      ∀ f ∈ fs, ∃ n ∈ nodes w, n.id = f.event.target := by
  intro fs
  induction fs with
  | nil =>
    intro w x read X is run
    rw [cpu.rounds.merge_envelopes_loop.eq_def] at run
    dsimp only at run
    have := List.drop_eq_nil_iff.mp is
    rw [ite_eq_right (by simp; omega)] at run
    cases same run
    exact ⟨x, X, ⟨rfl, rfl⟩, fun _ _ => .nil _, by simp⟩
  | cons f fs ih =>
    intro w x read X is run
    have inside : read.val < v.val.length := by
      by_contra out
      rw [List.drop_eq_nil_of_le (by omega)] at is; cases is
    rw [List.drop_eq_getElem_cons inside, List.map_cons, List.cons.injEq] at is
    rw [cpu.rounds.merge_envelopes_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp; omega)] at run
    obtain ⟨e, here, run⟩ := bound run
    have here := slice_is here
    rw [List.getElem?_eq_getElem inside, is.1] at here
    cases here
    obtain ⟨⟨r, w₁⟩, one, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok u =>
    cases same branch
    dsimp only at run
    obtain ⟨next, inc, run⟩ := bound run
    obtain ⟨n, mem, id, alone, l, puts, X₁, kin⟩ := merged_envelope push X one
    obtain ⟨z, Z, kin', all, every⟩ := ih X₁ (by rw [step_is inc]; exact is.2) run
    refine ⟨z, Z, kin.trans kin', fun m mem' => ?_, fun g mem' => ?_⟩
    · have enters := all m (by rw [kin.2]; exact mem')
      by_cases eq : m = n
      · subst eq
        rw [put_self] at enters
        rw [List.filter_cons_of_pos (by simpa using id.symm)]
        exact .cons puts enters
      · rw [put_other eq] at enters
        rw [List.filter_cons_of_neg (fun is => eq (alone m mem' (of_decide_eq_true is).symm))]
        exact enters
    · rcases List.mem_cons.mp mem' with rfl | mem'
      · exact ⟨n, mem, id⟩
      · rw [← kin.2]; exact every g mem'

/-! ## The batch -/

/-- The end of `merge_batch`: the emptied batch goes back, and the worker counts. -/
def finish (L : cpu.rounds.WorkerLinks T) (state1 : cpu.rounds.Worker H M) (links1 : T) (batch : cpu.rounds.Batch) (started : U64) :
    Result (core.result.Result Unit scalar.ExecutionError × cpu.rounds.Worker H M × T) := do
  let (b, links2) ← L.emptied links1 batch
  let o ← cpu.rounds.Outgoing.keep state1.outgoing b
  let i ← state1.merged + 1#u64
  let i1 ← state1.counters.batches_merged + 1#u64
  let (i2, links3) ← L.now links2
  let i3 ← i2 - started
  let i4 ← state1.counters.merge_ns + i3
  let b1 := core.option.Option.is_none state1.command
  if b1
  then
    let i5 ← state1.counters.early_batches + 1#u64
    ok (core.result.Result.Ok (),
      { state1 with
          outgoing := o,
          counters := { state1.counters with batches_merged := i1, early_batches := i5, merge_ns := i4 },
          merged := i }, links3)
  else
    ok (core.result.Result.Ok (),
      { state1 with outgoing := o, counters := { state1.counters with batches_merged := i1, merge_ns := i4 }, merged := i }, links3)

/-- The batches of the worker are empty. -/
def Clear (o : cpu.rounds.Outgoing) : Prop := ∀ b ∈ o.batches.val ++ o.spare.val, b.envelopes.val = [] ∧ sprayed b = [] ∧ telemetry b = []

theorem finished {L : cpu.rounds.WorkerLinks T} {out said} (links : Links L out said) {t t' : T} {b : cpu.rounds.Batch} {n : U64}
    (run : finish L w t b n = ok (.Ok (), w', t')) :
    (Clear w.outgoing → sprayed b = [] ∧ telemetry b = [] → Clear w'.outgoing) ∧ out t' = out t ∧ said t' = said t ∧ w'.merged.val = w.merged.val + 1 ∧ w'.outgoing.batches = w.outgoing.batches ∧
      w' = { w with outgoing := w'.outgoing, counters := w'.counters, merged := w'.merged } := by
  obtain ⟨⟨b₁, t₁⟩, back, run⟩ := bound run
  dsimp only at run
  obtain ⟨o, keep, run⟩ := bound run
  obtain ⟨i, inc, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨_, t₂⟩, now, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨nil, side, out₁, said₁⟩ := links.emptied back
  obtain ⟨out₂, said₂⟩ := links.now now
  obtain ⟨batches, spare⟩ := keep_is keep
  have clear' (clear : Clear w.outgoing) (empty : sprayed b = [] ∧ telemetry b = []) : Clear o := fun e mem => by
    rw [batches] at mem
    rcases spare with is | is <;> rw [is] at mem
    · exact clear e mem
    · rw [← List.append_assoc] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact clear e mem
      · cases List.mem_singleton.mp mem
        exact ⟨nil, by unfold RoundProof.sprayed; rw [side]; exact empty.1, by unfold telemetry; rw [side]; exact empty.2⟩
  have more : i.val = w.merged.val + 1 := by
    have := UScalar.add_equiv w.merged 1#u64
    rw [inc] at this; simpa using this.2.1
  split at run
  · obtain ⟨_, _, run⟩ := bound run
    cases same run
    exact ⟨clear', out₂.trans out₁, said₂.trans said₁, more, batches, rfl⟩
  · cases same run
    exact ⟨clear', out₂.trans out₁, said₂.trans said₁, more, batches, rfl⟩

/-- The choices of the messages for one LP. -/
theorem picked_for (n : event.NodeId) (fs : List Mail) :
    ((fs.filterMap fun f => f.choice.map fun e => (f.event.target, (⟨e.payload, e.value⟩ : spray.SprayPacketChoice))).filter (·.1 = n)).map entry =
      (fs.filter fun f => f.event.target = n).filterMap Mail.choice := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.filterMap_cons]
    by_cases is : f.event.target = n
    · rw [List.filter_cons_of_pos (by simpa using is), List.filterMap_cons]
      cases h : f.choice with
      | none => simpa using ih
      | some e => simp only [Option.map_some]; rw [List.filter_cons_of_pos (by simpa using is), List.map_cons, ih]; rfl
    · rw [List.filter_cons_of_neg (by simpa using is)]
      cases h : f.choice with
      | none => simpa using ih
      | some e => simp only [Option.map_some]; rw [List.filter_cons_of_neg (by simpa using is), ih]

/-- The records of the messages for one LP. -/
theorem noted_for (n : event.NodeId) : ∀ {fs : List Mail}, (∀ f ∈ fs, f.Addressed) →
    (fs.filterMap Mail.record).filter (·.target = n) = (fs.filter fun f => f.event.target = n).filterMap Mail.record
  | [], _ => rfl
  | f :: fs, fit => by
    have ⟨own, others⟩ := List.forall_mem_cons.mp fit
    have rest := noted_for n others
    cases is : f.record with
    | none =>
      rw [List.filterMap_cons_none is, rest]
      by_cases mine : f.event.target = n
      · rw [List.filter_cons_of_pos (by simpa using mine), List.filterMap_cons_none is]
      · rw [List.filter_cons_of_neg (by simpa using mine)]
    | some r =>
      rw [List.filterMap_cons_some is]
      by_cases mine : f.event.target = n
      · rw [List.filter_cons_of_pos (by simpa [own r is] using mine), List.filter_cons_of_pos (by simpa using mine), List.filterMap_cons_some is, rest]
      · rw [List.filter_cons_of_neg (by simpa [own r is] using mine), List.filter_cons_of_neg (by simpa using mine), rest]

/-- **`merge_batch` merges the messages of a batch.** -/
theorem merge_batch : MergeBatch (T := T) c p HPCC S := by
  intro L out said w w' x pin b fs past t t' push links holds carries plain still run
  obtain ⟨X, buffers, clear⟩ := holds_iff.mp holds
  obtain ⟨envelopes, ⟨telemetry', fit⟩, choices⟩ := carries
  obtain ⟨⟨n, t₁⟩, now, run⟩ := bound run
  obtain ⟨out₁, said₁⟩ := links.now now
  dsimp only at run
  -- the records, the choices, the envelopes and the end
  have all {w₁ w₂ : cpu.rounds.Worker H M} {y : Node → Seat} {b' : cpu.rounds.Batch} (Y : Seats c p w₁ y pin) (kin : Kin w w₁)
      (chosen : ∀ n ∈ nodes w, (y n).events = (x n).events ∧ ∃ l, Noted ((telemetry b).filter (·.target = n.id)).reverse (x n).state l ∧
        Chosen (((sprayed b).filter (·.1 = n.id)).map entry).reverse l (y n).state)
      (envs : cpu.rounds.merge_envelopes_loop c.store.heap c.store.map c.search.ops w₁ b.envelopes.deref past p 0#usize = ok (.Ok (), w₂))
      (empty : sprayed b' = [] ∧ telemetry b' = []) (fin : finish L w₂ t₁ b' n = ok (.Ok (), w', t')) :
      ∃ z : Node → Seat, (∀ lp ∈ w.lps.val, Merge c.marks (fs.filter fun f => f.event.target = lp.node.id) (x lp.node) (z lp.node)) ∧
        Holds c p w' z pin ∧ out t' = out t ∧ said t' = said t ∧ (∀ f ∈ fs, ∃ lp ∈ w.lps.val, lp.node.id = f.event.target) ∧
        Stays w w' ∧ w'.past_ns = w.past_ns ∧ w'.round = w.round ∧ w'.merged.val = w.merged.val + 1 ∧ w'.command = w.command := by
    obtain ⟨z, Z, kin₂, enters, every⟩ := merged_envelopes push Y (by simpa [alloc.vec.Vec.deref] using envelopes) envs
    have kin' := kin.trans kin₂
    have eq := kin'.1
    obtain ⟨clear', out₂, said₂, more, batches, is⟩ := finished links fin
    refine ⟨z, fun lp mem => ?_, holds_iff.mpr ⟨?_, ?_, clear' (by rw [eq]; exact clear) empty⟩, out₂.trans out₁, said₂.trans said₁, fun f mem => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · have mem : lp.node ∈ nodes w := List.mem_map_of_mem mem
      obtain ⟨events, l, noted, chosen⟩ := chosen _ mem
      refine ⟨_, l, (List.reverse_perm _).trans (by rw [← noted_for _ fit]; exact telemetry'.filter _), noted, _, _, ?_, chosen, ?_⟩
      · refine (List.reverse_perm _).trans ?_
        rw [← picked_for]
        exact (choices.filter _).map _
      · rw [← events]; exact enters _ (by rw [kin.2]; exact mem)
    · rw [is]; exact ⟨Z.lps, Z.index⟩
    · rw [is, eq]; exact buffers
    · obtain ⟨n, mem, id⟩ := every f mem
      rw [kin.2] at mem
      obtain ⟨lp, mem₁, rfl⟩ := List.mem_map.mp mem
      exact ⟨lp, mem₁, id⟩
    · rw [is, eq]
    · rw [is]; exact kin'.2
    · rw [batches, eq]
    · rw [is, eq]
    · rw [is, eq]
    · rw [is, eq]
    · rw [more, eq]
    · rw [is, eq]
  have none' (no : sprayed b = []) (no' : telemetry b = []) : ∀ n ∈ nodes w, (x n).events = (x n).events ∧ ∃ l, Noted ((telemetry b).filter (·.target = n.id)).reverse (x n).state l ∧
      Chosen (((sprayed b).filter (·.1 = n.id)).map entry).reverse l (x n).state := fun n _ => ⟨rfl, (x n).state, by rw [no']; exact .nil _, by rw [no]; exact .nil _⟩
  have one {α : Type} (A B : α) : (if HPCC then A else if S then A else B) = if (HPCC || S) = true then A else B := by cases HPCC <;> cases S <;> rfl
  simp only [uncurry] at run
  rw [one] at run
  by_cases on : (HPCC || S) = true
  · rw [ite_eq_left on] at run
    cases side : b.side with
    | none =>
      simp only [side] at run
      obtain ⟨⟨r, w₂⟩, envs, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok u =>
      cases same branch
      have no : sprayed b = [] := by unfold RoundProof.sprayed; rw [side]; rfl
      have no' : telemetry b = [] := by unfold telemetry; rw [side]; rfl
      exact all X ⟨rfl, rfl⟩ (none' no no') envs ⟨no, no'⟩ run
    | some s =>
      simp only [side] at run
      obtain ⟨⟨r, w₁, v⟩, records, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok u =>
      cases same branch
      obtain ⟨y, Y, kin, nil, noted, _⟩ := merged_telemetry X records
      dsimp only at run
      obtain ⟨⟨r, w₂, v₁⟩, choose, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok u =>
      cases same branch
      dsimp only at run
      obtain ⟨⟨r, w₃⟩, envs, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok u =>
      cases same branch
      obtain ⟨z, Z, kin₁, nil₁, chosen⟩ := merged_choices Y choose
      refine all (b' := { b with side := some { spray := v₁, hpcc := v } }) Z (kin.trans kin₁) (fun n mem => ?_) envs ⟨nil₁, nil⟩ run
      obtain ⟨events, noted⟩ := noted n mem
      obtain ⟨events₁, chosen⟩ := chosen n (by rw [kin.2]; exact mem)
      refine ⟨events₁.trans events, (y n).state, ?_, ?_⟩
      · unfold telemetry; rw [side]; exact noted
      · unfold RoundProof.sprayed; rw [side]; exact chosen
  · rw [ite_eq_right on] at run
    obtain ⟨off, off'⟩ : HPCC = false ∧ S = false := by simpa using on
    obtain ⟨⟨r, w₂⟩, envs, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok u =>
    cases same branch
    exact all X ⟨rfl, rfl⟩ (none' (plain off') (still off)) envs ⟨plain off', still off⟩ run

end RoundCode
