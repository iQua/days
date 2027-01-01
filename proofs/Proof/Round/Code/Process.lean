import Proof.Round.Shipped
import Proof.Round.Code.Events
import Proof.Round.Code.Small
import Proof.Round.Code.Tables
import Proof.Round.Code.Records
import Proof.Round.Code.Outbox
import Proof.Round.Code.Suited
import Proof.Dispatch.Library

/-! # The event loop of one process

`run_process` handles the due events of one LP. Each pass is one `Turn`: `call` runs the handler, `withdraw_timers` removes the replaced timers,
and `place_children` puts the children into the event list or into the batches. A child that continues its parent does not enter the list. It is
less than every key there, so it is the first event of the seat, and the next pass takes it.

The SACK blocks of a child go straight into its batch. In a run with HPCC the records of all passes stay in the outbox until the end. Then
`place_telemetry` puts them into the batches, where their messages are already. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Completion (bound same)

variable {H M A : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {HPCC S PORTS : Bool} {s s' : fel.FutureEvents H M} {es : List Event}

/-! ## The event list -/

theorem lists_iff : Lists c s es ↔ Holding (c.store.small c.marks s) es := by
  have timers (h : Shape (c.store.small c.marks s)) (perm : (c.store.small c.marks s).contents.Perm es) :
      ((es.filter fun e => e.kind = .retransmissionTimeout).map Event.key).Nodup ↔ ((c.store.small c.marks s).timers.map Event.key).Nodup := by
    refine (((perm.filter _).map _).symm.nodup_iff).trans ?_
    rw [small_flat, List.filter_append, List.filter_eq_nil_iff.mpr (fun e mem => by simpa using (h.current e mem).1),
      List.filter_eq_self.mpr (fun e mem => by simpa using (h.timeout e mem).1), List.nil_append]
  exact ⟨fun ⟨a, b, d, e⟩ => ⟨a, b, (timers a d).mp e, d⟩, fun ⟨a, b, d, e⟩ => ⟨a, b, e, (timers a e).mpr d⟩⟩

theorem withdraw_names (t : scalar.SupersededTimer) : withdraw t es = es.eraseP fun e => Names t e := by
  unfold withdraw Names; congr

/-- The loop removes the last timer first. -/
theorem withdrawn : ∀ {v : alloc.vec.Vec scalar.SupersededTimer} {s es v'}, Lists c s es →
    cpu.rounds.withdraw_timers_loop c.search.ops v s = ok (.Ok (), s', v') → Lists c s' (v.val.foldr withdraw es) ∧ v'.val = [] := by
  intro v
  generalize size : v.val.length = k
  induction k generalizing v with
  | zero =>
    intro s es v' K run
    rw [cpu.rounds.withdraw_timers_loop.eq_def] at run
    obtain ⟨⟨o, w⟩, pop, run⟩ := bound run
    cases o with
    | some t => rw [popped pop] at size; simp at size
    | none => cases same run; obtain ⟨a, b⟩ := popped_none pop; rw [a]; exact ⟨K, b⟩
  | succ k ih =>
    intro s es v' K run
    rw [cpu.rounds.withdraw_timers_loop.eq_def] at run
    obtain ⟨⟨o, w⟩, pop, run⟩ := bound run
    cases o with
    | none => rw [(popped_none pop).1] at size; simp at size
    | some t =>
      have split := popped pop
      obtain ⟨⟨r, s₁⟩, gone, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok x =>
        cases same branch
        have K' := lists_iff.mpr (removes c.search (lists_iff.mp K) gone)
        rw [← withdraw_names] at K'
        obtain ⟨done, nil⟩ := ih (by rw [split] at size; simpa using size) K' run
        exact ⟨by rw [split, List.foldr_append]; exact done, nil⟩

/-! ## The messages in the batches -/

/-- Worker `i` owns the LP that the message goes to. -/
def To (p : cpu.StaticPlacement) (i : Nat) (f : Mail) : Prop := ∃ o t, cpu.rounds.owner_of p f.event.target = ok (.Ok (o, t)) ∧ o.val = i

noncomputable instance (i : Nat) : DecidablePred (To p i) := fun _ => Classical.propDecidable _

/-- **The batches hold the messages `fs`**, each the messages for its owner in their order. -/
structure Filled (p : cpu.StaticPlacement) (o : cpu.rounds.Outgoing) (fs : List Mail) : Prop where
  carries : ∀ i b, o.batches.val[i]? = some b → Carries b (fs.filter fun f => To p i f)
  inside : ∀ f ∈ fs, ∃ i, i < o.batches.val.length ∧ To p i f
  least : Soonest o.least_ns fun t => ∃ f ∈ fs, f.event.key.time_ns.val = t
  spare : ∀ b ∈ o.spare.val, b.envelopes.val = [] ∧ sprayed b = [] ∧ telemetry b = [] ∧ RoundProof.options b = []

theorem To.one {i j : Nat} {f : Mail} (a : To p i f) (b : To p j f) : i = j := by
  obtain ⟨o, t, run, rfl⟩ := a
  obtain ⟨o', t', run', rfl⟩ := b
  cases same (run.symm.trans run'); rfl

/-- The envelope of the message `f`, its choice and its SACK blocks enter the batch of the owner. -/
theorem Filled.send {o o₁ o' : cpu.rounds.Outgoing} {fs : List Mail} {f : Mail} {i : Usize} {b b₁ : cpu.rounds.Batch} (F : Filled p o fs)
    (own : To p i.val f) (none' : f.record = none) (here : o.batches.val[i.val]? = some b) (envelopes : b₁.envelopes = b.envelopes) (calm : telemetry b₁ = telemetry b)
    (choices : sprayed b₁ = sprayed b ++ (f.choice.map fun e => (f.event.target, (⟨e.payload, e.value⟩ : spray.SprayPacketChoice))).toList)
    (blocks : RoundProof.options b₁ = RoundProof.options b ++ (f.option.map fun r => (f.event.target, f.event.payload, r)).toList)
    (batches : o₁.batches.val = o.batches.val.set i.val b₁) (spare : o₁.spare = o.spare) (least : o₁.least_ns = o.least_ns)
    (put : cpu.rounds.Outgoing.put o₁ i ⟨f.event, f.packet⟩ = ok o') : Filled p o' (fs ++ [f]) ∧ o'.batches.val.length = o.batches.val.length := by
  obtain ⟨b₂, v, at', isV, now, spare', early⟩ := put_is put
  have inside := (List.getElem?_eq_some_iff.mp here).1
  rw [batches, List.getElem?_set_self inside] at at'
  cases at'
  have len : o'.batches.val.length = o.batches.val.length := by rw [now, batches]; simp
  refine ⟨⟨fun j b' at' => ?_, fun g mem => ?_, ?_, by rw [spare', spare]; exact F.spare⟩, len⟩
  · rw [now, batches, List.set_set] at at'
    by_cases mine : i.val = j
    · subst mine
      rw [List.getElem?_set_self inside] at at'
      cases at'
      obtain ⟨one, ⟨two, fit⟩, three, four⟩ := F.carries _ b here
      have new : ((fs ++ [f]).filter fun f => To p i.val f) = (fs.filter fun f => To p i.val f) ++ [f] := by simp [List.filter_append, own]
      rw [new]
      refine ⟨by rw [isV, envelopes, one]; simp, ⟨by rw [List.filterMap_append]; exact (List.Perm.of_eq calm).trans (by simpa [none'] using two), fun g mem => ?_⟩, ?_, ?_⟩
      · rcases List.mem_append.mp mem with mem | mem
        · exact fit g mem
        · cases List.mem_singleton.mp mem; intro r is; rw [none'] at is; cases is
      · rw [List.filterMap_append]
        refine (List.Perm.of_eq choices).trans (three.append (List.Perm.of_eq ?_))
        cases h : f.choice <;> simp [h]
      · rw [List.filterMap_append]
        refine (List.Perm.of_eq blocks).trans (four.append (List.Perm.of_eq ?_))
        cases h : f.option <;> simp [h]
    · rw [List.getElem?_set_ne mine] at at'
      have new : ((fs ++ [f]).filter fun f => To p j f) = fs.filter fun f => To p j f := by
        rw [List.filter_append, List.filter_cons_of_neg (by simpa using fun other => mine (own.one other)), List.filter_nil, List.append_nil]
      rw [new]; exact F.carries j b' at'
  · rw [len]
    rcases List.mem_append.mp mem with mem | mem
    · exact F.inside g mem
    · cases List.mem_singleton.mp mem; exact ⟨i.val, inside, own⟩
  · rw [least] at early
    have : Soonest (some f.event.key.time_ns) fun t => f.event.key.time_ns.val = t := ⟨rfl, fun u h => le_of_eq h⟩
    refine (earlier_is F.least this early).congr fun t => ?_
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim (fun ⟨g, mem, is⟩ => ⟨g, .inl mem, is⟩) fun is => ⟨f, .inr rfl, is⟩,
      fun ⟨g, mem, is⟩ => mem.elim (fun mem => .inl ⟨g, mem, is⟩) fun mem => .inr (mem ▸ is)⟩

/-! ## The children -/

theorem node_is {a b : event.NodeId} {k : Bool} (run : event.NodeId.Insts.CoreCmpPartialEqNodeId.eq a b = ok k) : k = decide (a = b) := (same run).symm
theorem packet_is {a b : event.PayloadId} {k : Bool} (run : event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq a b = ok k) : k = decide (a = b) := (same run).symm

-- Between the optional SACK write and the optional path choice, only the row was added.
private def WithBlocks (o o₁ : cpu.rounds.Outgoing) (i : Usize) (b : Raw) (row : Option image.SackReply) : Prop :=
  ∀ a, o₁.batches.val[i.val]? = some a → ∃ old, o.batches.val[i.val]? = some old ∧
    a.envelopes = old.envelopes ∧ telemetry a = telemetry old ∧ sprayed a = sprayed old ∧
    RoundProof.options a = RoundProof.options old ++ (row.map fun r => (b.target, b.payload, r)).toList ∧
    o₁.batches.val = o.batches.val.set i.val a ∧ o₁.spare = o.spare ∧ o₁.least_ns = o.least_ns

private def addPath (o : cpu.rounds.Outgoing) (i : Usize) (b : Raw) (v : Option U32) : Result cpu.rounds.Outgoing := do
  match v with
  | none => ok o
  | some value =>
    let (sd, back) ← cpu.rounds.Outgoing.side o i
    let choices ← alloc.vec.Vec.push sd.spray (b.target, ⟨b.payload, value⟩)
    ok (back { sd with spray := choices })

/-- After the SACK write, a choice goes into the very same batch as the envelope. -/
private theorem send_path {o o₁ o₂ o' : cpu.rounds.Outgoing} {i slot : Usize} {b : Raw} {d : Packet}
    {row : Option image.SackReply} {v : Option U32} {fs : List Mail} (F : Filled p o fs)
    (own : cpu.rounds.owner_of p b.target = ok (.Ok (i, slot))) (added : WithBlocks o o₁ i b row)
    (side : addPath o₁ i b v = ok o₂) (put : cpu.rounds.Outgoing.put o₂ i ⟨b, d⟩ = ok o') :
    Filled p o' (fs ++ [⟨b, d, v.map (fun u => ⟨b.payload, u⟩), none, row⟩]) ∧ o'.batches.val.length = o.batches.val.length := by
  cases v with
  | none =>
    cases same side
    obtain ⟨a, _, here, _⟩ := put_is put
    obtain ⟨old, here, env, calm, choices, blocks, batches, spare, least⟩ := added a here
    exact F.send (f := ⟨b, d, none, none, row⟩) ⟨i, slot, own, rfl⟩ rfl here env calm (by simpa using choices) blocks batches spare least put
  | some v =>
    obtain ⟨⟨sd, back⟩, make, run⟩ := bound side
    obtain ⟨cs, push, run⟩ := bound run
    cases same run
    obtain ⟨a, here, spray, get, back⟩ := side_is make
    obtain ⟨old, here, env, calm, choices, blocks, batches, spare, least⟩ := added a here
    obtain ⟨now, spare', least'⟩ := back { sd with spray := cs }
    obtain ⟨records, rows⟩ := feedback_is get cs
    refine F.send (f := ⟨b, d, some ⟨b.payload, v⟩, none, row⟩) (b₁ := { a with side := some { sd with spray := cs } })
      ⟨i, slot, own, rfl⟩ rfl here env (records.trans calm) ?_ (rows.trans blocks) ?_ (spare'.trans spare) (least'.trans least) put
    · change cs.val = _
      rw [push_is push, spray, ← choices]; rfl
    · rw [now, batches, List.set_set]

/-- The worker reads the packet kind only on the path with port options. -/
private theorem test_row {α : Type} (ports : Bool) (kind : image.PacketKind) (yes no : Result α) :
    (if ports then do
       let carries ← scalar.sack.carries_option kind
       if carries then yes else no
     else no) = (if ports && HostArm.SackTable.carries kind then yes else no) := by
  rw [HostArm.SackTable.carries_eq]
  cases ports <;> simp [bind_ok]

/-- `send_child` hands over the packet. Only the enabled path takes a reply row. -/
theorem sent {lp lp' : cpu.CpuLp H M} {b : event.Event} {kept : Option event.PayloadId} {o o' : cpu.rounds.Outgoing} {fs : List Mail} (F : Filled p o fs)
    (run : cpu.rounds.send_child S PORTS c.store.heap c.store.map c.search.ops lp b kept p o = ok (.Ok (), lp', o')) :
    ∃ d ps e row l, scalar.residency.hand_over StoreProof.shippedStore lp.transitions.packets b.payload (kept = some b.payload) = ok (.Ok d, ps) ∧
      lp' = { lp with transitions := l } ∧
      (if S then Listed lp.transitions → e = picked lp.transitions.spray b.payload.val else e = none) ∧
      Takes PORTS lp.node { lp.transitions with packets := ps } [⟨b, d, e, none, row⟩] l ∧
      Filled p o' (fs ++ [⟨b, d, e, none, row⟩]) ∧ o'.batches.val.length = o.batches.val.length := by
  obtain ⟨⟨b', keep'⟩, keep, run⟩ := bound run
  have is : b' = b ∧ keep' = decide (kept = some b.payload) := by
    cases kept with
    | none => cases same keep; simp
    | some q =>
      obtain ⟨k, eq, keep⟩ := bound keep
      cases same keep
      exact ⟨rfl, by rw [packet_is eq]; simp⟩
  obtain ⟨rfl, rfl⟩ := is
  obtain ⟨⟨r, ts⟩, hand, run⟩ := bound run
  obtain ⟨⟨r', ps⟩, give, keep⟩ := bound hand
  cases same keep
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok d =>
  cases same branch
  dsimp only at run
  obtain ⟨r, own, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok v =>
  obtain ⟨i, slot⟩ := v
  cases same branch
  simp only [uncurry, test_row] at run
  -- Both branches end by adding the optional choice and then the envelope.
  obtain ⟨l, row, o₁, o₂, v, rfl, take, added, get, side, put⟩ :
      ∃ l row o₁ o₂ v, lp' = { lp with transitions := l } ∧
        (∀ e, Takes PORTS lp.node { lp.transitions with packets := ps } [⟨b', d, e, none, row⟩] l) ∧
        WithBlocks o o₁ i b' row ∧
        (if S then scalar.TransitionState.spray_packet_choice lp.transitions b'.payload = ok v else v = none) ∧
        addPath o₁ i b' v = ok o₂ ∧ cpu.rounds.Outgoing.put o₂ i ⟨b', d⟩ = ok o' := by
    cases testKind : (PORTS && HostArm.SackTable.carries d.kind) with
    | false =>
      rw [testKind] at run
      obtain ⟨⟨ts, o₂⟩, choice, run⟩ := bound run
      obtain ⟨_, put, run⟩ := bound run
      cases same run
      have added : WithBlocks o o i b' none := fun a h => ⟨a, h, rfl, rfl, rfl, (List.append_nil _).symm, (set_same h).symm, rfl, rfl⟩
      have take (e) : Takes PORTS lp.node { lp.transitions with packets := ps } [⟨b', d, e, none, none⟩] { lp.transitions with packets := ps } :=
        .keep testKind rfl (.nil _)
      cases S with
      | false =>
        cases same choice
        exact ⟨_, none, o, o, none, rfl, take, added, rfl, rfl, put⟩
      | true =>
        simp only [ite_true] at choice
        obtain ⟨v, get, choice⟩ := bound choice
        obtain ⟨_, side, choice⟩ := bound choice
        cases same choice
        exact ⟨_, none, o, _, v, rfl, take, added, get, side, put⟩
    | true =>
      rw [testKind] at run
      obtain ⟨⟨kind, bit⟩, check, run⟩ := bound run
      have pair : kind = d.kind ∧ bit = HostArm.SackTable.bitmap d.kind := by
        cases h : d.kind <;> rw [h] at check <;> cases same check <;> exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := pair
      obtain ⟨⟨r, l⟩, take, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok row =>
      cases same branch
      obtain ⟨⟨sd, back⟩, make, run⟩ := bound run
      obtain ⟨f, push, run⟩ := bound run
      obtain ⟨⟨ts, o₂⟩, choice, run⟩ := bound run
      obtain ⟨_, put, run⟩ := bound run
      cases same run
      let o₁ := back { sd with feedback := f }
      have added : WithBlocks o o₁ i b' (some row) := by
        obtain ⟨a, here, spray, get, write⟩ := side_is make
        obtain ⟨batches, spare, least⟩ := write { sd with feedback := f }
        obtain ⟨calm, blocks⟩ := pushed_sack get push sd.spray
        intro a' now
        rw [show o₁.batches.val = _ from batches, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at now
        cases now
        exact ⟨a, here, rfl, calm, spray, blocks, batches, spare, least⟩
      have own (e) : Takes PORTS lp.node { lp.transitions with packets := ps } [⟨b', d, e, none, some row⟩] l :=
        .take testKind rfl take (.nil _)
      cases S with
      | false =>
        cases same choice
        exact ⟨l, some row, o₁, o₁, none, rfl, own, added, rfl, rfl, put⟩
      | true =>
        simp only [ite_true] at choice
        obtain ⟨v, get, choice⟩ := bound choice
        obtain ⟨_, side, choice⟩ := bound choice
        cases same choice
        have eq : l.spray = lp.transitions.spray := (take_tables take).2.1
        unfold scalar.TransitionState.spray_packet_choice at get
        rw [eq] at get
        exact ⟨l, some row, o₁, _, v, rfl, own, added, get, side, put⟩
  refine ⟨d, ps, v.map (fun u => ⟨b'.payload, u⟩), row, l, give, rfl, ?_, take _, send_path F own added side put⟩
  cases S with
  | true => exact fun inv => (chosen (l := lp.transitions) get inv).symm
  | false => have h : v = none := get; rw [h]; rfl

/-- The LP keeps its node and its pinned packets. -/
def Stay (lp lp' : cpu.CpuLp H M) : Prop := lp'.node = lp.node ∧ lp'.pinned_packets = lp.pinned_packets

/-- The next handovers read only the packets and path choices. A preceding take can wait
    until after these handovers, still before the takes of their own SACK rows. -/
theorem hands_before_take {kept : Option event.PayloadId} {n : Node} {q bit row} {l₀ l l' : State} {bs fs}
    (take : scalar.sack.TransitionState.take_sack l₀ n q bit = ok (.Ok row, l')) (hands : Hands S kept l' bs fs l) :
    ∃ z, Hands S kept l₀ bs fs z ∧ scalar.sack.TransitionState.take_sack z n q bit = ok (.Ok row, l) := by
  induction hands generalizing l₀ with
  | nil => exact ⟨_, .nil _, take⟩
  | @cons a b _ _ ps _ _ _ _ _ hand choice _ ih =>
    obtain ⟨packets, spray, again⟩ := take_tables take
    obtain ⟨z, rest, last⟩ := ih (again ps)
    rw [packets] at hand
    unfold Listed at choice
    rw [spray] at choice
    exact ⟨z, .cons hand choice rest, last⟩

private theorem place_first {kept : Option event.PayloadId} {n : Node} {l₀ l₁ l₂ l : State} {bs f fs}
    (first : Takes PORTS n l₀ [f] l₁) (hands : Hands S kept l₁ bs fs l₂) (takes : Takes PORTS n l₂ fs l) :
    ∃ z, Hands S kept l₀ bs fs z ∧ Takes PORTS n z (f :: fs) l := by
  cases first with
  | keep other empty rest =>
    cases rest
    exact ⟨_, hands, .keep other empty takes⟩
  | take is own run rest =>
    cases rest
    obtain ⟨z, before, last⟩ := hands_before_take run hands
    exact ⟨z, before, .take is own last takes⟩

/-- **`place_children` puts the children into the event list or into messages.** The messages have no records yet. -/
theorem placed (push : Pushes c) {children v' : alloc.vec.Vec event.Event} {kept : Option event.PayloadId} :
    ∀ {lp lp' : cpu.CpuLp H M} {es o o' gs read}, Lists c lp.futures es → Filled p o gs →
    cpu.rounds.place_children_loop (cpu.CpuLp.Insts.Days_executorCpuRoundsChildren S PORTS c.store.heap c.store.map c.search.ops) lp children kept p o read =
      ok (.Ok (), lp', v', o') →
    ∃ fs l, Hands S kept lp.transitions ((children.val.drop read.val).filter fun b => b.target ≠ lp.node.id) fs l ∧
      Takes PORTS lp.node l fs lp'.transitions ∧
      Lists c lp'.futures (insertEvents (((children.val.drop read.val).filter fun b => b.target = lp.node.id).map (project c.marks)) es) ∧
      Filled p o' (gs ++ fs) ∧ o'.batches.val.length = o.batches.val.length ∧ v'.val = [] ∧ (∀ f ∈ fs, f.record = none) ∧ Stay lp lp' := by
  intro lp lp' es o o' gs read
  generalize size : children.val.length - read.val = k
  induction k generalizing lp es o gs read with
  | zero =>
    intro K F run
    rw [cpu.rounds.place_children_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_right (by simp; omega)] at run
    obtain ⟨v, clear, run⟩ := bound run
    cases same run; cases same clear
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨[], _, .nil _, .nil _, K, by rw [List.append_nil]; exact F, rfl, rfl, by simp, rfl, rfl⟩
  | succ k ih =>
    intro K F run
    rw [cpu.rounds.place_children_loop.eq_def] at run
    dsimp only at run
    rw [ite_eq_left (by simp; omega)] at run
    obtain ⟨b, here, run⟩ := bound run
    have here := read_is here
    have split : children.val.drop read.val = b :: children.val.drop (read.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), (List.getElem?_eq_some_iff.mp here).2]
    obtain ⟨⟨r, lp₁, o₁⟩, place, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok u =>
    cases same branch
    dsimp only at run
    obtain ⟨next, inc, run⟩ := bound run
    have inc := step_is inc
    obtain ⟨k₁, eq, place⟩ := bound place
    have eq := node_is eq
    rw [split]
    by_cases mine : b.target = lp.node.id
    · rw [eq, ite_eq_left (by simpa using mine)] at place
      obtain ⟨⟨r, fe⟩, put, place⟩ := bound place
      cases same place
      have K' := lists_iff.mpr (inserts push (lists_iff.mp K) put)
      obtain ⟨fs, l, hands, takes, lists, rest⟩ := ih (by omega) (lp := { lp with futures := fe }) K' F run
      rw [inc] at hands lists
      refine ⟨fs, l, ?_, takes, ?_, rest⟩
      · rw [List.filter_cons_of_neg (by simp [mine])]; exact hands
      · rw [List.filter_cons_of_pos (by simp [mine])]; exact lists
    · rw [eq, ite_eq_right (by simpa using mine)] at place
      obtain ⟨d, ps, e, row, l, hand, rfl, choice, first, F', len⟩ := sent F place
      obtain ⟨fs, _, hands, takes, lists, F', len', clear, none', stay⟩ := ih (by omega) (lp := { lp with transitions := l }) K F' run
      rw [inc] at hands lists
      obtain ⟨z, hands, takes⟩ := place_first first hands takes
      refine ⟨⟨b, d, e, none, row⟩ :: fs, z, ?_, takes, ?_, by rw [List.append_assoc] at F'; exact F', len'.trans len, clear, List.forall_mem_cons.mpr ⟨rfl, none'⟩, stay⟩
      · rw [List.filter_cons_of_pos (by simp [mine])]; exact .cons hand choice hands
      · rw [List.filter_cons_of_neg (by simp [mine])]; exact lists

/-! ## The records of the messages -/

/-- The message without its record. -/
def bare (f : Mail) : Mail := { f with record := none }

theorem bare_same {fs : List Mail} (none' : ∀ f ∈ fs, f.record = none) : fs.map bare = fs := by
  refine (List.map_congr_left fun f mem => ?_).trans (List.map_id fs)
  obtain ⟨_, _, _, _, _⟩ := f
  cases none' _ mem; rfl

/-- `Hands` says nothing about records. -/
theorem hands_bare {kept : Option event.PayloadId} : ∀ {fs : List Mail} {l l' : State} {bs : List Raw}, Hands S kept l bs (fs.map bare) l' → Hands S kept l bs fs l'
  | [], _, _, _, H => by cases H; exact .nil _
  | ⟨_, _, _, _, _⟩ :: _, _, _, _, H => by cases H with | cons run choice rest => exact .cons run choice (hands_bare rest)

/-- Attaching the HPCC records keeps all SACK blocks with their events. -/
theorem takes_bare {n : Node} : ∀ {fs : List Mail} {l l' : State}, Takes PORTS n l (fs.map bare) l' → Takes PORTS n l fs l'
  | [], _, _, T => by cases T; exact .nil _
  | _ :: _, _, _, T => by
    cases T with
    | keep other empty rest => exact .keep other empty (takes_bare rest)
    | take is own run rest => exact .take is own run (takes_bare rest)

theorem hands_events {kept : Option event.PayloadId} {l l' : State} {bs : List Raw} {fs : List Mail} (H : Hands S kept l bs fs l') : fs.map Mail.event = bs := by
  induction H with
  | nil => rfl
  | cons _ _ _ ih => rw [List.map_cons, ih]

/-- A record goes to the first message for its LP. -/
theorem attached {r : scalar.hpcc.OutboundHpccInt} : ∀ {fs : List Mail}, (∀ f ∈ fs, f.record = none) → (∃ f ∈ fs, f.event.target = r.target) →
    ∃ hs : List Mail, hs.map bare = fs ∧ hs.filterMap Mail.record = [r] ∧ ∀ f ∈ hs, f.Addressed
  | [], _, there => by obtain ⟨_, mem, _⟩ := there; cases mem
  | f :: fs, none', there => by
    have ⟨own, others⟩ := List.forall_mem_cons.mp none'
    by_cases is : f.event.target = r.target
    · refine ⟨{ f with record := some r } :: fs, ?_, ?_, List.forall_mem_cons.mpr ⟨?_, fun g mem q some' => ?_⟩⟩
      · rw [List.map_cons, bare_same others]
        obtain ⟨_, _, _, _, _⟩ := f; cases own; rfl
      · rw [List.filterMap_cons]; simp [no_records others]
      · intro q some'; cases some'; exact is.symm
      · rw [others g mem] at some'; cases some'
    · obtain ⟨g, mem, eq⟩ := there
      obtain ⟨hs, one, two, three⟩ := attached others ⟨g, (List.mem_cons.mp mem).resolve_left (by rintro rfl; exact is eq), eq⟩
      refine ⟨f :: hs, ?_, ?_, List.forall_mem_cons.mpr ⟨fun q some' => ?_, three⟩⟩
      · rw [List.map_cons, one, bare_same (fs := [f]) (by simpa using own) |> List.cons.inj |>.1]
      · rw [List.filterMap_cons]; simp [own, two]
      · rw [own] at some'; cases some'

theorem goes_to {f : Mail} {r : scalar.hpcc.OutboundHpccInt} (fit : f.Addressed) (is : f.record = some r) (i : Nat) : Goes p i r ↔ To p i f := by
  unfold Goes To; rw [fit r is]

/-- The records of the messages for one owner. -/
theorem goes_for (i : Nat) : ∀ {fs : List Mail}, (∀ f ∈ fs, f.Addressed) →
    (fs.filterMap Mail.record).filter (fun r => Goes p i r) = (fs.filter fun f => To p i f).filterMap Mail.record
  | [], _ => rfl
  | f :: fs, fit => by
    have ⟨own, others⟩ := List.forall_mem_cons.mp fit
    have rest := goes_for i others
    cases is : f.record with
    | none =>
      rw [List.filterMap_cons_none is, rest]
      by_cases mine : To p i f
      · rw [List.filter_cons_of_pos (by simpa using mine), List.filterMap_cons_none is]
      · rw [List.filter_cons_of_neg (by simpa using mine)]
    | some r =>
      rw [List.filterMap_cons_some is]
      by_cases mine : To p i f
      · rw [List.filter_cons_of_pos (by simpa using (goes_to own is i).mpr mine), List.filter_cons_of_pos (by simpa using mine), List.filterMap_cons_some is, rest]
      · rw [List.filter_cons_of_neg (by simpa using fun g => mine ((goes_to own is i).mp g)), List.filter_cons_of_neg (by simpa using mine), rest]

/-- **The records of the outbox join their messages in the batches.** -/
theorem Filled.loaded {o o' : cpu.rounds.Outgoing} {gs hs : List Mail} {ms : List scalar.hpcc.OutboundHpccInt} (F : Filled p o (gs ++ hs.map bare)) (L : Loaded p ms o o')
    (perm : ms.Perm (hs.filterMap Mail.record)) (fit : ∀ f ∈ hs, f.Addressed) : Filled p o' (gs ++ hs) := by
  refine ⟨fun i b' at' => ?_, fun f mem => ?_, ?_, by rw [L.spare]; exact F.spare⟩
  · obtain ⟨b, here, env, choices, blocks, records⟩ := L.batch i b' at'
    obtain ⟨one, ⟨two, fit'⟩, three, four⟩ := F.carries i b here
    have part : (hs.map bare).filter (fun f => To p i f) = (hs.filter fun f => To p i f).map bare := List.filter_map ..
    rw [List.filter_append, part] at one two fit' three four
    rw [List.filter_append]
    refine ⟨?_, ⟨?_, fun f mem => ?_⟩, ?_, ?_⟩
    · rw [env, one]; simp [bare, Function.comp_def]
    · refine records.trans ((two.append (perm.filter _)).trans (List.Perm.of_eq ?_))
      rw [goes_for i fit, List.filterMap_append, List.filterMap_append, no_records (fs := (hs.filter fun f => To p i f).map bare) (by rintro _ mem; obtain ⟨g, _, rfl⟩ := List.mem_map.mp mem; rfl), List.append_nil]
    · rcases List.mem_append.mp mem with mem | mem
      · exact fit' f (List.mem_append_left _ mem)
      · exact fit f (List.mem_filter.mp mem).1
    · rw [choices]
      refine three.trans (List.Perm.of_eq ?_)
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_map]; rfl
    · rw [blocks]
      refine four.trans (List.Perm.of_eq ?_)
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_map]; rfl
  · rw [L.len]
    rcases List.mem_append.mp mem with mem | mem
    · exact F.inside f (List.mem_append_left _ mem)
    · exact F.inside (bare f) (List.mem_append_right _ (List.mem_map_of_mem mem))
  · rw [L.least]
    refine F.least.congr fun t => ?_
    simp only [List.mem_append, or_and_right, exists_or, List.mem_map, exists_exists_and_eq_and]
    rfl

/-! ## The call of the handler -/

/-- The buffers of the worker are empty. -/
def Empty (b : cpu.rounds.Buffers) : Prop := b.children.val = [] ∧ b.superseded.val = [] ∧ b.hpcc.val = []

/-- The call of a worker, with the records `rs` that it adds to the outbox. With HPCC the call puts at most one record there, and an arrival at the LP of
    this record is among the events. -/
def Runs (HPCC S W PORTS : Bool) (k : Node) (a : Raw) (l l' : State) (cs : alloc.vec.Vec event.Event) (rs : List scalar.hpcc.OutboundHpccInt) : Prop :=
  if HPCC then Posting S PORTS k a l l' cs.val rs ∧ (rs = [] ∨ ∃ r, rs = [r] ∧ Escorted k cs r) else Calls false S W PORTS k a l l' cs.val ∧ rs = []

/-- What `Suited` says about one LP. The flag for Swift is not set in a run with HPCC. -/
def Fine (HPCC S W : Bool) (l : State) : Prop := HPCC = true → S = false ∧ W = false ∧ Straight l.image

/-- `call` runs the handler and puts a pinned packet back. -/
theorem called {W : Bool} {lp lp' : cpu.CpuLp H M} {a : Raw} {b b' : cpu.rounds.Buffers} {kept : Option event.PayloadId} (empty : b.children.val = [] ∧ b.superseded.val = [])
    (fine : Fine HPCC S W lp.transitions) (run : cpu.rounds.call HPCC S W PORTS c.store.heap c.store.map c.search.ops lp a b = ok (.Ok kept, lp', b')) :
    ∃ l₁ k rs, Runs HPCC S W PORTS k a lp.transitions l₁ b'.children rs ∧ b'.hpcc.val = b.hpcc.val ++ rs ∧
      (a.payload ∈ lp.pinned_packets.entries ∧ (∃ d, kept = some d.id ∧
          (Stored lp.transitions → ∃ y, DispatchProof.SwitchArm.packets lp.transitions a.payload.val = some y ∧ y.descriptor = d) ∧ Puts l₁ lp'.transitions d) ∨
        a.payload ∉ lp.pinned_packets.entries ∧ kept = none ∧ lp'.transitions = l₁) ∧
      lp' = { lp with transitions := lp'.transitions } ∧ b'.superseded.val = [] := by
  obtain ⟨r, pinned, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok d =>
  cases same branch
  have none' : b.children = alloc.vec.Vec.new _ := vec_eq empty.1
  -- the handler
  obtain ⟨ts, rs, b₁, lp₁, k, r, calls, out, sup, restore, eq⟩ : ∃ ts rs b₁ lp₁ k r, Runs HPCC S W PORTS k a lp.transitions ts b₁.children rs ∧ b₁.hpcc.val = b.hpcc.val ++ rs ∧
      b₁.superseded = b.superseded ∧ cpu.rounds.restore c.store.heap c.store.map c.search.ops { lp with transitions := ts } d = ok (r, lp₁) ∧ (r, lp₁, b₁) = (.Ok kept, lp', b') := by
    cases HPCC with
    | true =>
      obtain ⟨rfl, rfl, straight⟩ := fine rfl
      simp only [ite_true] at run
      obtain ⟨⟨r, ts, v, o⟩, inner, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok u =>
      cases same branch
      dsimp only at run
      obtain ⟨⟨r, lp₁⟩, restore, run⟩ := bound run
      obtain ⟨t, target, inner⟩ := bound inner
      obtain ⟨cf, branch, inner⟩ := bound inner
      cases t with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound inner; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok t =>
      obtain ⟨k, h⟩ := t
      cases same branch
      rw [none'] at inner
      simp only [Bool.false_eq_true, ite_false] at inner
      obtain ⟨v', rs, rfl, more, one⟩ := posted straight inner
      exact ⟨ts, rs, ⟨v, b.superseded, v'⟩, lp₁, k, r, ⟨⟨h, v, b.hpcc, v', target, inner, more, rfl⟩, one⟩, more, rfl, restore, same run⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨r, ts, v, o⟩, inner, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok u =>
      cases same branch
      dsimp only at run
      obtain ⟨⟨r, lp₁⟩, restore, run⟩ := bound run
      obtain ⟨t, target, inner⟩ := bound inner
      obtain ⟨cf, branch, inner⟩ := bound inner
      cases t with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound inner; obtain ⟨_, rfl⟩ := broke back; cases same run
      | Ok t =>
      obtain ⟨k, h⟩ := t
      cases same branch
      rw [none'] at inner
      refine ⟨ts, [], ⟨v, b.superseded, b.hpcc⟩, lp₁, k, r, ⟨⟨h, v, target, ?_, rfl⟩, rfl⟩, (List.append_nil _).symm, rfl, restore, same run⟩
      cases W with
      | true =>
        simp only [ite_true] at inner ⊢
        obtain ⟨⟨r, l, cs⟩, swift, inner⟩ := bound inner
        cases same inner; exact swift
      | false =>
        simp only [Bool.false_eq_true, ite_false] at inner ⊢
        exact ⟨_, inner⟩
  cases eq
  -- the pinned packet
  obtain ⟨there, contains, pinned⟩ := bound pinned
  have there_is : there = decide (a.payload ∈ lp.pinned_packets.entries) := by
    obtain ⟨o, find, contains⟩ := bound contains
    cases same contains
    have find := (same (find.symm.trans (DispatchProof.Library.found a.payload lp.pinned_packets.units))).symm
    rw [← find, Bool.eq_iff_iff, Option.isSome_map, List.find?_isSome, decide_eq_true_eq]
    simp only [alloc.collections.btree.set.BTreeSet.units, List.mem_map, decide_eq_true_eq]
    refine ⟨?_, fun mem => ⟨_, ⟨_, mem, rfl⟩, rfl⟩⟩
    rintro ⟨_, ⟨q, mem, rfl⟩, is⟩
    exact UScalar.eq_of_val_eq is ▸ mem
  refine ⟨ts, k, rs, calls, out, ?_⟩
  by_cases mem : a.payload ∈ lp.pinned_packets.entries
  · rw [there_is, ite_eq_left (by simpa using mem)] at pinned
    obtain ⟨r, get, pinned⟩ := bound pinned
    obtain ⟨cf, branch, pinned⟩ := bound pinned
    cases r with
    | Err => cases same branch; obtain ⟨_, no⟩ := broke pinned; cases no
    | Ok e =>
    cases same branch
    cases same pinned
    obtain ⟨⟨r, l₂⟩, install, restore⟩ := bound restore
    dsimp only at restore
    obtain ⟨cf, branch, restore⟩ := bound restore
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound restore; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok u =>
    cases same branch
    cases same restore
    refine ⟨.inl ⟨mem, e, rfl, fun inv => ?_, installed install⟩, rfl, sup ▸ empty.2⟩
    unfold scalar.TransitionState.packet_descriptor at get
    exact resident inv get
  · rw [there_is, ite_eq_right (by simpa using mem)] at pinned
    cases same pinned
    cases same restore
    exact ⟨.inr ⟨mem, rfl, rfl⟩, rfl, sup ▸ empty.2⟩

/-! ## One event -/

theorem project_key (a : Raw) : (project c.marks a).key = EventProof.key a.key := rfl

/-- `continues` finds a child that is before every event of the list, and at the time of its parent. -/
theorem continued {lp : cpu.CpuLp H M} {a : Raw} {children : alloc.vec.Vec event.Event} {k : Option event.Event} (K : Lists c lp.futures es)
    (run : cpu.rounds.continues c.store.heap c.store.map c.search.ops lp a children.deref = ok k) :
    k = none ∨ ∃ b, k = some b ∧ children.val = [b] ∧ b.target = lp.node.id ∧ b.key.time_ns = a.key.time_ns ∧
      insertEvent (project c.marks b) es = project c.marks b :: es := by
  unfold cpu.rounds.continues at run
  dsimp only at run
  split at run
  swap
  · cases same run; exact .inl rfl
  next one =>
  obtain ⟨b, here, run⟩ := bound run
  obtain ⟨o, peek, run⟩ := bound run
  obtain ⟨yes, cont, run⟩ := bound run
  obtain ⟨o', peek', head⟩ := peeks (lists_iff.mp K)
  cases same (peek.symm.trans peek')
  rw [EventProof.continuation_refines] at cont
  cases yes with
  | false => cases same run; exact .inl rfl
  | true =>
  cases same run
  have cont := same cont
  simp only [Bool.and_eq_true, decide_eq_true_eq] at cont
  obtain ⟨⟨_, target, _, time, _⟩, before⟩ := cont
  have here := slice_is here
  have single : children.val = [b] := by
    have : children.val.length = 1 := by simpa using congrArg UScalar.val one
    obtain ⟨e, eq⟩ := List.length_eq_one_iff.mp this
    simp only [alloc.vec.Vec.deref, Slice.from_val, eq] at here
    rw [eq]; cases here; rfl
  refine .inr ⟨b, rfl, single, UScalar.eq_of_val_eq target, UScalar.eq_of_val_eq time, ?_⟩
  cases es with
  | nil => rfl
  | cons e es =>
    cases o with
    | none => simp at head
    | some q =>
      simp only [Option.map_some, List.head?_cons, Option.some.injEq] at head
      simp only [Option.all_some, decide_eq_true_eq] at before
      rw [insertEvent, ite_eq_left]
      rw [project_key, ← head]; exact EventKey.lt_implies_le before

/-- **The records that a call puts into the outbox leave with its messages.** -/
theorem works_of {W : Bool} {k n : Node} {a : Raw} {l l' : State} {cs : alloc.vec.Vec event.Event} {rs : List scalar.hpcc.OutboundHpccInt} {fs : List Mail} (runs : Runs HPCC S W PORTS k a l l' cs rs)
    (own : HPCC = true → a.target = n.id) (events : fs.map Mail.event = cs.val.filter fun b => b.target ≠ n.id) (none' : ∀ f ∈ fs, f.record = none) :
    ∃ hs, hs.map bare = fs ∧ Works HPCC S W PORTS k a l l' cs.val hs ∧ rs.Perm (hs.filterMap Mail.record) ∧ ∀ f ∈ hs, f.Addressed := by
  have fit : ∀ f ∈ fs, f.Addressed := fun f mem r is => by rw [none' f mem] at is; cases is
  cases HPCC with
  | false =>
    obtain ⟨calls, rfl⟩ := runs
    exact ⟨fs, bare_same none', ⟨calls, none'⟩, by rw [no_records none'], fit⟩
  | true =>
    obtain ⟨posting, one⟩ := runs
    rcases one with rfl | ⟨r, rfl, other, e, mem, _, to'⟩
    · exact ⟨fs, bare_same none', ⟨[], posting, by rw [no_records none'], fit⟩, by rw [no_records none'], fit⟩
    · have owner : k.id = n.id := by
        obtain ⟨_, _, _, _, look, _⟩ := posting
        exact (UScalar.eq_of_val_eq (dispatch_target look).2.1).trans (own rfl)
      have there : e ∈ fs.map Mail.event := events ▸ List.mem_filter.mpr ⟨mem, by simpa [to', ← owner] using other⟩
      obtain ⟨f, inside, rfl⟩ := List.mem_map.mp there
      obtain ⟨hs, same, records, fit⟩ := attached none' ⟨f, inside, to'⟩
      exact ⟨hs, same, ⟨[r], posting, by rw [records], fit⟩, by rw [records], fit⟩

/-- **`run_event` is one `Turn`.** The child `k` that continues the parent is the first event after it. The records of the messages are in the outbox. -/
theorem turned (push : Pushes c) {W : Bool} {pin : Nat → Prop} {lp lp' : cpu.CpuLp H M} {a : Raw} {b b' : cpu.rounds.Buffers} {o o' : cpu.rounds.Outgoing} {k : Option Raw} {gs : List Mail}
    (K : Lists c lp.futures es) (pins : ∀ q : event.PayloadId, pin q.val ↔ q ∈ lp.pinned_packets.entries) (empty : b.children.val = [] ∧ b.superseded.val = []) (F : Filled p o gs)
    (fine : Fine HPCC S W lp.transitions) (own : HPCC = true → a.target = lp.node.id)
    (run : cpu.rounds.run_event HPCC S W PORTS c.store.heap c.store.map c.search.ops lp a b p o = ok (.Ok k, lp', b', o')) :
    ∃ es' fs rs, Turn c.marks HPCC S W PORTS pin lp.node a ⟨lp.transitions, project c.marks a :: es⟩ ⟨lp'.transitions, (k.map (project c.marks)).toList ++ es'⟩ fs ∧
      Lists c lp'.futures es' ∧ (∀ a', k = some a' → a'.key.time_ns = a.key.time_ns) ∧ Filled p o' (gs ++ fs.map bare) ∧
      o'.batches.val.length = o.batches.val.length ∧ (b'.children.val = [] ∧ b'.superseded.val = []) ∧ Stay lp lp' ∧
      (b'.hpcc.val = b.hpcc.val ++ rs ∧ (HPCC = false → rs = [])) ∧ rs.Perm (fs.filterMap Mail.record) ∧ ∀ f ∈ fs, f.Addressed := by
  obtain ⟨⟨r, lp₁, b₁⟩, call, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok kept =>
  cases same branch
  dsimp only at run
  obtain ⟨l₁, n, rs, runs, hpcc, put, alone, sup⟩ := called empty fine call
  have quiet : HPCC = false → rs = [] := fun off => by unfold Runs at runs; rw [ite_eq_right (by simp [off])] at runs; exact runs.2
  obtain ⟨⟨r, lp₂, b₂⟩, withdraw', run⟩ := bound run
  dsimp only at run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok u =>
  cases same branch
  dsimp only at run
  -- the replaced timers
  obtain ⟨⟨ts, v⟩, take, withdraw'⟩ := bound withdraw'
  obtain ⟨⟨r, fe, v₁⟩, loop, withdraw'⟩ := bound withdraw'
  cases same withdraw'
  obtain ⟨⟨v₂, e⟩, app, take⟩ := bound take
  cases same take
  obtain ⟨joined, slice, app⟩ := bound app
  cases same app
  have all : (⟨joined⟩ : alloc.vec.Vec scalar.SupersededTimer).val = lp₁.transitions.superseded_timers.val := by
    unfold sliceOf at slice
    split at slice
    · cases same slice
      change (Slice.from _ _).val = _
      rw [Slice.from_val, sup, List.nil_append]
    · simp at slice
  have futures : lp₁.futures = lp.futures := by rw [alone]
  have same' : Stay lp lp₁ := by rw [alone]; exact ⟨rfl, rfl⟩
  obtain ⟨K₁, nil⟩ := withdrawn (futures ▸ K) loop
  rw [all] at K₁
  have put' : pin a.payload.val ∧ (∃ d, kept = some d.id ∧
        (Stored lp.transitions → ∃ y, DispatchProof.SwitchArm.packets lp.transitions a.payload.val = some y ∧ y.descriptor = d) ∧ Puts l₁ lp₁.transitions d) ∨
      ¬pin a.payload.val ∧ kept = none ∧ lp₁.transitions = l₁ := by rw [pins]; exact put
  have turn {l₃ l es'} {fs : List Mail} (none' : ∀ f ∈ fs, f.record = none) (hands : Hands S kept (untimed lp₁.transitions) (b₁.children.val.filter fun b => b.target ≠ lp.node.id) fs l₃)
      (takes : Takes PORTS lp.node l₃ fs l)
      (is : es' = insertEvents ((b₁.children.val.filter fun b => b.target = lp.node.id).map (project c.marks))
        (lp₁.transitions.superseded_timers.val.foldr withdraw es)) :
      ∃ hs, hs.map bare = fs ∧ Turn c.marks HPCC S W PORTS pin lp.node a ⟨lp.transitions, project c.marks a :: es⟩ ⟨l, es'⟩ hs ∧ rs.Perm (hs.filterMap Mail.record) ∧
        ∀ f ∈ hs, f.Addressed := by
    obtain ⟨hs, same', works, perm, fit⟩ := works_of runs own (hands_events hands) none'
    exact ⟨hs, same', ⟨l₁, lp₁.transitions, l₃, kept, n, b₁.children.val, rfl, works, put',
      hands_bare (same' ▸ hands), takes_bare (same' ▸ takes), by rw [List.erase_cons_head]; exact is⟩, perm, fit⟩
  obtain ⟨k', cont, run⟩ := bound run
  dsimp only at run
  rcases continued K₁ cont with rfl | ⟨b₃, rfl, one, mine, time, first⟩
  · simp only [core.option.Option.is_some] at run
    obtain ⟨⟨r, lp₃, v₃, o₁⟩, place, run⟩ := bound run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok u =>
    cases same branch
    cases same run
    obtain ⟨fs, _, hands, takes, lists, F', len, clear, none', stay⟩ := placed push K₁ F place
    simp only [same'.1] at hands takes lists
    obtain ⟨hs, rfl, turn, perm, fit⟩ := turn none' hands takes rfl
    exact ⟨_, hs, rs, turn, lists, by simp, F', len, ⟨clear, nil⟩, ⟨stay.1.trans same'.1, stay.2.trans same'.2⟩, ⟨hpcc, quiet⟩, perm, fit⟩
  · simp only [core.option.Option.is_some] at run
    obtain ⟨v₃, clear, run⟩ := bound run
    cases same clear
    cases same run
    have mine : b₃.target = lp.node.id := by rw [← same'.1]; exact mine
    obtain ⟨hs, eq, turn, perm, fit⟩ := turn (l := untimed lp₁.transitions) (es' := project c.marks b₃ :: lp₁.transitions.superseded_timers.val.foldr withdraw es) (fs := []) (by simp)
      (by rw [one, List.filter_cons_of_neg (by simp [mine])]; exact .nil _) (.nil _) (by rw [one, List.filter_cons_of_pos (by simp [mine])]; exact first.symm)
    cases List.map_eq_nil_iff.mp eq
    exact ⟨_, [], rs, turn, K₁, fun a' is => by cases is; exact time, by rw [List.map_nil, List.append_nil]; exact F, rfl, ⟨rfl, nil⟩, same', ⟨hpcc, quiet⟩, perm, fit⟩

/-! ## All events before the horizon -/

/-- `next_event` takes the child that continues the last event, or the first event of the list. -/
theorem nexted {lp lp' : cpu.CpuLp H M} {k r : Option Raw} {horizon : U64} (K : Lists c lp.futures es) (soon : ∀ a, k = some a → a.key.time_ns.val < horizon.val)
    (run : cpu.rounds.next_event c.store.heap c.store.map c.search.ops lp k horizon = ok (.Ok r, lp')) :
    Stay lp lp' ∧ lp'.transitions = lp.transitions ∧ match r with
      | none => k = none ∧ lp' = lp ∧ ∀ e ∈ es, horizon.val ≤ e.key.timeNs
      | some a => a.key.time_ns.val < horizon.val ∧ ∃ es', (k.map (project c.marks)).toList ++ es = project c.marks a :: es' ∧ Lists c lp'.futures es' := by
  cases k with
  | some a =>
    cases same run
    exact ⟨⟨rfl, rfl⟩, rfl, soon a rfl, es, rfl, K⟩
  | none =>
  simp only [cpu.rounds.next_event, core.option.Option.is_some] at run
  obtain ⟨o, peek, run⟩ := bound run
  obtain ⟨o', peek', head⟩ := peeks (lists_iff.mp K)
  cases same (peek.symm.trans peek')
  cases o with
  | none =>
    cases same run
    refine ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
    cases es with
    | nil => simp
    | cons => simp at head
  | some q =>
  cases es with
  | nil => simp at head
  | cons e es =>
  simp only [Option.map_some, List.head?_cons, Option.some.injEq] at head
  dsimp only at run
  split at run
  · next early =>
    obtain ⟨⟨r', fe⟩, pop, run⟩ := bound run
    cases same run
    obtain ⟨is, K'⟩ := pops (lists_iff.mp K) pop
    cases r with
    | none => simp at is
    | some a =>
      simp only [Option.map_some, List.head?_cons, Option.some.injEq] at is
      refine ⟨⟨rfl, rfl⟩, rfl, ?_, es, by rw [is]; rfl, lists_iff.mpr K'⟩
      have : (project c.marks a).key.timeNs = (EventProof.key q).timeNs := by rw [is, ← head]
      exact (show a.key.time_ns.val = q.time_ns.val from this) ▸ (UScalar.lt_equiv _ _).mp early
  · next late =>
    cases same run
    refine ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, fun x mem => ?_⟩
    have first : e.key ≤ x.key := (K.2.1.first x mem)
    have := time_le first
    rw [← head] at this
    have late : horizon.val ≤ q.time_ns.val := by have := (UScalar.lt_equiv q.time_ns horizon).not.mp late; omega
    exact late.trans this

section
open Lean.Order

/-- What a call says if it returns. -/
def Says {α : Type} (post : α → Prop) (m : Result α) : Prop := ∀ v, m = ok v → post v

section
unseal Result
theorem limits {α : Type} (post : α → Prop) : admissible (Says post) := by
  intro chain hc ih v eq
  exact ih _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc eq) v rfl
end

/-- **All turns of an LP before the horizon.** The LP starts at `lp` with the child `k` that continues, and `v` is what the loop returns. The messages `gs` have
    their records. The records of the messages `hs` are in the outbox, until the last pass puts them into the batches. -/
def Turned (HPCC S W PORTS : Bool) (c : Containers H M A) (p : cpu.StaticPlacement) (pin : Nat → Prop) (horizon : U64) (lp : cpu.CpuLp H M) (b : cpu.rounds.Buffers)
    (o : cpu.rounds.Outgoing) (k : Option Raw)
    (v : core.result.Result (U64 × U64) scalar.ExecutionError × cpu.CpuLp H M × cpu.rounds.Buffers × cpu.rounds.Outgoing) : Prop :=
  ∀ es gs hs n, v.1 = .Ok n → Lists c lp.futures es → (∀ q : event.PayloadId, pin q.val ↔ q ∈ lp.pinned_packets.entries) → b.children.val = [] ∧ b.superseded.val = [] →
    Filled p o (gs ++ hs.map bare) → b.hpcc.val.Perm (hs.filterMap Mail.record) ∧ (∀ f ∈ hs, f.Addressed) ∧ (HPCC = false → b.hpcc.val = []) →
    (∀ a, k = some a → a.key.time_ns.val < horizon.val) → Fine HPCC S W lp.transitions ∧ (HPCC = true → ∀ e ∈ (k.map (project c.marks)).toList ++ es, e.target = lp.node.id.val) →
    ∃ es' fs, Turns c.marks HPCC S W PORTS horizon.val pin lp.node ⟨lp.transitions, (k.map (project c.marks)).toList ++ es⟩ fs ⟨v.2.1.transitions, es'⟩ ∧
      Lists c v.2.1.futures es' ∧ Filled p v.2.2.2 (gs ++ (hs ++ fs)) ∧ v.2.2.2.batches.val.length = o.batches.val.length ∧ Empty v.2.2.1 ∧ Stay lp v.2.1

/-- **`run_process` does all turns before the horizon.** -/
theorem processed (push : Pushes c) {W : Bool} {pin : Nat → Prop} {horizon : U64} : ∀ (lp : cpu.CpuLp H M) (b : cpu.rounds.Buffers) (o : cpu.rounds.Outgoing)
    (i j : U64) (k : Option Raw), Says (Turned HPCC S W PORTS c p pin horizon lp b o k)
      (cpu.rounds.run_process_loop (cpu.CpuLp.Insts.Days_executorCpuRoundsProcess HPCC S W PORTS c.store.heap c.store.map c.search.ops) lp horizon b p o i j k) := by
  refine cpu.rounds.run_process_loop.fixpoint_induct (cpu.CpuLp.Insts.Days_executorCpuRoundsProcess HPCC S W PORTS c.store.heap c.store.map c.search.ops) horizon p
    (fun loop => ∀ (lp : cpu.CpuLp H M) (b : cpu.rounds.Buffers) (o : cpu.rounds.Outgoing) (i j : U64) (k : Option Raw), Says (Turned HPCC S W PORTS c p pin horizon lp b o k) (loop lp b o i j k)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_apply (fun _ => Says _) _ (limits _) | apply admissible_pi; intro)
  · intro loop ih lp b o i j k v run es gs hs n good K pins empty F box soon ⟨fine, mine⟩
    obtain ⟨⟨r, lp₁⟩, next, run⟩ := bound run
    dsimp only at run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases good
    | Ok r =>
    cases same branch
    obtain ⟨stay, state, is⟩ := nexted K soon next
    cases r with
    | none =>
      dsimp only at run
      by_cases on : HPCC = true
      · rw [ite_eq_left on] at run
        obtain ⟨⟨r, b₁, o₁⟩, place, run⟩ := bound run
        obtain ⟨cf, branch, run⟩ := bound run
        cases r with
        | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases good
        | Ok u =>
        cases same branch
        cases same run
        obtain ⟨⟨r, cs, ts, v, o₂⟩, loop, place⟩ := bound place
        cases same place
        obtain ⟨rfl, rfl, nil, L⟩ := placed_telemetry loop
        obtain ⟨rfl, rfl, late⟩ := is
        exact ⟨es, [], .over late, K, by rw [List.append_nil]; exact F.loaded L box.1 box.2.1, L.len, ⟨empty.1, empty.2, nil⟩, rfl, rfl⟩
      · rw [ite_eq_right on] at run
        have no : HPCC = false := by simpa using on
        cases same run
        obtain ⟨rfl, rfl, late⟩ := is
        have none' : ∀ f ∈ hs, f.record = none := List.filterMap_eq_nil_iff.mp (List.nil_perm.mp (box.2.2 no ▸ box.1))
        rw [bare_same none'] at F
        exact ⟨es, [], .over late, K, by rw [List.append_nil]; exact F, rfl, ⟨empty.1, empty.2, box.2.2 no⟩, rfl, rfl⟩
    | some a =>
      obtain ⟨early, es', split, K'⟩ := is
      dsimp only at run
      obtain ⟨⟨r, lp₂, b₂, o₂⟩, turn, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases good
      | Ok k' =>
      cases same branch
      dsimp only at run
      rw [split] at mine
      obtain ⟨es₂, fs, rs, T, K₂, time, F₂, len, empty₂, stay₂, ⟨hpcc, quiet⟩, perm, fit⟩ := turned push K' (fun q => stay.2 ▸ pins q) empty F (state ▸ fine)
        (fun on => UScalar.eq_of_val_eq ((mine on _ List.mem_cons_self).trans (by rw [stay.1]))) turn
      have image := turn_image T
      have mine₂ := fun on => turn_mine T fun e mem => (mine on e mem).trans (by rw [stay.1])
      obtain ⟨i', _, run⟩ := bound run
      have ⟨j', run⟩ : ∃ j', loop lp₂ b₂ o₂ i' j' k' = ok v := by
        split at run
        · obtain ⟨j', _, run⟩ := bound run; exact ⟨j', run⟩
        · exact ⟨j, run⟩
      obtain ⟨es₃, hs', Ts, K₃, F₃, len₃, empty₃, stay₃⟩ := ih lp₂ b₂ o₂ i' j' k' v run es₂ gs (hs ++ fs) n good K₂
        (fun q => (stay₂.2.trans stay.2) ▸ pins q) empty₂ (by rw [List.map_append, ← List.append_assoc]; exact F₂)
        ⟨by rw [hpcc, List.filterMap_append]; exact box.1.append perm, fun f mem => (List.mem_append.mp mem).elim (box.2.1 f) (fit f), fun off => by rw [hpcc, box.2.2 off, quiet off]; rfl⟩
        (fun a' is => by rw [time a' is]; exact early)
        ⟨fun on => ⟨(fine on).1, (fine on).2.1, by rw [show lp₂.transitions.image = lp₁.transitions.image from image, state]; exact (fine on).2.2⟩,
          fun on e mem => (mine₂ on e mem).trans (by rw [stay₂.1])⟩
      rw [split, ← state]
      rw [stay.1] at T
      rw [stay₂.1, stay.1] at Ts
      exact ⟨es₃, fs ++ hs', .turn early T Ts, K₃, by rw [← List.append_assoc hs]; exact F₃, len₃.trans len, empty₃,
        stay₃.1.trans (stay₂.1.trans stay.1), stay₃.2.trans (stay₂.2.trans stay.2)⟩
end

end RoundCode
