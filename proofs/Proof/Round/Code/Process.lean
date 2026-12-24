import Proof.Round.Shipped
import Proof.Round.Code.Events
import Proof.Round.Code.Small
import Proof.Round.Code.Tables
import Proof.Dispatch.Library

/-! # The event loop of one process

`run_process` handles the due events of one LP. Each pass is one `Turn`: `call` runs the handler, `withdraw_timers` removes the replaced timers,
and `place_children` puts the children into the event list or into the batches. A child that continues its parent does not enter the list. It is
less than every key there, so it is the first event of the seat, and the next pass takes it. -/

namespace RoundCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Completion (bound same)

variable {H M A : Type} {c : Containers H M A} {p : cpu.StaticPlacement} {S : Bool} {s s' : fel.FutureEvents H M} {es : List Event}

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
  spare : ∀ b ∈ o.spare.val, b.envelopes.val = [] ∧ sprayed b = [] ∧ telemetry b = []

theorem To.one {i j : Nat} {f : Mail} (a : To p i f) (b : To p j f) : i = j := by
  obtain ⟨o, t, run, rfl⟩ := a
  obtain ⟨o', t', run', rfl⟩ := b
  cases same (run.symm.trans run'); rfl

/-- The envelope of the message `f` and its choice enter the batch of the owner. -/
theorem Filled.send {o o₁ o' : cpu.rounds.Outgoing} {fs : List Mail} {f : Mail} {i : Usize} {b b₁ : cpu.rounds.Batch} (F : Filled p o fs)
    (own : To p i.val f) (here : o.batches.val[i.val]? = some b) (envelopes : b₁.envelopes = b.envelopes) (calm : telemetry b₁ = telemetry b)
    (choices : sprayed b₁ = sprayed b ++ (f.choice.map fun e => (f.event.target, (⟨e.payload, e.value⟩ : spray.SprayPacketChoice))).toList)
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
      obtain ⟨one, two, three⟩ := F.carries _ b here
      have new : ((fs ++ [f]).filter fun f => To p i.val f) = (fs.filter fun f => To p i.val f) ++ [f] := by simp [List.filter_append, own]
      rw [new]
      refine ⟨by rw [isV, envelopes, one]; simp, calm.trans two, ?_⟩
      rw [List.filterMap_append]
      refine (List.Perm.of_eq (choices : sprayed b₁ = _)).trans (three.append (List.Perm.of_eq ?_))
      cases h : f.choice <;> simp [h]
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

/-- `send_child` hands the packet over and puts the message into the batch of the owner. -/
theorem sent {lp lp' : cpu.CpuLp H M} {b : event.Event} {kept : Option event.PayloadId} {o o' : cpu.rounds.Outgoing} {fs : List Mail} (F : Filled p o fs)
    (run : cpu.rounds.send_child S c.store.heap c.store.map c.search.ops lp b kept p o = ok (.Ok (), lp', o')) :
    ∃ d ps e, scalar.residency.hand_over StoreProof.shippedStore lp.transitions.packets b.payload (kept = some b.payload) = ok (.Ok d, ps) ∧
      lp' = { lp with transitions := { lp.transitions with packets := ps } } ∧
      (if S then Listed lp.transitions → e = picked lp.transitions.spray b.payload.val else e = none) ∧
      Filled p o' (fs ++ [⟨b, d, e⟩]) ∧ o'.batches.val.length = o.batches.val.length := by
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
  dsimp only at run
  obtain ⟨⟨ts, o₁⟩, choice, run⟩ := bound run
  obtain ⟨o₂, put, run⟩ := bound run
  cases same run
  have plain (e) (none' : e = none) (eq : o₁ = o) : Filled p o' (fs ++ [⟨b', d, e⟩]) ∧ o'.batches.val.length = o.batches.val.length := by
    subst eq none'
    obtain ⟨b₁, _, here, _⟩ := put_is put
    exact F.send (f := ⟨b', d, none⟩) ⟨i, slot, own, rfl⟩ here rfl rfl (by simp) (set_same here).symm rfl rfl put
  cases S with
  | false =>
    cases same choice
    exact ⟨d, ps, none, give, rfl, rfl, plain _ rfl rfl⟩
  | true =>
    simp only [ite_true] at choice
    obtain ⟨v, get, choice⟩ := bound choice
    obtain ⟨o₃, side, choice⟩ := bound choice
    cases same choice
    have is (inv : Listed lp.transitions) := chosen (l := { lp.transitions with packets := ps }) get inv
    cases v with
    | none => cases same side; exact ⟨d, ps, none, give, rfl, fun inv => (is inv).symm, plain _ rfl rfl⟩
    | some v =>
      obtain ⟨⟨sd, back⟩, make, run⟩ := bound side
      obtain ⟨v₁, push, run⟩ := bound run
      cases same run
      obtain ⟨b₁, here, spray, hpcc, back⟩ := side_is make
      obtain ⟨batches, spare, least⟩ := back { sd with spray := v₁ }
      refine ⟨d, ps, some ⟨b'.payload, v⟩, give, rfl, fun inv => (is inv).symm, ?_⟩
      exact F.send (f := ⟨b', d, some ⟨b'.payload, v⟩⟩) (b₁ := { b₁ with side := some { sd with spray := v₁ } }) ⟨i, slot, own, rfl⟩ here rfl hpcc (by change v₁.val = _; rw [push_is push, spray]; rfl) batches spare least put

/-- The LP keeps its node and its pinned packets. -/
def Stay (lp lp' : cpu.CpuLp H M) : Prop := lp'.node = lp.node ∧ lp'.pinned_packets = lp.pinned_packets

/-- **`place_children` puts the children into the event list or into messages.** -/
theorem placed (push : Pushes c) {children v' : alloc.vec.Vec event.Event} {kept : Option event.PayloadId} :
    ∀ {lp lp' : cpu.CpuLp H M} {es o o' gs read}, Lists c lp.futures es → Filled p o gs →
    cpu.rounds.place_children_loop (cpu.CpuLp.Insts.Days_executorCpuRoundsChildren S c.store.heap c.store.map c.search.ops) lp children kept p o read =
      ok (.Ok (), lp', v', o') →
    ∃ fs, Hands S kept lp.transitions ((children.val.drop read.val).filter fun b => b.target ≠ lp.node.id) fs lp'.transitions ∧
      Lists c lp'.futures (insertEvents (((children.val.drop read.val).filter fun b => b.target = lp.node.id).map (project c.marks)) es) ∧
      Filled p o' (gs ++ fs) ∧ o'.batches.val.length = o.batches.val.length ∧ v'.val = [] ∧ Stay lp lp' := by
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
    exact ⟨[], .nil _, K, by rw [List.append_nil]; exact F, rfl, rfl, rfl, rfl⟩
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
      obtain ⟨fs, hands, lists, rest⟩ := ih (by omega) (lp := { lp with futures := fe }) K' F run
      rw [inc] at hands lists
      refine ⟨fs, ?_, ?_, rest⟩
      · rw [List.filter_cons_of_neg (by simp [mine])]; exact hands
      · rw [List.filter_cons_of_pos (by simp [mine])]; exact lists
    · rw [eq, ite_eq_right (by simpa using mine)] at place
      obtain ⟨d, ps, e, hand, rfl, choice, F', len⟩ := sent F place
      obtain ⟨fs, hands, lists, F', len', rest⟩ := ih (by omega) (lp := { lp with transitions := { lp.transitions with packets := ps } }) K F' run
      rw [inc] at hands lists
      refine ⟨⟨b, d, e⟩ :: fs, ?_, ?_, by rw [List.append_assoc] at F'; exact F', len'.trans len, rest⟩
      · rw [List.filter_cons_of_pos (by simp [mine])]; exact .cons hand choice hands
      · rw [List.filter_cons_of_neg (by simp [mine])]; exact lists

/-! ## The call of the handler -/

/-- The buffers of the worker are empty. -/
def Empty (b : cpu.rounds.Buffers) : Prop := b.children.val = [] ∧ b.superseded.val = [] ∧ b.hpcc.val = []

/-- `call` runs the handler and puts a pinned packet back. -/
theorem called {W : Bool} {lp lp' : cpu.CpuLp H M} {a : Raw} {b b' : cpu.rounds.Buffers} {kept : Option event.PayloadId} (empty : Empty b)
    (run : cpu.rounds.call false S W c.store.heap c.store.map c.search.ops lp a b = ok (.Ok kept, lp', b')) :
    ∃ l₁ k, Calls S W k a lp.transitions l₁ b'.children.val ∧
      (a.payload ∈ lp.pinned_packets.entries ∧ (∃ d, kept = some d.id ∧
          (Stored lp.transitions → ∃ y, DispatchProof.SwitchArm.packets lp.transitions a.payload.val = some y ∧ y.descriptor = d) ∧ Puts l₁ lp'.transitions d) ∨
        a.payload ∉ lp.pinned_packets.entries ∧ kept = none ∧ lp'.transitions = l₁) ∧
      lp' = { lp with transitions := lp'.transitions } ∧ b'.superseded.val = [] ∧ b'.hpcc.val = [] := by
  obtain ⟨r, pinned, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok d =>
  cases same branch
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨r, ts, v, o⟩, inner, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok u =>
  cases same branch
  dsimp only at run
  obtain ⟨⟨r, lp₁⟩, restore, run⟩ := bound run
  cases same run
  -- the handler
  obtain ⟨k, calls⟩ : ∃ k, Calls S W k a lp.transitions ts v.val := by
    obtain ⟨r, target, inner⟩ := bound inner
    obtain ⟨cf, branch, inner⟩ := bound inner
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound inner; obtain ⟨_, rfl⟩ := broke back; cases same run
    | Ok t =>
    obtain ⟨k, h⟩ := t
    cases same branch
    have none' : b.children = alloc.vec.Vec.new _ := vec_eq empty.1
    rw [none'] at inner
    refine ⟨k, h, v, target, ?_, rfl⟩
    cases W with
    | true =>
      simp only [ite_true] at inner ⊢
      obtain ⟨⟨r, l, cs⟩, swift, inner⟩ := bound inner
      cases same inner; exact swift
    | false =>
      simp only [Bool.false_eq_true, ite_false] at inner ⊢
      exact ⟨_, inner⟩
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
  refine ⟨ts, k, calls, ?_⟩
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
    refine ⟨.inl ⟨mem, e, rfl, fun inv => ?_, installed install⟩, rfl, empty.2.1, empty.2.2⟩
    unfold scalar.TransitionState.packet_descriptor at get
    exact resident inv get
  · rw [there_is, ite_eq_right (by simpa using mem)] at pinned
    cases same pinned
    cases same restore
    exact ⟨.inr ⟨mem, rfl, rfl⟩, rfl, empty.2.1, empty.2.2⟩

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

/-- **`run_event` is one `Turn`.** The child `k` that continues the parent is the first event after it. -/
theorem turned (push : Pushes c) {W : Bool} {pin : Nat → Prop} {lp lp' : cpu.CpuLp H M} {a : Raw} {b b' : cpu.rounds.Buffers} {o o' : cpu.rounds.Outgoing} {k : Option Raw} {gs : List Mail}
    (K : Lists c lp.futures es) (pins : ∀ q : event.PayloadId, pin q.val ↔ q ∈ lp.pinned_packets.entries) (empty : Empty b) (F : Filled p o gs)
    (run : cpu.rounds.run_event false S W c.store.heap c.store.map c.search.ops lp a b p o = ok (.Ok k, lp', b', o')) :
    ∃ es' fs, Turn c.marks S W pin lp.node a ⟨lp.transitions, project c.marks a :: es⟩ ⟨lp'.transitions, (k.map (project c.marks)).toList ++ es'⟩ fs ∧
      Lists c lp'.futures es' ∧ (∀ a', k = some a' → a'.key.time_ns = a.key.time_ns) ∧ Filled p o' (gs ++ fs) ∧
      o'.batches.val.length = o.batches.val.length ∧ Empty b' ∧ Stay lp lp' := by
  obtain ⟨⟨r, lp₁, b₁⟩, call, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases r with
  | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run
  | Ok kept =>
  cases same branch
  dsimp only at run
  obtain ⟨l₁, n, calls, put, alone, sup, hpcc⟩ := called empty call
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
  have turn {l es' fs} (hands : Hands S kept (untimed lp₁.transitions) (b₁.children.val.filter fun b => b.target ≠ lp.node.id) fs l)
      (is : es' = insertEvents ((b₁.children.val.filter fun b => b.target = lp.node.id).map (project c.marks))
        (lp₁.transitions.superseded_timers.val.foldr withdraw es)) :
      Turn c.marks S W pin lp.node a ⟨lp.transitions, project c.marks a :: es⟩ ⟨l, es'⟩ fs :=
    ⟨l₁, lp₁.transitions, kept, n, b₁.children.val, rfl, calls, put', hands, by rw [List.erase_cons_head]; exact is⟩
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
    obtain ⟨fs, hands, lists, F', len, clear, stay⟩ := placed push K₁ F place
    simp only [same'.1] at hands lists
    exact ⟨_, fs, turn hands rfl, lists, by simp, F', len, ⟨clear, nil, hpcc⟩, stay.1.trans same'.1, stay.2.trans same'.2⟩
  · simp only [core.option.Option.is_some] at run
    obtain ⟨v₃, clear, run⟩ := bound run
    cases same clear
    cases same run
    have mine : b₃.target = lp.node.id := by rw [← same'.1]; exact mine
    refine ⟨_, [], turn ?_ ?_, K₁, fun a' is => by cases is; exact time, by rw [List.append_nil]; exact F, rfl, ⟨rfl, nil, hpcc⟩, same'⟩
    · rw [one, List.filter_cons_of_neg (by simp [mine])]; exact .nil _
    · rw [one, List.filter_cons_of_pos (by simp [mine])]; exact first.symm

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

/-- **All turns of an LP before the horizon.** The LP starts at `lp` with the child `k` that continues, and `v` is what the loop returns. -/
def Turned (S W : Bool) (c : Containers H M A) (p : cpu.StaticPlacement) (pin : Nat → Prop) (horizon : U64) (lp : cpu.CpuLp H M) (b : cpu.rounds.Buffers)
    (o : cpu.rounds.Outgoing) (k : Option Raw)
    (v : core.result.Result (U64 × U64) scalar.ExecutionError × cpu.CpuLp H M × cpu.rounds.Buffers × cpu.rounds.Outgoing) : Prop :=
  ∀ es gs n, v.1 = .Ok n → Lists c lp.futures es → (∀ q : event.PayloadId, pin q.val ↔ q ∈ lp.pinned_packets.entries) → Empty b → Filled p o gs →
    (∀ a, k = some a → a.key.time_ns.val < horizon.val) →
    ∃ es' fs, Turns c.marks S W horizon.val pin lp.node ⟨lp.transitions, (k.map (project c.marks)).toList ++ es⟩ fs ⟨v.2.1.transitions, es'⟩ ∧
      Lists c v.2.1.futures es' ∧ Filled p v.2.2.2 (gs ++ fs) ∧ v.2.2.2.batches.val.length = o.batches.val.length ∧ Empty v.2.2.1 ∧ Stay lp v.2.1

/-- **`run_process` does all turns before the horizon.** -/
theorem processed (push : Pushes c) {W : Bool} {pin : Nat → Prop} {horizon : U64} : ∀ (lp : cpu.CpuLp H M) (b : cpu.rounds.Buffers) (o : cpu.rounds.Outgoing)
    (i j : U64) (k : Option Raw), Says (Turned S W c p pin horizon lp b o k)
      (cpu.rounds.run_process_loop (cpu.CpuLp.Insts.Days_executorCpuRoundsProcess false S W c.store.heap c.store.map c.search.ops) lp horizon b p o i j k) := by
  refine cpu.rounds.run_process_loop.fixpoint_induct (cpu.CpuLp.Insts.Days_executorCpuRoundsProcess false S W c.store.heap c.store.map c.search.ops) horizon p
    (fun loop => ∀ (lp : cpu.CpuLp H M) (b : cpu.rounds.Buffers) (o : cpu.rounds.Outgoing) (i j : U64) (k : Option Raw), Says (Turned S W c p pin horizon lp b o k) (loop lp b o i j k)) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact admissible_apply (fun _ => Says _) _ (limits _) | apply admissible_pi; intro)
  · intro loop ih lp b o i j k v run es gs n fine K pins empty F soon
    obtain ⟨⟨r, lp₁⟩, next, run⟩ := bound run
    dsimp only at run
    obtain ⟨cf, branch, run⟩ := bound run
    cases r with
    | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases fine
    | Ok r =>
    cases same branch
    obtain ⟨stay, state, is⟩ := nexted K soon next
    cases r with
    | none =>
      simp only [Bool.false_eq_true, ite_false] at run
      cases same run
      obtain ⟨rfl, rfl, late⟩ := is
      exact ⟨es, [], .over late, K, by rw [List.append_nil]; exact F, rfl, empty, rfl, rfl⟩
    | some a =>
      obtain ⟨early, es', split, K'⟩ := is
      dsimp only at run
      obtain ⟨⟨r, lp₂, b₂, o₂⟩, turn, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      cases r with
      | Err => cases same branch; obtain ⟨_, back, run⟩ := bound run; obtain ⟨_, rfl⟩ := broke back; cases same run; cases fine
      | Ok k' =>
      cases same branch
      dsimp only at run
      obtain ⟨es₂, fs, T, K₂, time, F₂, len, empty₂, stay₂⟩ := turned push K' (fun q => stay.2 ▸ pins q) empty F turn
      obtain ⟨i', _, run⟩ := bound run
      have ⟨j', run⟩ : ∃ j', loop lp₂ b₂ o₂ i' j' k' = ok v := by
        split at run
        · obtain ⟨j', _, run⟩ := bound run; exact ⟨j', run⟩
        · exact ⟨j, run⟩
      obtain ⟨es₃, hs, Ts, K₃, F₃, len₃, empty₃, stay₃⟩ := ih lp₂ b₂ o₂ i' j' k' v run es₂ (gs ++ fs) n fine K₂
        (fun q => (stay₂.2.trans stay.2) ▸ pins q) empty₂ F₂ fun a' is => by rw [time a' is]; exact early
      rw [split, ← state]
      rw [stay.1] at T
      rw [stay₂.1, stay.1] at Ts
      exact ⟨es₃, fs ++ hs, .turn early T Ts, K₃, by rw [← List.append_assoc]; exact F₃, len₃.trans len, empty₃,
        stay₃.1.trans (stay₂.1.trans stay.1), stay₃.2.trans (stay₂.2.trans stay.2)⟩
end

end RoundCode
