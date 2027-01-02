import Proof.Local.PauseRequests
import Proof.Local.SwitchHandover
import Proof.Local.SwitchStored
import Proof.Local.Records

/-! # The end of a start at a switch, with the handover last

After the serial engine moved the SACK blocks of a packet, the switch writes its telemetry, takes its sequence numbers and stores a pause frame.
None of these steps reads or writes the blocks. So the serial engine could move the blocks after these steps too. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (packets saved)
open DispatchProof.HostArm (states)
open DispatchProof.HostArm.SackTable (carries Pass)

variable {n : Node} {x y z x₂ x₃ x₄ : State} {parent : event.Event} {port : scalar.switch.SwitchPort} {H S C : Bool} {children c : alloc.vec.Vec event.Event} {out out' : Option Outgoing} {packet : Packet}

/-! ## A write to one port that keeps the table of blocks -/

/-- A port with other telemetry. -/
def rewired (t : hpcc.SwitchIntState) (u : image.SwitchQueueState) : image.SwitchQueueState := { u with pfc := match u.pfc with
  | some (.Int _) => some (.Int t)
  | some (.PfcInt b) => some (.PfcInt { b with int := t })
  | some (.CreditInt b) => some (.CreditInt { b with int := t })
  | some (.Sack p) => some (.Sack { p with int := p.int.map fun _ => t })
  | c => c }

theorem rewired_is {t u o b} (run : image.SwitchQueueState.int_state_mut u = ok (some o, b)) : b (some t) = rewired t u := by
  obtain ⟨e, s, m, d, c, q, i, r⟩ := u
  cases c with
  | none => cases same run
  | some c =>
  cases c with
  | Sack p => obtain ⟨live, control, int, trim⟩ := p; cases int <;> cases same run; rfl
  | _ => cases same run <;> rfl

theorem unwired {u b} (run : image.SwitchQueueState.int_state_mut u = ok (none, b)) : b none = u := by
  obtain ⟨e, s, m, d, c, q, i, r⟩ := u
  cases c with
  | none => cases same run; rfl
  | some c =>
  cases c with
  | Sack p => obtain ⟨live, control, int, trim⟩ := p; cases int <;> cases same run; rfl
  | _ => cases same run <;> rfl

/-- The switch state number `k` with other telemetry at port `q`. -/
def retouch (k q : Nat) (t : hpcc.SwitchIntState) (i : Nat) (s : image.SwitchState) : image.SwitchState :=
  if i = k then { s with queues := alloc.vec.Vec.from (s.queues.val.modify q (rewired t)) (by simpa using s.queues.property) } else s

theorem modify_at {α : Type} {f : α → α} : ∀ {l : List α} {i : Nat} {a : α}, l[i]? = some a → l.modify i f = l.set i (f a)
  | _ :: _, 0, _, h => by cases h; rfl
  | b :: l, i + 1, _, h => by simp only [List.modify_succ_cons, List.set_cons_succ]; rw [modify_at (l := l) (by simpa using h)]

theorem kept_at {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : l.set i a = l := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp h; simp

theorem rewired_sack {t u} {p : image.SackPort} (is : u.pfc = some (.Sack p)) (live) :
    rewired t { u with pfc := some (.Sack { p with live := live }) } = { rewired t u with pfc := some (.Sack { live := live, pfc := p.pfc, int := p.int.map fun _ => t, trim := p.trim }) } := rfl

theorem retouch_quiet {k q t} : PortQuiet (retouch k q t) := by
  intro i s u b p lent is
  obtain ⟨here, write⟩ := SwitchArm.taken lent
  unfold retouch
  split
  swap
  · exact ⟨u, b, p, lent, is, rfl, fun _ => rfl⟩
  by_cases first : q = 0
  · subst first
    replace here : s.queues.val[0]? = some u := here
    replace write : ∀ v, (b v).val = s.queues.val.set 0 v := write
    obtain ⟨b', lent'⟩ := mut_of (v := (alloc.vec.Vec.from (s.queues.val.modify 0 (rewired t)) (by simpa using s.queues.property))) (i := 0#usize) (x := rewired t u)
      (by rw [from_val]; change (s.queues.val.modify 0 _)[0]? = _; rw [modify_at here]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1)
    obtain ⟨-, write'⟩ := SwitchArm.taken lent'
    refine ⟨_, b', { p with int := p.int.map fun _ => t }, lent', by unfold rewired; rw [is], rfl, fun live => ?_⟩
    congr 1
    apply alloc.vec.Vec.ext
    dsimp only
    rw [write', from_val, from_val, write]
    change List.modify (s.queues.val.set 0 _) 0 _ = List.set (s.queues.val.modify 0 _) 0 _
    rw [modify_at here, modify_at (a := { u with pfc := some (.Sack { p with live := live }) }) (List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1), List.set_set, List.set_set]
    exact congrArg (List.set s.queues.val 0) (rewired_sack is live)
  · obtain ⟨b', lent'⟩ := mut_of (v := (alloc.vec.Vec.from (s.queues.val.modify q (rewired t)) (by simpa using s.queues.property))) (i := 0#usize) (x := u)
      (by rw [from_val]; change (s.queues.val.modify q _)[0]? = _; rw [List.getElem?_modify_ne _ _ first]; exact here)
    obtain ⟨-, write'⟩ := SwitchArm.taken lent'
    refine ⟨_, b', p, lent', is, rfl, fun live => ?_⟩
    congr 1
    apply alloc.vec.Vec.ext
    dsimp only
    rw [write', from_val, from_val, write]
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_modify, List.getElem?_set, List.length_modify, show (0#usize).val = 0 from rfl]
    by_cases z : 0 = j
    · subst z; simp [first]
    · simp [z]

theorem ports_still : PortQuiet fun _ s => s := fun _ _ q b p lent is => ⟨q, b, p, lent, is, rfl, fun _ => rfl⟩
theorem hosts_still : states x.hosts = (states x.hosts).mapIdx fun _ s => s := by apply List.ext_getElem?; simp
theorem all_still : HostQuiet fun _ s => s := fun _ _ => ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩


/-- A write of telemetry at one port. -/
theorem retouched {k q : Usize} {t s bs u bq v} (one' : alloc.vec.Vec.index_mut one x.switch_states k = ok (s, bs)) (two : alloc.vec.Vec.index_mut one s.queues q = ok (u, bq)) (is : v = rewired t u) :
    Later (fun _ s => s) (retouch k.val q.val t) x.packets x.observed_packets x { x with switch_states := bs { s with queues := bq v } } := by
  obtain ⟨here, write⟩ := SwitchArm.taken one'
  obtain ⟨here', write'⟩ := SwitchArm.taken two
  refine ⟨rfl, hosts_still, rfl, ?_⟩
  dsimp only
  rw [write]
  have : retouch k.val q.val t k.val s = { s with queues := bq v } := by
    unfold retouch
    rw [if_pos rfl]
    congr 1
    apply alloc.vec.Vec.ext
    rw [from_val, write', is, modify_at here']
  rw [← this]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_mapIdx, List.getElem?_set]
  split
  · subst_vars; rw [here]; simp [(List.getElem?_eq_some_iff.mp here).1]
  · rename_i no; cases x.switch_states.val[j]? <;> simp [retouch, Ne.symm no]

/-- No change. -/
theorem untouched : Later (fun _ s => s) (fun _ s => s) x.packets x.observed_packets x x := ⟨rfl, hosts_still, rfl, by apply List.ext_getElem?; simp⟩

/-- A write of the same port state changes nothing. -/
theorem unwritten {k q : Usize} {s bs u bq} (one' : alloc.vec.Vec.index_mut one x.switch_states k = ok (s, bs)) (two : alloc.vec.Vec.index_mut one s.queues q = ok (u, bq)) :
    { x with switch_states := bs { s with queues := bq u } } = x := by
  obtain ⟨here, write⟩ := SwitchArm.taken one'
  obtain ⟨here', write'⟩ := SwitchArm.taken two
  have : bq u = s.queues := alloc.vec.Vec.ext _ _ (by rw [write']; exact kept_at here')
  have : bs { s with queues := bq u } = x.switch_states := alloc.vec.Vec.ext _ _ (by rw [write, this]; exact kept_at here)
  rw [this]

/-! ## The start of the wire time -/

/-- A reply with SACK blocks takes no record of telemetry with it. -/
theorem reply_meters {at' int waiting now first v int'} (kind : carries packet.kind = true) (run : scalar.hpcc.switch_int_dequeue at' int packet waiting now first = ok (.Ok v, int')) : v = none := by
  obtain ⟨id, flow, size, ecn, k⟩ := packet
  cases k <;> try cases kind
  all_goals
    unfold scalar.hpcc.switch_int_dequeue at run
    dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := bound run
      obtain ⟨r, _, run⟩ := bound run
      cases r with
      | Err => stopped run
      | Ok => kept run; cases same run; rfl
    · cases same run; rfl

/-- **A start of the wire time goes the same way with other tables of blocks.** -/
theorem dequeue_over {at' target now} (R : Rowed x₂ x₃) (kind : carries packet.kind = true)
    (run : scalar.switch.TransitionState.switch_hpcc_dequeue x₃ at' port target packet now out = ok (.Ok (), x₄, out')) :
    ∃ w z₄, PortQuiet w ∧ scalar.switch.TransitionState.switch_hpcc_dequeue x₂ at' port target packet now out = ok (.Ok (), z₄, out') ∧
      Later (fun _ s => s) w x₂.packets x₂.observed_packets x₂ z₄ ∧ Later (fun _ s => s) w x₃.packets x₃.observed_packets x₃ x₄ := by
  obtain ⟨id, flow, size, ecn, k⟩ := packet
  cases k <;> try cases kind
  all_goals
    unfold scalar.switch.TransitionState.switch_hpcc_dequeue at run ⊢
    dsimp only at run ⊢
    simp only [bind_ok, Bool.false_eq_true, if_false, uncurry] at run ⊢
    have bytes : x₃.switch_queue_bytes = x₂.switch_queue_bytes := by rw [R.rest]
    obtain ⟨v, one₁, run⟩ := bound run
    obtain ⟨waiting, two₁, run⟩ := bound run
    rw [bytes] at one₁
    rw [one₁, bind_ok, two₁, bind_ok]
    obtain ⟨⟨s', bs'⟩, lent', run⟩ := bound run
    obtain ⟨s, here, same', many, all⟩ := R.ports _ _ (SwitchArm.taken lent').1
    obtain ⟨bs, lent⟩ := mut_of here
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) x₂.switch_states port.state_slot = _ from lent, bind_ok]
    opens at run
    obtain ⟨⟨u', bq'⟩, taken', run⟩ := bound run
    obtain ⟨u, c, here₂, same₂, link⟩ := all _ _ (SwitchArm.taken taken').1
    obtain ⟨bq, taken₂⟩ := mut_of here₂
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) s.queues port.queue_slot = _ from taken₂, bind_ok]
    opens at run
    obtain ⟨⟨o, b'⟩, mut', run⟩ := bound run
    have ⟨b, lends⟩ : ∃ b, image.SwitchQueueState.int_state_mut u = ok (o, b) := by
      rcases link with rfl | ⟨p, t, is, rfl⟩
      · subst same₂; exact ⟨_, mut'⟩
      · subst same₂
        unfold image.SwitchQueueState.int_state_mut at mut' ⊢
        rw [is]
        obtain ⟨live, control, int, trim⟩ := p
        cases int <;> cases same mut' <;> exact ⟨_, rfl⟩
    rw [lends, bind_ok]
    opens at run
    cases o with
    | none =>
      cases same run
      refine ⟨_, _, ports_still, rfl, ?_, ?_⟩
      · rw [unwired lends, unwritten lent taken₂]; exact untouched
      · rw [unwired mut', unwritten lent' taken']; exact untouched
    | some int =>
    dsimp only at run ⊢
    obtain ⟨⟨r, int'⟩, meter, run⟩ := bound run
    rw [meter, bind_ok]
    opens at run
    cases r with
    | Err => stopped run
    | Ok v =>
    cases reply_meters rfl meter
    kept run
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases same run
    exact ⟨_, _, retouch_quiet, rfl, retouched lent taken₂ (rewired_is lends), retouched lent' taken' (rewired_is mut')⟩

theorem launch_over {target s} (R : Rowed x₂ x₃) (kind : carries packet.kind = true) (run : scalar.switch.TransitionState.launch H x₃ n parent port packet target out = ok (.Ok s, x₄, out')) :
    (∃ d a, s = .Service packet.id d a target) ∧ ∃ w z₄, PortQuiet w ∧ scalar.switch.TransitionState.launch H x₂ n parent port packet target out = ok (.Ok s, z₄, out') ∧
      Later (fun _ s => s) w x₂.packets x₂.observed_packets x₂ z₄ ∧ Later (fun _ s => s) w x₃.packets x₃.observed_packets x₃ x₄ := by
  have links : scalar.TransitionState.link x₂ port.egress_link = scalar.TransitionState.link x₃ port.egress_link := by unfold scalar.TransitionState.link; rw [R.rest]
  unfold scalar.switch.TransitionState.launch at run ⊢
  rw [links]
  obtain ⟨r, link, run⟩ := bound run
  rw [link, bind_ok]
  cases r with
  | Err => stopped run
  | Ok l =>
  kept run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨b, test, run⟩ := bound run
  rw [test, bind_ok]
  split at run
  · cases same run
  rw [if_neg ‹_›]
  obtain ⟨r, arrive, run⟩ := bound run
  rw [arrive, bind_ok]
  cases r with
  | Err => stopped run
  | Ok a =>
  kept run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨o, sub, run⟩ := bound run
  rw [sub, bind_ok]
  obtain ⟨r, depart, run⟩ := bound run
  rw [depart, bind_ok]
  cases r with
  | Err => stopped run
  | Ok d =>
  kept run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  cases H with
  | false => cases same run; exact ⟨⟨_, _, rfl⟩, _, _, ports_still, rfl, untouched, untouched⟩
  | true =>
  simp only [if_true] at run ⊢
  obtain ⟨s', here', run⟩ := bound run
  obtain ⟨u', at', run⟩ := bound run
  obtain ⟨s, here, same', many, all⟩ := R.ports _ _ (index_get here')
  obtain ⟨u, c, here₂, same₂, link⟩ := all _ _ (index_get at')
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.SwitchState) x₂.switch_states port.state_slot = ok s from index_of here, bind_ok,
    show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) s.queues port.queue_slot = ok u from index_of here₂, bind_ok]
  have same_int : image.SwitchQueueState.int_state u' = image.SwitchQueueState.int_state u := by
    subst same₂
    rcases link with rfl | ⟨p, t, is, rfl⟩
    · rfl
    · unfold image.SwitchQueueState.int_state; rw [is]
  rw [same_int] at run
  obtain ⟨o', state, run⟩ := bound run
  rw [state, bind_ok]
  split at run
  swap
  · rw [if_neg ‹_›]; cases same run; exact ⟨⟨_, _, rfl⟩, _, _, ports_still, rfl, untouched, untouched⟩
  rw [if_pos ‹_›]
  cases target with
  | Err => cases same run; exact ⟨⟨_, _, rfl⟩, _, _, ports_still, rfl, untouched, untouched⟩
  | Ok t =>
  dsimp only at run ⊢
  obtain ⟨⟨r, x', o₁⟩, dequeue, run⟩ := bound run
  opens at run
  cases r with
  | Err => stopped run
  | Ok u =>
  kept run
  obtain ⟨w, z₄, quiet, run', L, L'⟩ := dequeue_over R kind dequeue
  rw [run', bind_ok]
  cases same run
  exact ⟨⟨_, _, rfl⟩, w, z₄, quiet, by dsimp only [uncurry]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok], L, L'⟩

/-- **The events of a start go the same way with other tables of blocks.** -/
theorem publish_over {slot : Usize} {plan suffix} (R : Rowed x₂ x₃) (run : scalar.switch.TransitionState.publish_switch_children x₃ slot parent plan suffix children = ok (.Ok (), y, c)) :
    ∃ w ps z, PortQuiet w ∧ scalar.switch.TransitionState.publish_switch_children x₂ slot parent plan suffix children = ok (.Ok (), z, c) ∧
      Later (fun _ s => s) w ps x₂.observed_packets x₂ z ∧ Later (fun _ s => s) w ps x₃.observed_packets x₃ y := by
  unfold scalar.switch.TransitionState.publish_switch_children at run ⊢
  have net : x₂.image = x₃.image := by rw [R.rest]
  have table : x₂.packets = x₃.packets := by rw [R.rest]
  dsimp only at run ⊢
  obtain ⟨chosen, pick, run⟩ := bound run
  obtain ⟨r, count, run⟩ := bound run
  obtain ⟨i, unwrap, run⟩ := bound run
  obtain ⟨⟨s', bs'⟩, lent', run⟩ := bound run
  have here' := (SwitchArm.taken lent').1
  obtain ⟨s, here, same', many, all⟩ := R.ports _ _ here'
  have rows : s'.queues.val.map PfcControl.queuePfc = s.queues.val.map PfcControl.queuePfc := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    cases at' : s'.queues.val[i]? with
    | none =>
      have past := List.getElem?_eq_none_iff.mp at'
      rw [many] at past
      rw [List.getElem?_eq_none past]
    | some q =>
      obtain ⟨u, c, mem, rfl, change⟩ := all _ _ at'
      rw [mem]
      rcases change with rfl | ⟨p, t, is, rfl⟩
      · rfl
      · simp only [Option.map_some, PfcControl.queuePfc, is]
  have len : s'.queues.len = s.queues.len := UScalar.eq_of_val_eq many
  simp only [AdaptiveProof.readVec (i := slot) (v := x₃.switch_states) here', bind_ok, len,
    pause_requests_eq rows] at pick
  simp only [AdaptiveProof.readVec (i := slot) (v := x₂.switch_states) here, bind_ok]
  rw [← net] at count
  rw [pick, bind_ok, count, bind_ok, unwrap, bind_ok]
  obtain ⟨bs, lent⟩ := mut_of here
  rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) x₂.switch_states slot = _ from lent, bind_ok]
  opens at run
  obtain ⟨⟨r, last, ps, c'⟩, emit, run⟩ := bound run
  have cursor : s.next_origin_seq = s'.next_origin_seq := by rw [same']
  rw [← cursor, ← net, ← table] at emit
  rw [emit, bind_ok]
  cases same run
  have written : ∀ {x : State} {s : image.SwitchState} {bs}, alloc.vec.Vec.index_mut one x.switch_states slot = ok (s, bs) →
      Later (fun _ s => s) (fun j (s : image.SwitchState) => if j = slot.val then { s with next_origin_seq := last } else s) ps x.observed_packets x { x with switch_states := bs { s with next_origin_seq := last }, packets := ps } := fun {x s bs} lent => by
    obtain ⟨here, write⟩ := SwitchArm.taken lent
    refine ⟨rfl, hosts_still, rfl, ?_⟩
    dsimp only
    rw [write]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_mapIdx, List.getElem?_set]
    split
    · subst_vars; rw [here]; simp [(List.getElem?_eq_some_iff.mp here).1]
    · rename_i no; cases x.switch_states.val[j]? <;> simp [Ne.symm no]
  refine ⟨_, ps, _, ?_, rfl, written lent, written lent'⟩
  intro i s q b p lent is
  dsimp only
  split
  · exact ⟨q, b, p, lent, is, rfl, fun _ => rfl⟩
  · exact ⟨q, b, p, lent, is, rfl, fun _ => rfl⟩

/-! ## The whole end -/

theorem dequeue_keeps {at' target now r} (run : scalar.switch.TransitionState.switch_hpcc_dequeue x at' port target packet now out = ok (.Ok r, y, out')) : y.packets = x.packets := by
  have : Agree (Step fun _ _ y _ => y.1.packets = x.packets) (scalar.switch.TransitionState.switch_hpcc_dequeue x at' port target packet now out) (scalar.switch.TransitionState.switch_hpcc_dequeue x at' port target packet now out) := by
    obtain ⟨id, flow, size, ecn, kind⟩ := packet
    unfold scalar.switch.TransitionState.switch_hpcc_dequeue scalar.TransitionState.deliver_hpcc_int scalar.TransitionState.install_hpcc_int_at
    cases kind <;> walk <;> rfl
  exact this _ _ run run _ _ rfl rfl

theorem launch_keeps {target s} (run : scalar.switch.TransitionState.launch H x n parent port packet target out = ok (.Ok s, y, out')) : y.packets = x.packets ∧ ∃ d a, s = .Service packet.id d a target := by
  have : Agree (Step fun s _ y _ => y.1.packets = x.packets ∧ ∃ d a, s = .Service packet.id d a target) (scalar.switch.TransitionState.launch H x n parent port packet target out)
      (scalar.switch.TransitionState.launch H x n parent port packet target out) := by
    unfold scalar.switch.TransitionState.launch
    walk <;> first
      | exact ⟨_, _, rfl⟩
      | exact dequeue_keeps ‹_›
      | rfl
  exact this _ _ run run _ _ rfl rfl

/-- A pause frame leaves first, and it brings no blocks. The packet stays in the table. -/
theorem publish_adds {slot : Usize} {plan} {d a : U64} {target} (there : Stored x.packets packet)
    (run : scalar.switch.TransitionState.publish_switch_children x slot parent plan (.Service packet.id d a target) children = ok (.Ok (), y, c)) :
    Stored y.packets packet ∧ ∃ mid seq last, Adds n parent y children mid ∧ scalar.pfc.egress.Suffix.emit (.Service packet.id d a target) parent seq mid = ok (.Ok (), last, c) := by
  have ⟨s, read⟩ : ∃ s, x.switch_states.val[slot.val]? = some s := by
    unfold scalar.switch.TransitionState.publish_switch_children at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨⟨s, _⟩, lent, _⟩ := bound run
    exact ⟨s, (SwitchArm.taken lent).1⟩
  obtain ⟨mid, cursor, last, states, ps, batch, emit, free, whole, inv, table, -, -⟩ := SwitchReady.published read there.1 run
  obtain ⟨e, here, kind⟩ := there.2
  replace here : packets x packet.id.val = some e := here
  have grown := (EventProof.batch_result batch).2.2
  have sorted : StoreProof.StoreInv StoreProof.payloadOf y.packets := by rw [whole]; exact inv
  generalize AdaptiveProof.Publication.publishPlan s.queues.val plan = selected at batch table grown free
  cases selected with
  | none =>
    refine ⟨⟨sorted, e, by change packets y _ = _; rw [table]; exact here, kind⟩, mid, cursor, last, ⟨[], by simpa [ControlFrame.frameOf] using grown, nofun⟩, emit⟩
  | some plan =>
  cases is : ControlFrame.pfcFrame x.image plan parent s.next_origin_seq with
  | none =>
    simp only [ControlFrame.frameOf, Option.bind_some, is, Option.map_none] at batch table grown
    refine ⟨⟨sorted, e, by change packets y _ = _; rw [table]; exact here, kind⟩, mid, cursor, last, ⟨[], by simpa using grown, nofun⟩, emit⟩
  | some f =>
    simp only [ControlFrame.frameOf, Option.bind_some, is, Option.map_some] at batch table grown free
    have ne : packet.id.val ≠ f.event.payload.val := fun eq => by have := free _ rfl; dsimp only at this; rw [← eq, here] at this; cases this
    have arrives : f.event.kind = .RemoteArrival := by
      unfold ControlFrame.pfcFrame ControlFrame.sentOver at is
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at is
      obtain ⟨_, _, _, _, _, _, _, _, is⟩ := is
      cases is; rfl
    refine ⟨⟨sorted, e, by change packets y _ = _; rw [table]; exact (if_neg ne).trans here, kind⟩, mid, cursor, last, ⟨[f.event], by simpa using grown, fun e' mem => ?_⟩, emit⟩
    cases List.mem_singleton.mp mem
    refine ⟨fun no => (no arrives).elim, fun _ ⟨e', here', yes⟩ => ?_⟩
    rw [table] at here'
    cases (if_pos rfl).symm.trans here'
    cases yes

theorem noted {slot threshold row r} (run : scalar.switch.TransitionState.observe_service x n parent slot packet threshold row = ok (r, y)) : y.packets = x.packets := by
  obtain ⟨_, rfl⟩ := SwitchReady.observed run; rfl

/-- **The end of a start.** The serial engine moves the blocks of the packet in the middle. It could move them last. A run without SACK moves none. -/
theorem closes_over {target plan transition row bit b} (there : Stored x.packets packet) (run : closes H C x n parent port packet target plan transition row children out bit = ok (.Ok b, y, c, out')) :
    ∃ z, closing H x n parent port packet target plan transition row children out bit = ok (.Ok b, z, c, out') ∧ HandedOver n z y ∧
      (z.local_node = none → Handing n parent children c z y ∨ (y = z ∧ C = false)) := by
  cases C with
  | false => exact ⟨y, by rw [← closes_plain (C := false) nofun]; exact run, .none .., fun _ => .inr ⟨rfl, rfl⟩⟩
  | true =>
  cases kind : carries packet.kind with
  | false =>
    rw [closes_plain fun _ => kind] at run
    refine ⟨y, run, .none .., fun whole => .inl ?_⟩
    unfold closing at run
    obtain ⟨⟨r, x₁⟩, note, run⟩ := bound run
    opens at run
    cases r with
    | Err => stopped run
    | Ok =>
    kept run
    obtain ⟨⟨r, x₂, o⟩, launch, run⟩ := bound run
    opens at run
    cases r with
    | Err => stopped run
    | Ok s =>
    kept run
    obtain ⟨⟨r, x₃, c'⟩, publish, run⟩ := bound run
    opens at run
    cases r with
    | Err => stopped run
    | Ok =>
    kept run
    cases same run
    obtain ⟨table, d, a, rfl⟩ := launch_keeps launch
    obtain ⟨there', mid, seq, last, adds, emit⟩ := publish_adds (n := n) (table ▸ noted note ▸ there) publish
    exact .after adds (.sent emit whole there'.2 rfl (by unfold Pass; rw [if_neg (by rw [kind]; nofun)]))
  | true =>
  unfold closes at run
  simp only [HostArm.SackTable.carries_eq] at run
  unfold closing
  obtain ⟨⟨r, x₂⟩, note, run⟩ := bound run
  rw [note, bind_ok]
  opens at run
  cases r with
  | Err => stopped run
  | Ok =>
  kept run
  simp only [kind, bind_ok, if_true, uncurry, core.result.Result.Insts.CoreOpsTry.branch] at run ⊢
  obtain ⟨⟨r, x₃⟩, forward, run⟩ := bound run
  opens at run
  cases r with
  | Err => stopped run
  | Ok =>
  kept run
  obtain ⟨⟨r, x₄, o⟩, launch, run⟩ := bound run
  opens at run
  cases r with
  | Err => stopped run
  | Ok s =>
  kept run
  obtain ⟨⟨r, x₅, c'⟩, publish, run⟩ := bound run
  opens at run
  cases r with
  | Err => stopped run
  | Ok =>
  kept run
  cases same run
  have R := Rowed.forward forward
  obtain ⟨⟨d, a, rfl⟩, w, z₄, quiet, launch', L, L'⟩ := launch_over R kind launch
  obtain ⟨_, forward', L''⟩ := L.forward all_still quiet forward
  rw [show x₃.packets = x₂.packets by rw [R.rest], show x₃.observed_packets = x₂.observed_packets by rw [R.rest]] at L'
  cases L'.unique L''
  have R' := Rowed.forward forward'
  obtain ⟨w', ps, z, quiet', publish', M, M'⟩ := publish_over R' publish
  obtain ⟨_, last', M''⟩ := M.forward all_still quiet' forward'
  rw [show x₄.observed_packets = z₄.observed_packets by rw [R'.rest]] at M'
  cases M'.unique M''
  have pass : Pass z y n target packet := by unfold Pass; rw [if_pos kind]; exact last'
  have table : x₄.packets = x.packets := (launch_keeps launch).1.trans ((by rw [R.rest] : x₃.packets = x₂.packets).trans (noted note))
  obtain ⟨there', mid, seq, last, adds, emit⟩ := publish_adds (n := n) (table ▸ there) publish
  refine ⟨z, ?_, ⟨target, packet, pass⟩, fun whole => .inl (.after adds (.sent emit whole there'.2 rfl pass))⟩
  rw [launch']
  simp only [bind_ok, uncurry]
  rw [publish']
  simp only [bind_ok, uncurry]

end LocalProof
