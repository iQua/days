import Proof.Round.Whole
import Proof.Local.SwitchTxReady
import Proof.Dispatch.PortFacts

/-! # The third flag of a worker

A worker always calls the dispatcher with the flag for ports that trim, mark at departure or carry SACK blocks. The serial engine sets it only if the image has
such a port. `Calls.lower`: at a worker whose ports neither trim nor mark at departure, the call without the flag gives the same result. The blocks play no
part in it: a worker does not move them inside a call. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DispatchProof LocalProof
open DispatchProof.Completion (bound same)
open DispatchProof.SwitchArm (atDeparture trimOf)
open DispatchProof.Sizes (Holds Holds.back Holds.back' Holds.bind Holds.pair Holds.fail Holds.pure)

/-- If the first call returns, then the second one returns the same. -/
def Goes {α : Type} (m m' : Result α) : Prop := ∀ a, m = ok a → m' = ok a

theorem Goes.refl {α : Type} (m : Result α) : Goes m m := fun _ => id
theorem Goes.of {α : Type} {m m' : Result α} (eq : m = m') : Goes m m' := eq ▸ .refl m
theorem Goes.bind {α β : Type} {m m' : Result α} {k k' : α → Result β} (first : Goes m m') (rest : ∀ a, m = ok a → Goes (k a) (k' a)) : Goes (m >>= k) (m' >>= k') := fun b run => by
  obtain ⟨a, one, two⟩ := bound run
  rw [first a one, bind_tc_ok]; exact rest a one b two
theorem Goes.then {α β : Type} {m : Result α} {k k' : α → Result β} (rest : ∀ a, m = ok a → Goes (k a) (k' a)) : Goes (m >>= k) (m >>= k') := .bind (.refl m) rest

/-! ## The ports -/

/-- The port neither trims nor marks at departure. -/
def Plainly (u : image.SwitchQueueState) : Prop := atDeparture u.drop_mark = none ∧ trimOf u.pfc = none

/-- No port of the first switch trims or marks at departure. A worker has only this one. -/
def Plain (v : alloc.vec.Vec image.SwitchState) : Prop := ∀ s, v.val[0]? = some s → ∀ u ∈ s.queues.val, Plainly u

/-- **The state of a worker whose ports neither trim nor mark at departure.** -/
structure Untuned (l : State) : Prop where
  away : l.local_node ≠ none
  ports : Plain l.switch_states

theorem back_all {α : Type} {P : α → Prop} {v : alloc.vec.Vec α} {i : Usize} {a : α} {back} (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (a, back))
    (all : ∀ x ∈ v.val, P x) : P a ∧ ∀ b, P b → ∀ x ∈ (back b).val, P x := by
  obtain ⟨here, wrote⟩ := SwitchArm.taken run
  refine ⟨all _ (List.mem_of_getElem? here), fun b new x mem => ?_⟩
  rw [wrote b] at mem
  rcases List.mem_or_eq_of_mem_set mem with old | rfl
  · exact all x old
  · exact new

/-- A write to a switch keeps the ports of the first switch, if it keeps those of its own switch. -/
theorem Plain.passes {v : alloc.vec.Vec image.SwitchState} {i : Usize} {s back} {s' : image.SwitchState}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) v i = ok (s, back)) (U : Plain v)
    (keeps : (∀ u ∈ s.queues.val, Plainly u) → ∀ u ∈ s'.queues.val, Plainly u) : Plain (back s') := by
  obtain ⟨here, wrote⟩ := SwitchArm.taken run
  intro s₀ first
  rw [wrote s', List.getElem?_set] at first
  split at first
  · rename_i zero
    rw [zero] at here
    split at first <;> cases first
    exact keeps (U s here)
  · exact U s₀ first

/-- A write to one port. -/
theorem Plain.wrote {v : alloc.vec.Vec image.SwitchState} {i j : Usize} {s u back back'} {u' : image.SwitchQueueState} {s' : image.SwitchState} (queues : s'.queues = back' u')
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) v i = ok (s, back))
    (run' : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) s.queues j = ok (u, back')) (keeps : Plainly u → Plainly u') (U : Plain v) : Plain (back s') :=
  Plain.passes run U fun here => by
    obtain ⟨own, wrote'⟩ := back_all (P := Plainly) run' here
    exact queues ▸ wrote' u' (keeps own)

/-- A write to a switch that leaves its ports. -/
theorem Plain.passed {v : alloc.vec.Vec image.SwitchState} {i : Usize} {s back} {s' : image.SwitchState} (queues : s'.queues = s.queues)
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) v i = ok (s, back)) (U : Plain v) : Plain (back s') :=
  Plain.passes run U fun here => queues ▸ here

theorem Plain.own {v : alloc.vec.Vec image.SwitchState} {i j : Usize} {x : image.SwitchState × (image.SwitchState → alloc.vec.Vec image.SwitchState)} {y : image.SwitchQueueState × (image.SwitchQueueState → alloc.vec.Vec image.SwitchQueueState)}
    (zero : i.val = 0) (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchState) v i = ok x)
    (run' : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) x.1.queues j = ok y) (U : Plain v) : Plainly y.1 :=
  U _ (zero ▸ (SwitchArm.taken run).1) _ (List.mem_of_getElem? (SwitchArm.taken run').1)

/-- A worker finds its switch at the first place. -/
theorem worker_slot {l : State} {n : Node} {i : Usize} (away : l.local_node ≠ none) (slot : scalar.TransitionState.local_state_slot l n = ok (.Ok i)) : i.val = 0 := by
  cases node : l.local_node with
  | none => exact absurd node away
  | some k =>
    simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, node] at slot
    obtain ⟨b, _, slot⟩ := bound slot
    cases b with
    | true => cases ok_injective slot; rfl
    | false => cases ok_injective slot

theorem trim_pfc {H : Bool} {c : Option image.SwitchLinkControl} {o back} (run : image.SwitchLinkControl.pfc_in_mut H c = ok (o, back)) (x) : trimOf (back x) = trimOf c := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _ | _, _, _⟩) <;> cases H <;> cases same run <;> cases x <;> rfl

theorem trim_ingresses {H : Bool} {c : Option image.SwitchLinkControl} {z s back} (run : scalar.switch.ingresses_mut H c z = ok (s, back)) {x o r} (now : back x = (o, r)) : trimOf o = trimOf c := by
  unfold scalar.switch.ingresses_mut at run
  obtain ⟨⟨p, back'⟩, lent, run⟩ := bound run
  cases p with
  | none => simp only [lift, bind_ok] at run; cases same run; cases now; exact trim_pfc lent _
  | some _ => simp only [lift, bind_ok] at run; cases same run; cases now; exact trim_pfc lent _

theorem none_trims {q : image.SwitchQueueState} (plain : Plainly q) : image.SwitchQueueState.trim_state q = ok none := by rw [SwitchArrive.trim_read, plain.2]

/-- Closes a state after some writes to a port. -/
macro "untuned" U:term : tactic => `(tactic| first
  | exact $U
  | (refine ⟨(Untuned.away $U :), ?_⟩
     repeat first
       | exact (Untuned.ports $U :)
       | (refine Plain.wrote rfl ‹_› ‹_› ?_ ?_
          · first | exact id | exact fun own => ⟨own.1, (trim_pfc ‹_› _).trans own.2⟩ | exact fun own => ⟨own.1, (trim_ingresses ‹_› rfl).trans own.2⟩)
     done))

/-! ## The start of a transmission -/

variable {H S : Bool} {l : State} {n : Node} {a : event.Event}

theorem serve_head_keeps {port} (U : Untuned l) : Holds (scalar.switch.TransitionState.serve_head S l a port) fun v => Untuned v.2 := by
  unfold scalar.switch.TransitionState.serve_head
  unwind
  all_goals untuned U

theorem serve_first_keeps {port} (U : Untuned l) : Holds (scalar.switch.TransitionState.serve_first H S l n a port) fun v => Untuned v.2 := by
  unfold scalar.switch.TransitionState.serve_first
  unwind
  all_goals untuned U

theorem eligible_untuned {port} (U : Untuned l) : Holds (scalar.switch.TransitionState.eligible_packets H l port) fun v => Untuned v.2 := by
  unfold scalar.switch.TransitionState.eligible_packets
  unwind
  all_goals untuned U

theorem Untuned.started {l l' : State} {i p x} (run : scalar.TransitionState.start_transmission l' i p = ok (x, l)) (U : Untuned l') : Untuned l := by
  unfold scalar.TransitionState.start_transmission at run
  obtain ⟨_, _, run⟩ := bound run
  cases same run; exact ⟨U.away, U.ports⟩

theorem serve_round_robin_keeps {port} (U : Untuned l) : Holds (scalar.switch.TransitionState.serve_round_robin H S l n a port) fun v => Untuned v.2 := by
  unfold scalar.switch.TransitionState.serve_round_robin
  refine .bind fun x one => ?_
  replace U : Untuned x.2 := eligible_untuned U x one
  unwind
  all_goals first
    | untuned U
    | (refine Untuned.started (x := (_ : core.result.Result _ _ × State).1) ‹_› ?_; untuned U)

/-! ## The two calls agree -/

theorem Untuned.here {l : State} (U : Untuned l) {i j : Usize} {s u} (zero : i.val = 0) (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.SwitchState) l.switch_states i = ok s)
    (run' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.SwitchQueueState) s.queues j = ok u) : Plainly u :=
  U.ports _ (zero ▸ Completion.looked run) _ (List.mem_of_getElem? (Completion.looked run'))

theorem serve_lower {port} (zero : port.state_slot.val = 0) (U : Untuned l) : Goes (scalar.switch.TransitionState.serve H S true l n a port) (scalar.switch.TransitionState.serve H S false l n a port) := by
  unfold scalar.switch.TransitionState.serve
  try simp only [if_true, Bool.false_eq_true, if_false]
  refine .then fun ss one => .then fun u two => ?_
  rw [none_trims (U.here zero one two)]
  try simp only [bind_ok]
  exact .refl _

theorem serve_untuned {port} (U : Untuned l) : Holds (scalar.switch.TransitionState.serve H S false l n a port) fun v => Untuned v.2 := by
  unfold scalar.switch.TransitionState.serve
  simp only [Bool.false_eq_true, if_false]
  refine .bind fun _ _ => .bind fun _ _ => .bind fun high none' => ?_
  cases same none'
  try dsimp only
  refine .bind fun _ _ => ?_
  split
  · refine .bind fun _ _ => ?_
    split
    · exact serve_first_keeps U
    · exact serve_head_keeps U
  · exact serve_round_robin_keeps U

theorem ready_lower {children} {out} (U : Untuned l) :
    Goes (scalar.switch.TransitionState.switch_tx_ready_with H S true l n a children out) (scalar.switch.TransitionState.switch_tx_ready_with H S false l n a children out) := by
  rw [switches_as, switches_as]
  unfold switchOf
  try simp only [if_true, Bool.false_eq_true, if_false]
  refine .then fun r find => .then fun cf flow => ?_
  cases cf with
  | Break => exact .refl _
  | Continue val =>
  have zero : val.1.val = 0 := worker_slot U.away (port_slot (find.trans (congrArg ok (DispatchProof.Sizes.went flow))))
  dsimp only
  refine .then fun ss _ => .then fun queue _ => ?_
  cases queue.egress_link with
  | none => exact .refl _
  | some egress =>
  dsimp only
  refine .then fun o _ => ?_
  split
  · exact .refl _
  refine .bind (serve_lower zero U) ?_
  rintro ⟨r₁, x⟩ ran
  have V : Untuned x := serve_untuned U _ (serve_lower zero U _ ran)
  dsimp only [uncurry]
  refine .then fun cf _ => ?_
  cases cf with
  | Break => exact .refl _
  | Continue served =>
  cases served with
  | none => exact .refl _
  | some sp =>
  dsimp only
  refine .then fun _ _ => ?_
  have close : ∀ {plan transition row bit} {packet : Packet} {target}, Goes (closes H true x n a ⟨val.1, val.2, egress⟩ packet target plan transition row children out bit)
      (closes H false x n a ⟨val.1, val.2, egress⟩ packet target plan transition row children out bit) := by
    intros
    unfold closes
    try simp only [if_true, Bool.false_eq_true, if_false]
    refine .then ?_
    rintro ⟨r₂, y⟩ note
    have away : y.local_node.isNone = false := by
      obtain ⟨_, rfl⟩ := SwitchReady.observed note
      cases node : x.local_node with
      | none => exact (V.away node).elim
      | some => simp [node]
    dsimp only [uncurry]
    refine .then fun cf _ => ?_
    cases cf with
    | Break => exact .refl _
    | Continue _ =>
    dsimp only
    simp only [HostArm.SackTable.carries_eq, bind_ok, uncurry]
    split
    · have still : scalar.sack.TransitionState.forward_sack y n ‹_› ‹Packet› = ok (.Ok (), y) := by
        unfold scalar.sack.TransitionState.forward_sack
        simp only [core.option.Option.is_none, away, Bool.false_eq_true, if_false]
      rw [still]
      simp only [bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
      exact .refl _
    · exact .refl _
  intro w run
  obtain ⟨ss', one, run⟩ := bound run
  obtain ⟨u, two, run⟩ := bound run
  have plain := (V.here zero one two).1
  cases mark : u.drop_mark with
  | TailDrop => rw [mark] at run; exact close _ run
  | EcnRamp => rw [mark] at run; exact close _ run
  | EcnRampAtDeparture => rw [mark] at plain; cases plain

/-! ## An arrival -/

theorem ramp_low {ramp bytes d seed t q i} : Holds (scalar.ecn_ramp_action ramp bytes d seed t q i) (· ≠ .Trim) := by
  unfold scalar.ecn_ramp_action
  refine .bind fun _ _ => .bind fun _ _ => ?_
  split <;> exact .pure nofun

theorem decide_low {pol cap wait bytes d seed e q} : Holds (scalar.queue.decide pol cap wait bytes d seed e q) fun v => ∀ a, v = .Ok a → a ≠ .Trim := by
  unfold scalar.queue.decide scalar.taildrop_action
  repeat' first
    | refine Holds.back fun _ => ?_
    | refine Holds.back' fun _ => ?_
    | refine Holds.bind fun _ _ => ?_
    | exact Holds.fail
    | refine Holds.pure ?_
    | dsimp only
    | split
  all_goals (intro _ eq is; subst is; first | (cases eq; done) | (cases eq; exact ramp_low _ ‹_› rfl))

theorem threshold_low {T : Type} {I : core.ops.function.FnOnce T Unit (core.result.Result scalar.QueueAdmissionAction scalar.ExecutionError)} {ing trig} {c : T}
    (low : Holds (I.call_once c ()) fun v => ∀ a, v = .Ok a → a ≠ .Trim) : Holds (scalar.pfc.threshold.arrive I ing trig c) fun v => ∀ r, v.1 = .Ok r → r.1 ≠ some .Trim := by
  unfold scalar.pfc.threshold.arrive
  unwind
  all_goals (intro _ eq is; cases eq <;> cases is <;> exact low _ ‹_› _ (DispatchProof.Sizes.went ‹_›) rfl)

theorem egress_low {K C T : Type} {L : scalar.pfc.order.Lane K} {R : scalar.pfc.reception.Controllers C}
    {I : core.ops.function.FnOnce T Unit (core.result.Result scalar.QueueAdmissionAction scalar.ExecutionError)} {e id d f inc buf port pend drops} {c : T}
    (low : Holds (I.call_once c ()) fun v => ∀ a, v = .Ok a → a ≠ .Trim) :
    Holds (scalar.pfc.egress.arrive L R I e id d f inc buf port pend drops c) fun v => ∀ o, v.1 = .Ok o → o.choice ≠ some .Trim := by
  unfold scalar.pfc.egress.arrive
  refine .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun x ran => .bind fun cf flow => ?_
  have low := threshold_low low x ran
  cases cf with
  | Break => unwind; exact fun _ eq => nomatch eq
  | Continue val =>
  obtain ⟨choice, update⟩ := val
  replace low := low _ (DispatchProof.Sizes.went flow)
  dsimp only [uncurry] at low ⊢
  refine .bind fun y same₁ => ?_
  have first : y.1 = choice := by
    cases choice with
    | none => cases same same₁; rfl
    | some => obtain ⟨_, _, last⟩ := bound same₁; cases same last; rfl
  obtain ⟨c, kept, mark⟩ := y
  cases first
  refine .either (fun _ => ?_) (fun _ => ?_)
  · refine .bind fun _ _ => .bind fun z same₂ => ?_
    have second : z.1 = c := by
      cases c with
      | none => cases same same₂; rfl
      | some => obtain ⟨_, _, last⟩ := bound same₂; cases same last; rfl
    unwind
    all_goals (intro _ eq is; cases eq <;> exact low (second.symm.trans is))
  · unwind
    all_goals (intro _ eq is; cases eq <;> exact low is)

theorem arrive_low {K C T : Type} {L : scalar.pfc.order.Lane K} {R : scalar.pfc.reception.Controllers C} {W : scalar.queue.Waiting T} {e id d f inc pol cap seed buf port pend drops q place} :
    Holds (scalar.queue.arrive L R W e id d f inc pol cap seed buf port pend drops q place none) fun v => ∀ o, v.1 = .Ok o → o.choice ≠ some .Trim := by
  unfold scalar.queue.arrive
  refine .bind fun _ _ => .bind fun x ran => ?_
  have low := egress_low (I := scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError L R W) (c := (none, _)) decide_low x ran
  unwind
  all_goals exact low

theorem decide_lower {d slot q} (zero : slot.val = 0) (U : Untuned l) :
    Goes (scalar.switch.TransitionState.decide_arrival H S true l n a d slot q) (scalar.switch.TransitionState.decide_arrival H S false l n a d slot q) := by
  unfold scalar.switch.TransitionState.decide_arrival
  try simp only [if_true, Bool.false_eq_true, if_false]
  refine .then fun ss _ => .then fun u _ => .then fun _ _ => .then fun r _ => .then fun cf _ => ?_
  cases cf with
  | Break => exact .refl _
  | Continue val =>
  dsimp only
  refine .then fun r _ => .then fun cf _ => ?_
  cases cf with
  | Break => exact .refl _
  | Continue f =>
  dsimp only
  refine .then fun o _ => ?_
  split
  · refine .then fun r _ => .then fun cf _ => ?_
    cases cf with
    | Break => exact .refl _
    | Continue into =>
    dsimp only
    refine .then fun s lent => .then fun _ _ => .then fun r _ => .then fun cf _ => ?_
    cases cf with
    | Break => exact .refl _
    | Continue count =>
    dsimp only [uncurry]
    refine .then fun u lent' => .then fun v _ => .then fun b _ => ?_
    rw [none_trims (Plain.own zero lent lent' U.ports)]
    simp only [bind_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
    exact .refl _
  · refine .then fun s lent => .then fun _ _ => .then fun r _ => .then fun cf _ => ?_
    cases cf with
    | Break => exact .refl _
    | Continue count =>
    dsimp only [uncurry]
    refine .then fun u lent' => .then fun v _ => .then fun b _ => ?_
    rw [none_trims (Plain.own zero lent lent' U.ports)]
    simp only [bind_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
    exact .refl _

theorem rank_keeps {u d now rate i} : Holds (scalar.switch.rank u d now rate i) fun v => v.2.drop_mark = u.drop_mark ∧ v.2.pfc = u.pfc := by
  unfold scalar.switch.rank
  unwind
  all_goals exact ⟨rfl, rfl⟩

theorem decide_keeps {d slot q} (U : Untuned l) :
    Holds (scalar.switch.TransitionState.decide_arrival H S false l n a d slot q) fun v => Untuned v.2 ∧ ∀ o, v.1 = .Ok o → o.choice ≠ some .Trim := by
  unfold scalar.switch.TransitionState.decide_arrival
  try simp only [Bool.false_eq_true, if_false]
  unwind
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | (intro _ eq; cases eq; done)
    | (intro o eq; cases eq; exact arrive_low _ ‹_› _ (DispatchProof.Sizes.went ‹_›))
    | untuned U
    | exact ⟨(U.away :), Plain.passed rfl ‹_› (U.ports :)⟩
    | (refine ⟨(U.away :), Plain.wrote rfl ‹_› ‹_› (fun own => ?_) (U.ports :)⟩
       have k := rank_keeps _ ‹scalar.switch.rank _ _ _ _ _ = ok _›
       exact ⟨(congrArg _ k.1).trans own.1, (congrArg trimOf k.2).trans ((trim_pfc ‹_› _).trans own.2)⟩)

theorem record_lower {x : State} {t : event.NodeId} {d o} (low : o.choice ≠ some .Trim) :
    Goes (scalar.switch.TransitionState.record_admission true x t a d o) (scalar.switch.TransitionState.record_admission false x t a d o) := by
  unfold scalar.switch.TransitionState.record_admission
  try simp only [if_true, Bool.false_eq_true, if_false]
  intro v run
  obtain ⟨b, which, run⟩ := bound run
  have : b = false := by
    split at which
    · exact (same which).symm
    · split at which <;> first | exact (same which).symm | exact (low ‹_›).elim
  subst this
  simpa using run

theorem record_keeps {row} (U : Untuned l) : Holds (scalar.pfc.egress.record scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink l row) fun v => Untuned v.2 := by
  unfold scalar.pfc.egress.record
  refine .bind fun _ _ => ?_
  split
  · exact .pure U
  · split
    · exact .pure U
    · refine .bind fun x run => .pure ?_
      unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.push at run
      obtain ⟨_, _, last⟩ := bound run
      cases same last
      exact ⟨U.away, U.ports⟩

theorem queued_lower {d children} (U : Untuned l) :
    Goes (scalar.switch.TransitionState.queued_arrival H S true l n a d children) (scalar.switch.TransitionState.queued_arrival H S false l n a d children) := by
  unfold scalar.switch.TransitionState.queued_arrival
  try simp only [if_true, Bool.false_eq_true, if_false]
  refine .then fun r find => .then fun cf flow => ?_
  cases cf with
  | Break => exact .refl _
  | Continue val =>
  have zero : val.1.val = 0 := worker_slot U.away (port_slot (find.trans (congrArg ok (DispatchProof.Sizes.went flow))))
  dsimp only
  refine .then fun ss _ => .then fun u _ => .then fun o _ => ?_
  split
  · exact .refl _
  refine .then fun _ _ => .then fun _ _ => .bind (decide_lower zero U) ?_
  rintro ⟨r, x⟩ ran
  obtain ⟨V, low⟩ := decide_keeps U _ (decide_lower zero U _ ran)
  dsimp only [uncurry]
  refine .then fun cf flow => ?_
  cases cf with
  | Break => exact .refl _
  | Continue o =>
  replace low := low _ (DispatchProof.Sizes.went flow)
  dsimp only
  refine .then fun _ _ => .then fun y note => ?_
  have W : Untuned y.2 := record_keeps V _ note
  refine .bind ?_ fun _ _ => .bind (record_lower low) fun _ _ => .refl _
  cases y.1 with
  | false => exact .refl _
  | true =>
  simp only [if_true]
  refine .bind ?_ fun _ _ => .refl _
  intro v run
  obtain ⟨data, _, run⟩ := bound run
  obtain ⟨t, inner, run⟩ := bound run
  cases data with
  | true =>
    simp only [if_true] at inner
    obtain ⟨w, seen, last⟩ := bound inner
    cases same last; cases same run
    rw [seen, bind_ok]
  | false =>
    simp only [Bool.false_eq_true, if_false] at inner
    obtain ⟨_, one, inner⟩ := bound inner
    obtain ⟨_, two, inner⟩ := bound inner
    rw [none_trims (W.here zero one two)] at inner
    simp only [bind_ok, core.option.Option.is_none, Option.isNone_none, if_true] at inner
    obtain ⟨w, seen, last⟩ := bound inner
    cases same last; cases same run
    rw [seen, bind_ok]

theorem arrival_lower {children} (U : Untuned l) :
    Goes (scalar.switch.TransitionState.switch_remote_arrival H S true l n a children) (scalar.switch.TransitionState.switch_remote_arrival H S false l n a children) := by
  unfold scalar.switch.TransitionState.switch_remote_arrival
  refine .then fun r _ => .then fun cf _ => ?_
  cases cf with
  | Break => exact .refl _
  | Continue d =>
  dsimp only
  cases d.kind <;> first | exact queued_lower U | exact .refl _

/-! ## The dispatchers -/

theorem Untuned.probed {l : State} (U : Untuned l) (probe) : Untuned { l with stage_probe := probe } := ⟨U.away, U.ports⟩

/-- A routing decision can only write the sprayer. In particular it cannot
    enable marking or trimming between dispatch and admission. -/
theorem Untuned.routed {l : State} (U : Untuned l) (node : Node) (id : event.PayloadId) :
    Sizes.Holds (scalar.adaptive.TransitionState.adaptive_choice l node id) fun res => Untuned res.2 := by
  have install (v) : Sizes.Holds (scalar.TransitionState.install_spray_choice l id v) Untuned := by
    unfold scalar.TransitionState.install_spray_choice
    unwind <;> exact ⟨U.away, U.ports⟩
  unfold scalar.adaptive.TransitionState.adaptive_choice scalar.adaptive.TransitionState.choose_uplink
  unwind
  all_goals first
    | exact U
    | (have kept := install _ _ ‹scalar.TransitionState.install_spray_choice _ _ _ = _›
       exact ⟨kept.away, kept.ports⟩)

theorem selected_lower {h children out} (U : Untuned l) :
    Goes (scalar.TransitionState.dispatch_selected H S true l n h a children out) (scalar.TransitionState.dispatch_selected H S false l n h a children out) := by
  unfold scalar.TransitionState.dispatch_selected
  refine .then fun probe _ => ?_
  cases h with
  | SwitchTxReady => exact .bind (ready_lower (U.probed probe)) fun _ _ => .refl _
  | SwitchRemoteArrival =>
    cases S with
    | false => exact .bind (arrival_lower (U.probed probe)) fun _ _ => .refl _
    | true =>
      refine .then fun pair run => ?_
      obtain ⟨r, y⟩ := pair
      have kept := (U.probed probe).routed _ _ _ run
      refine .then fun cf _ => ?_
      cases cf with
      | Break => exact .refl _
      | Continue => exact .bind (arrival_lower kept) fun _ _ => .refl _
  | _ => exact .refl _

set_option maxHeartbeats 1600000 in
theorem swift_lower {h children} (U : Untuned l) :
    Goes (scalar.TransitionState.dispatch_swift_selected S true l n h a children) (scalar.TransitionState.dispatch_swift_selected S false l n h a children) := by
  have base {h} : Goes (scalar.TransitionState.dispatch_selected false S true l n h a children none) (scalar.TransitionState.dispatch_selected false S false l n h a children none) := selected_lower U
  unfold scalar.TransitionState.dispatch_swift_selected
  refine .then fun b _ => ?_
  split
  · split
    · exact .bind base fun _ _ => .refl _
    · exact .refl _
    · exact .bind base fun _ _ => .refl _
    · refine .then fun r _ => .then fun cf _ => ?_
      cases cf with
      | Break => exact .refl _
      | Continue d =>
      dsimp only
      cases d.kind <;> first
        | exact .refl _
        | (refine .then fun o _ => ?_
           cases o with
           | none => exact .bind base fun _ _ => .refl _
           | some => exact .refl _)
    all_goals first
      | exact .bind base fun _ _ => .refl _
      | (refine .then fun o _ => .bind (.of (by cases o <;> rfl)) fun b _ => ?_
         split
         · exact .refl _
         · refine .bind (.of (by cases o <;> rfl)) fun b _ => ?_
           split
           · exact .refl _
           · exact .bind base fun _ _ => .refl _)
      | (refine .then fun r _ => .then fun cf _ => ?_
         cases cf with
         | Break => exact .refl _
         | Continue d =>
         dsimp only
         cases d.kind <;> first | exact .bind base fun _ _ => .refl _ | exact .refl _)
      | exact .refl _
  · exact .bind base fun _ _ => .refl _

/-- **A worker without a port that trims or marks at departure may call the dispatcher without the flag.** -/
theorem Calls.lower {F : Bool} {l' : State} {cs} (U : Untuned l) (run : Calls H S F true n a l l' cs) : Calls H S F false n a l l' cs := by
  obtain ⟨h, out, target, call, eq⟩ := run
  refine ⟨h, out, target, ?_, eq⟩
  cases F with
  | true => exact swift_lower U _ call
  | false => exact call.imp fun _ => selected_lower U _

end RoundProof
