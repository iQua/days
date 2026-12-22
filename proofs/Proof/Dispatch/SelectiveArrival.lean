import Proof.Dispatch.AnswerCase
import Proof.Dispatch.SelectiveFeedback
import Proof.Dispatch.SelectiveSpares
import Proof.Dispatch.HpccFeedback
import Proof.Dispatch.FeedbackArrival
import Proof.Dispatch.StagePair

/-! # Feedback of selective repeat, as a case of `host_remote_arrival`

`selective_feedback` is the case of a selective ACK or NACK. The pair of its flow has two
records, one in its generator and one in the host's table of selective senders, and the
shipped `feedback_ack` or `feedback_nack` rewrites both (`SelectiveFeedback.lean`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The reaction of the pair -/

/-- Selective feedback with its header. -/
inductive SelectiveSaid where
  | ack (header : roce_selective.RoceSelectiveAckHeader)
  | nack (header : image.RoceAckHeader)

namespace SelectiveSaid

/-- The packet that carries it. -/
def kind : SelectiveSaid → image.PacketKind
  | .ack header => .RoceSelectiveAck header
  | .nack header => .RoceSelectiveNack header

/-- The CE echo. -/
def echo : SelectiveSaid → Bool
  | .ack header => header.ce_echo
  | .nack header => header.ce_echo

/-- The shipped reaction of the pair. -/
def feedback (said : SelectiveSaid) (g : image.FlowGeneratorState) (r : image.RoceGenerator)
    (s : roce_selective.RoceSelectiveSenderState) (node : event.NodeId) (a : Raw) (packet : image.PacketDescriptor)
    (cls : U8) (stop : U64) (full : Bool) :=
  match said with
  | .ack header => scalar.selective.feedback_ack g r s node a packet header cls stop true full
  | .nack header => scalar.selective.feedback_nack g r s node a packet header cls stop full

theorem reaches {said : SelectiveSaid} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {s : roce_selective.RoceSelectiveSenderState} {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor}
    {cls : U8} {stop : U64} :
    Holds (said.feedback g r s node a packet cls stop false) fun v => ∀ res, v.1 = .Ok res →
      ∃ r1 s1, Steps a.key.time_ns r r1 s s1 res.timers.superseded_ns res.timers.timer_ns ∧
        (res.completed_stage ≠ none → Over r1 s1 ∧ s1.exhausted = false) ∧
        Lands g r1 s1 res.timers.superseded_ns res.timers.timer_ns v := by
  intro v run res eq
  cases said
  · obtain ⟨_, _, _, u, r1, s1, _, took, steps, ends, lands⟩ := ack_reaches _ run res eq
    exact ⟨r1, s1, steps, fun some' => ends_over _ took u rfl (ends some').1 (ends some').2, lands⟩
  · obtain ⟨_, _, _, _, r1, s1, _, _, steps, ends, lands⟩ := nack_reaches _ run res eq
    exact ⟨r1, s1, steps, fun some' => (ends some').elim, lands⟩

end SelectiveSaid

/-- What the reaction of a selective pair leaves on its host. -/
structure SelectiveReaction where
  generator : image.FlowGeneratorState
  token : event.PayloadId
  selective : Option roce_selective.HostSelectiveRoceState
  pfc : Option image.HostPfcState
  timers : scalar.qp.Timers
  ended : Option (U64 × U64 × U64)

/-- **The reaction of one selective pair to its feedback.** -/
def SelectiveReacts (node : event.NodeId) (net : image.SimulationImage) (packet : image.PacketDescriptor)
    (said : SelectiveSaid) (sel : Option roce_selective.HostSelectiveRoceState) (pfc : Option image.HostPfcState)
    (position : Usize) (g : image.FlowGeneratorState) (a : Raw) (out : SelectiveReaction) : Prop :=
  ∃ flow r s back res r' s',
    scalar.image_flow net packet.flow = ok (.Ok flow) ∧ g.kind = .Roce r ∧
    scalar.selective.find_sender_mut sel packet.flow = ok (some s, back) ∧
    said.feedback g r s node a packet flow.priority net.stop_time_ns false = ok (.Ok res, out.generator, r', s') ∧
    scalar.host.unpark pfc res.remove_pause_park flow.priority position = ok out.pfc ∧
    out.selective = back (some s') ∧ out.token = r'.pacing_timer_payload ∧ out.timers = res.timers ∧
    out.ended = res.completed_stage

/-- Only a host with selective records reacts. -/
theorem SelectiveReacts.has {node : event.NodeId} {net : image.SimulationImage} {packet : image.PacketDescriptor}
    {said : SelectiveSaid} {sel : Option roce_selective.HostSelectiveRoceState} {pfc : Option image.HostPfcState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw} {out : SelectiveReaction}
    (run : SelectiveReacts node net packet said sel pfc position g a out) : sel ≠ none := by
  rintro rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, find, _⟩ := run
  simp [scalar.selective.find_sender_mut] at find

/-! ## What the reaction keeps -/

/-- The search finds a record of the flow that it looks for. -/
private theorem record_flow {items : Slice Record} {flow : event.FlowId} {position : Usize}
    (run : scalar.flow_position roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow items flow =
      ok (some position)) : ∃ t, items.val[position.val]? = some t ∧ t.flow = flow := by
  obtain ⟨t, at', named⟩ := position_flow run
  exact ⟨t, at', same named⟩

private theorem found_in {old new : roce_selective.HostSelectiveRoceState} {place : Nat} {flow f : event.FlowId}
    (flows : ∀ i : Nat, (old.senders.val[i]?).map (·.flow) = (new.senders.val[i]?).map (·.flow))
    (others : ∀ i : Nat, i ≠ place → new.senders.val[i]? = old.senders.val[i]?)
    (here : ∀ t, old.senders.val[place]? = some t → t.flow = flow) (other : f ≠ flow) {t back}
    (run : scalar.selective.find_sender_mut (some old) f = ok (some t, back)) :
    ∃ back', scalar.selective.find_sender_mut (some new) f = ok (some t, back') := by
  unfold scalar.selective.find_sender_mut at run ⊢
  dsimp only at run ⊢
  obtain ⟨o, search, run⟩ := bound run
  rw [place_kept flows search, bind_ok]
  cases o with
  | none => cases same run
  | some p =>
    obtain ⟨u, at', named⟩ := record_flow search
    have away : p.val ≠ place := fun eq => other (named.symm.trans (here u (eq ▸ at')))
    dsimp only at run ⊢
    obtain ⟨⟨t', put⟩, index, run⟩ := bound run
    have e := same run
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, -⟩ := e
    unfold Slice.index_mut_usize at index ⊢
    obtain ⟨t1, got, index⟩ := bound index
    obtain ⟨rfl, -⟩ := Prod.mk.inj (same index)
    have now := DispatchProof.Route.slice_at got
    have got' : Slice.index_usize new.senders p = ok t1 := by
      unfold Slice.index_usize; simp [others _ away, now]
    rw [got']
    exact ⟨_, by simp only [bind_tc_ok, bind_ok, uncurry]; rfl⟩

/-- **To write back the record of one flow** keeps the records of the other flows. -/
theorem records_kept {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {s s' : Record} {back}
    (found : scalar.selective.find_sender_mut sel flow = ok (some s, back)) (keeps : s'.flow = s.flow) {f : event.FlowId}
    (other : f ≠ flow) : recordFor (back (some s')) f = recordFor sel f := by
  cases sel with
  | none => cases same found
  | some state =>
  unfold scalar.selective.find_sender_mut at found
  dsimp only at found
  obtain ⟨o, search, found⟩ := bound found
  cases o with
  | none => cases same found
  | some position =>
  obtain ⟨u, at', named⟩ := record_flow search
  dsimp only at found
  obtain ⟨⟨s0, put⟩, index, found⟩ := bound found
  have e := same found
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold Slice.index_mut_usize at index
  obtain ⟨s1, read, index⟩ := bound index
  have e := same index
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain rfl := Option.some.inj (at'.symm.trans (DispatchProof.Route.slice_at read))
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at'
  dsimp only
  let new : roce_selective.HostSelectiveRoceState := { state with senders := state.senders.set position s' }
  change recordFor (some new) f = _
  have value : new.senders.val = state.senders.val.set position.val s' := Slice.set_val_eq _ _ _
  have others : ∀ i : Nat, i ≠ position.val → new.senders.val[i]? = state.senders.val[i]? := fun i ne => by
    rw [value, List.getElem?_set_ne ne.symm]
  have mine : new.senders.val[position.val]? = some s' := by rw [value, List.getElem?_set_self inside]
  have flows : ∀ i : Nat, (new.senders.val[i]?).map (·.flow) = (state.senders.val[i]?).map (·.flow) := fun i => by
    by_cases here : i = position.val
    · subst here; rw [mine, at']; exact congrArg some keeps
    · rw [others i here]
  have forth := fun {t back} => found_in (old := state) (new := new) (t := t) (back := back) (fun i => (flows i).symm) others
    (fun t is => by rw [at'] at is; exact Option.some.inj is ▸ named) other
  have back' := fun {t back} => found_in (old := new) (new := state) (t := t) (back := back) flows (fun i ne => (others i ne).symm)
    (fun t is => by rw [mine] at is; exact Option.some.inj is ▸ keeps.trans named) other
  cases one : recordFor (some state) f with
  | some t =>
    unfold recordFor at one
    split at one
    · rename_i has
      obtain ⟨b, look⟩ := has.choose_spec
      obtain ⟨_, look⟩ := forth look
      rw [recordFor_some look]; exact one
    · cases one
  | none =>
    cases two : recordFor (some new) f with
    | none => rfl
    | some t =>
      unfold recordFor at two
      split at two
      · rename_i has
        obtain ⟨b, look⟩ := has.choose_spec
        obtain ⟨_, look⟩ := back' look
        rw [recordFor_some look] at one; cases one
      · cases two

/-- **What the reaction keeps of the host**, and what happens to the timer of the pair. -/
structure SelectiveReacted (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) (a : Raw)
    (out : SelectiveReaction) : Prop where
  flow : out.generator.flow = g.flow
  fixed : fixedOf out.generator = fixedOf g
  records : recorded out.selective = recorded sel
  idle : Counted sel g → Idle g → Idle out.generator
  counted : Counted sel g → Counted out.selective out.generator
  others : Counted sel g → ∀ h, Counted sel h → Counted out.selective h
  kept : ∀ f, f ≠ g.flow → recordFor out.selective f = recordFor sel f
  token : ∃ r, g.kind = .Roce r ∧ out.token = r.pacing_timer_payload
  swap : Counted sel g → ∀ seq, Swap a.target.val a.key.time_ns.val (armedOf sel g) (armedOf out.selective out.generator)
      (out.timers.superseded_ns.map fun t => ⟨.roce out.token.val, t.val⟩)
      ((emits a seq (asks a.target out.token out.timers.tick_ns out.timers.timer_ns)).filter
        fun child => child.kind == .retransmissionTimeout)
  quits : Counted sel g → out.ended ≠ none → Idle out.generator ∧ armedOf out.selective out.generator = none

/-- The three cases of a timer are those of the model. -/
private theorem Turns.swap {a : Raw} {seq : Nat} {token : event.PayloadId} {r r' : image.RoceGenerator} {s s' : Record}
    {released fresh tick : Option U64} (turns : Turns a.key.time_ns r r' s s' released fresh) (rto : 0 < r.rto_ns.val) :
    Swap a.target.val a.key.time_ns.val (pinned token r.rto_deadline_ns (decide (s.active_timer_generation.val ≠ 0)))
      (pinned token r'.rto_deadline_ns (decide (s'.active_timer_generation.val ≠ 0)))
      (released.map fun t => ⟨.roce token.val, t.val⟩)
      ((emits a seq (asks a.target token tick fresh)).filter fun child => child.kind == .retransmissionTimeout) := by
  rw [asked_timer]
  have off : ∀ {d g : U64}, g.val = 0 → pinned token d (decide (g.val ≠ 0)) = none := fun h => by simp [pinned, h]
  have on : ∀ {d g : U64}, g.val ≠ 0 → pinned token d (decide (g.val ≠ 0)) = some ⟨.roce token.val, d.val⟩ :=
    fun h => by simp [pinned, h]
  rcases turns with ⟨rfl, rfl, active, due⟩ | ⟨was, rfl, now', rfl, due⟩ | ⟨rfl, none', rfl⟩
  · rw [active, due]; exact .keep
  · rw [on was, on now']
    refine .renew (child := ⟨⟨r'.rto_deadline_ns.val, eventPhase .retransmissionTimeout, a.target.val, seq + tick.toList.length⟩,
      a.target.val, .retransmissionTimeout, token.val, false⟩) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    change a.key.time_ns.val < r'.rto_deadline_ns.val; omega
  · rw [off none']
    by_cases was : s.active_timer_generation.val = 0
    · rw [off was, ite_eq_right (not_not.mpr was)]; exact .keep
    · rw [on was, ite_eq_left was]; exact .stop

theorem SelectiveReacts.keeps {node : event.NodeId} {net : image.SimulationImage} {packet : image.PacketDescriptor}
    {said : SelectiveSaid} {sel : Option roce_selective.HostSelectiveRoceState} {pfc : Option image.HostPfcState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw} {out : SelectiveReaction} (own : g.flow = packet.flow)
    (run : SelectiveReacts node net packet said sel pfc position g a out) : SelectiveReacted sel g a out := by
  obtain ⟨flow, r, s, back, res, r', s', _, kind, found, react, _, stored, token, timers, ended⟩ := run
  rw [← own] at found
  obtain ⟨r1, s1, steps, ends, lands⟩ := SelectiveSaid.reaches _ react _ rfl
  obtain ⟨settles, ⟨r2, kind', clock⟩, clock', part, released, fresh⟩ := lands _ rfl
  dsimp only at settles kind' clock' part released fresh
  have over : ∀ h, Idle h → Counted sel g → h = g → Over r1 s1 := by
    rintro _ idle counted rfl
    unfold Counted at counted
    rw [kind] at counted
    obtain ⟨total, count, C, _, _⟩ := counted.2 _ _ found
    exact ⟨total, by rw [steps.mtu, steps.total]; exact count, (C.all idle).trans steps.una⟩
  obtain ⟨records, before, now⟩ := found_before found (s' := s') ((congrArg (·.flow) part).trans steps.flow)
  rw [← stored] at records before now
  simp only [clockOf, Prod.mk.injEq] at clock clock'
  have una' : s'.una_ord = s1.una_ord := congrArg (·.una_ord) part
  have una : s.una_ord.val ≤ s'.una_ord.val := by rw [una']; exact steps.una
  have high : s'.high_ord = s.high_ord := (congrArg (·.high_ord) part).trans steps.high
  have below : s.una_ord.val ≤ s.high_ord.val → s'.una_ord.val ≤ s'.high_ord.val := by
    rw [una', show s'.high_ord = s1.high_ord from congrArg (·.high_ord) part]; exact steps.order
  have ready : Counted sel g → Timed r s := fun counted => by
    unfold Counted at counted
    rw [kind] at counted
    obtain ⟨_, _, _, _, timed⟩ := counted.2 _ _ found
    exact timed
  have after : Timed r s → Timed r2 s' := fun was => by
    obtain ⟨rto, runs⟩ := (steps.timer was).1
    exact ⟨by rw [clock.2.2.2.1]; exact rto, by
      rw [show s'.exhausted = s1.exhausted from congrArg (·.exhausted) part,
        show s'.active_timer_generation = s1.active_timer_generation from congrArg (·.active_timer_generation) part, una',
        show s'.high_ord = s1.high_ord from congrArg (·.high_ord) part]; exact runs⟩
  refine ⟨settles.flow, ?_, records, fun counted idle => settles.done (over g idle counted rfl), fun counted => ?_,
    fun counted h old => ?_, fun f other => ?_, ⟨r, kind, by rw [token, clock'.1, steps.token]⟩, fun counted seq => ?_,
    fun counted some' => ?_⟩
  · unfold fixedOf
    rw [kind, kind', settles.flow]
    dsimp only
    rw [clock.1, clock.2.1, clock.2.2.1, steps.token, steps.mtu, steps.total]
  · obtain ⟨back', now⟩ := now
    have was := counted
    unfold Counted at counted ⊢
    rw [kind] at counted
    rw [kind', settles.flow]
    dsimp only at counted ⊢
    refine ⟨fun _ none' => (nomatch same (now.symm.trans none')), fun t back1 some' => ?_⟩
    have e := same (now.symm.trans some')
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, _⟩ := e
    obtain ⟨total, count, C, order, timed⟩ := counted.2 _ _ found
    refine ⟨total, by rw [clock.2.1, clock.2.2.1, steps.mtu, steps.total]; exact count,
      ⟨by rw [high]; exact C.within, fun idle => ?_⟩, below order, after timed⟩
    obtain ⟨total', count', all⟩ := (settles.just idle).elim id fun idle => over g idle was rfl
    rw [steps.mtu, steps.total] at count'
    obtain rfl := same (count.symm.trans count')
    rw [una']; exact all
  · have ready := ready counted
    unfold Counted at old ⊢
    split at old <;> try exact old
    refine ⟨fun back' none' => ?_, fun t back' some' => ?_⟩
    · obtain ⟨_, back0, was, rel⟩ := before none'
      cases rel
      exact old.1 back0 was
    · obtain ⟨_, back0, was, rel⟩ := before some'
      cases rel with
      | some rel =>
      obtain ⟨total, count, C, order, timed⟩ := old.2 _ back0 was
      rcases rel with rfl | ⟨rfl, rfl⟩
      · exact ⟨total, count, C, order, timed⟩
      · exact ⟨total, count, ⟨by rw [high]; exact C.within, fun idle => (C.all idle).trans una⟩, below order, timed.1, (after ready).2⟩
  · rw [stored]
    exact records_kept found ((congrArg (·.flow) part).trans steps.flow) other
  · obtain ⟨back', now⟩ := now
    have ready := ready counted
    have := ((steps.timer ready).2).swap (seq := seq) (token := out.token) (tick := out.timers.tick_ns) ready.1
    unfold armedOf
    rw [kind, kind', settles.flow]
    dsimp only
    rw [recordFor_some found, recordFor_some now]
    dsimp only
    rw [clock.1, clock.2.2.2.2.1, show s'.active_timer_generation = s1.active_timer_generation from congrArg (·.active_timer_generation) part, timers, released, fresh, ← steps.token, ← clock'.1, ← token]
    rw [timers] at this
    exact this
  · obtain ⟨⟨total, count, all⟩, open'⟩ := ends (ended ▸ some')
    refine ⟨settles.done ⟨total, count, all⟩, ?_⟩
    obtain ⟨back', now⟩ := now
    have was := (steps.timer (ready counted)).1.2 open'
    unfold Counted at counted
    rw [kind] at counted
    obtain ⟨total', count', C, _, _⟩ := counted.2 _ _ found
    rw [steps.mtu, steps.total] at count
    obtain rfl := same (count.symm.trans count')
    have within := C.within
    unfold armedOf
    rw [kind', settles.flow]
    dsimp only
    rw [recordFor_some now]
    dsimp only
    rw [show s'.active_timer_generation = s1.active_timer_generation from congrArg (·.active_timer_generation) part]
    refine if_neg ?_
    rw [decide_eq_true_eq, was, steps.high]
    omega

/-! ## The shipped handler -/

/-- **What one successful call does to the run**, without its last part (`AfterPair`). `out` is the pair's reaction. -/
structure SelectiveFeeds (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor)
    (said : SelectiveSaid) (blank children : Children) (s s' : image.HostState)
    (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState) (position : Usize)
    (cursor : U64) (out : SelectiveReaction) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  index : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index)
  generator : s.generators.val[position.val]? = some g
  reacts : SelectiveReacts node.id x.image packet said s.roce_selective (unrecorded s.pfc) position g a
    { out with pfc := unrecorded out.pfc }
  records : recordsOf out.pfc = recordsOf s.pfc
  row : s' = { s with generators := s.generators.set position out.generator, pfc := out.pfc
                      roce_selective := out.selective, next_origin_seq := cursor }
  hosts : states y.hosts = (states x.hosts).set node.state_slot.val s'
  indices : layout y.hosts = layout x.hosts
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = x.local_node
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  flag : y.has_selective_roce = x.has_selective_roce
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) packet.id.val false = .ok (packets y)
  /-- It records the arrival of the feedback. -/
  wrote : Completion.Wrote [.arrived packet a.key .Feedback] x y
  paths : KeepsPaths x y
  sent : scalar.qp.timers node.id a out.token out.timers.tick_ns out.timers.timer_ns
    s.next_origin_seq blank = ok (.Ok (), cursor, children)
  released : y.superseded_timers.val = x.superseded_timers.val ++
    (out.timers.superseded_ns.map fun t => (⟨node.id, out.token, t⟩ : scalar.SupersededTimer)).toList

/-- The borrow of the pair and its reaction, inside one host. -/
theorem selective_reacted {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {said : SelectiveSaid} {blank children : Children} {outcome : scalar.selective.SelectiveFeedbackResult}
    {token : event.PayloadId} (whole : x.local_node = none) (spoken : packet.kind = said.kind)
    (run : scalar.host.TransitionState.selective_feedback x node a packet blank =
      ok (.Ok (outcome, token), y, children)) :
    ∃ s i g position cursor, ∃ out : SelectiveReaction, (states x.hosts)[node.state_slot.val]? = some s ∧
      (indices x.hosts)[node.state_slot.val]? = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      s.generators.val[position.val]? = some g ∧
      SelectiveReacts node.id x.image packet said s.roce_selective (unrecorded s.pfc) position g a
        { out with pfc := unrecorded out.pfc } ∧ recordsOf out.pfc = recordsOf s.pfc ∧
      (∃ hs, y = { x with hosts := hs } ∧ layout hs = layout x.hosts ∧
        states hs = (states x.hosts).set node.state_slot.val { s with
          generators := s.generators.set position out.generator, pfc := out.pfc, roce_selective := out.selective
          next_origin_seq := cursor }) ∧
      scalar.qp.timers node.id a out.token out.timers.tick_ns out.timers.timer_ns s.next_origin_seq blank =
        ok (.Ok (), cursor, children) ∧ token = out.token ∧ outcome.timers = out.timers ∧
      out.ended = outcome.completed_stage := by
  unfold scalar.host.TransitionState.selective_feedback at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok flow =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => cases same run
  | false =>
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, borrow, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => cases same run
  | Ok o =>
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨s, i, g, L, rfl⟩ := lent whole borrow
  simp only at run
  have g_eq : (SourceTick.view s g x.packets).generator = g := rfl
  have pfc_eq : (SourceTick.view s g x.packets).pfc = s.pfc := rfl
  have sel_eq : (SourceTick.view s g x.packets).selective = s.roce_selective := rfl
  rw [g_eq] at run
  cases kind : g.kind <;> simp only [kind] at run
  case Roce q =>
    obtain ⟨⟨o, put⟩, found, run⟩ := bound run
    rw [sel_eq] at found
    simp only [uncurry] at run
    cases o with
    | none => cases same run
    | some w =>
    dsimp only at run
    rw [spoken] at run
    cases said
    case' ack header =>
      simp only [SelectiveSaid.kind] at run
      obtain ⟨⟨r2, g1, q1, w1⟩, react, run⟩ := bound run
      obtain ⟨⟨r3, rest⟩, quiet, eq, silent⟩ := ack_quiet _ react
    case' nack header =>
      simp only [SelectiveSaid.kind] at run
      obtain ⟨⟨r2, g1, q1, w1⟩, react, run⟩ := bound run
      obtain ⟨⟨r3, rest⟩, quiet, eq, silent⟩ := nack_quiet _ react
    all_goals
      obtain rfl : rest = _ := eq
      simp only [uncurry] at run
      cases r2 with
      | Err e => simp at run
      | Ok res =>
      obtain rfl := silent res rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨pfc, unpark, run⟩ := bound run
      rw [pfc_eq] at unpark
      obtain ⟨unpark', records⟩ := unpark_plain unpark
      obtain ⟨⟨r5, cursor, kids⟩, sent, run⟩ := bound run
      simp only [uncurry] at run
      cases r5 with
      | Err e => simp at run
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨hs, write, index, state⟩ := L.back { SourceTick.view s g x.packets with
        generator := g1, pfc := pfc, selective := put (some w1)
        port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }
      have eq := same run
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := eq
      exact ⟨s, i, g, position, cursor, ⟨g1, q1.pacing_timer_payload, put (some w1), pfc, res.timers, res.completed_stage⟩, L.state, L.index,
        L.first, L.generator, ⟨flow, q, w, put, _, q1, w1, look, kind, found, quiet, unpark', rfl, rfl, rfl, rfl⟩, records,
        ⟨hs, write, index, state⟩, sent, rfl, rfl, rfl⟩
  all_goals cases same run

/-- The handler after the note of a congested path, which left `x0`. It is the handler for
    feedback without an echo. -/
private theorem echo_settled {SPRAY : Bool} {x x0 y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {said : SelectiveSaid} {blank children : Children} {sp}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (spoken : packet.kind = said.kind)
    (whole : x.local_node = none) (is : x0 = { x with spray := sp }) (keeps : KeepsPaths x x0)
    (run : scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY x0 node a packet false blank =
      ok (.Ok (), y, children)) :
    ∃ x1 mid s s' i g position cursor out, SelectiveFeeds x x1 node a packet said blank mid s s' i g position cursor out ∧
      AfterPair SPRAY x1 y node a packet out.ended mid children := by
  subst is
  unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival at run
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨r, x1⟩, ends, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨settled, store', drop, paths⟩ := HostReply.delivered (x := { x with spray := sp }) (.inr rfl) store ends
  obtain ⟨hosts1, image1, node1, ledger1, timers1, flag1, switches1⟩ : x1.hosts = x.hosts ∧
      x1.image = x.image ∧ x1.local_node = x.local_node ∧ x1.tcp_sent_segments = x.tcp_sent_segments ∧
      x1.superseded_timers = x.superseded_timers ∧ x1.has_selective_roce = x.has_selective_roce ∧ (x1.switch_states = x.switch_states ∧
        x1.switch_queue_bytes = x.switch_queue_bytes ∧ x1.switch_pfc_orders = x.switch_pfc_orders) := by
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨r1, x2, kids⟩, feed, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => simp at run
  | Ok outcome =>
  obtain ⟨outcome, token⟩ := outcome
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨s, i, g, position, cursor, out, host, index, first, generator, reacts, records,
    ⟨hs, rfl, kept, state⟩, sent, named, timers, over⟩ := selective_reacted (node1.trans whole) spoken feed
  obtain ⟨x3, supersede, run⟩ := bound run
  obtain ⟨ts, rfl, asked⟩ := superseded supersede
  rw [named, timers] at asked
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨rows, _, run⟩ := bound run
  refine ⟨{ x1 with hosts := hs, superseded_timers := ts, mechanism_transitions := rows }, kids, s,
    { s with generators := s.generators.set position out.generator, pfc := out.pfc, roce_selective := out.selective
             next_origin_seq := cursor }, i, g, position, cursor, out, ?_, ?_⟩
  · rw [hosts1] at host index state kept
    rw [image1] at reacts
    have rest := paths.around (x := { x with spray := sp })
      (y := { x1 with hosts := hs, superseded_timers := ts, mechanism_transitions := rows }) rfl rfl rfl rfl rfl
    exact ⟨host, index, first, generator, reacts, records, rfl, state, kept, switches1, node1, image1, ledger1, flag1,
      store', drop, (HostReply.delivered_wrote (x := { x with spray := sp }) store (.inr rfl) ends).frame rfl rfl,
      (keeps.trans rest fun _ _ was => was).weaken fun _ who => who.elim id id,
      sent, by rw [← timers1]; exact asked⟩
  · rw [over]
    cases done : outcome.completed_stage with
    | none =>
      rw [done] at run
      cases same run
      exact ⟨rfl, rfl⟩
    | some t =>
      rw [done] at run
      obtain ⟨ack, origin, data⟩ := t
      dsimp only at run
      obtain ⟨causes, blank', run⟩ := bound run
      obtain ⟨⟨r2, x4, causes'⟩, complete, run⟩ := bound run
      cases r2 with
      | Err e => simp at run
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
      exact ⟨causes, x4, causes', blank', complete, run⟩

/-- **`host_roce_selective_feedback_arrival` on the shipped code.** -/
theorem selective_fed {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {said : SelectiveSaid} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (spoken : packet.kind = said.kind)
    (run : scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY x node a packet said.echo blank =
      ok (.Ok (), y, children)) :
    ∃ x1 mid s s' i g position cursor out, SelectiveFeeds x x1 node a packet said blank mid s s' i g position cursor out ∧
      AfterPair SPRAY x1 y node a packet out.ended mid children := by
  cases echo : said.echo with
  | false =>
    rw [echo] at run
    exact echo_settled (sp := x.spray) store spoken whole rfl (.of rfl rfl) run
  | true =>
    rw [echo] at run
    unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival at run
    simp only [ite_true] at run
    obtain ⟨⟨r, x0⟩, note, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨⟨sp, is⟩, first⟩ := path_noted note
    refine echo_settled (SPRAY := SPRAY) store spoken whole is first ?_
    unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival
    simp only [Bool.false_eq_true, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry]
    exact run

/-! ## The step of the protocol -/

/-- **What selective feedback does to its host.** The first pair of the packet's flow
    reacts, and no packet joins the queue. If this ends the pair, the stages that were waiting for it start. -/
def selectiveReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet said position i g out c ms first, Brings sent a packet ∧ packet.kind = said.kind ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      SelectiveReacts a.target input.privateState.rest.net packet said input.privateState.rest.state.roce_selective
        input.privateState.rest.state.pfc position g a out ∧
      first = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                    generators := input.privateState.rest.state.generators.set position out.generator
                    roce_selective := out.selective, pfc := out.pfc } }
                wake := input.privateState.wake, waiting := input.privateState.waiting
                join := ⟨false, [], [], [], input.serviceQueue⟩
                ops := asks a.target out.token out.timers.tick_ns out.timers.timer_ns
                ends := some .Feedback } ∧
      PairFollows input.privateState.rest.net a.target a.key.time_ns out.selective out.ended packet
        (boardAfter input first i) ms c ∧
      plan = withStarts first i c ms ∧
      timer = out.timers.superseded_ns.map fun t => ⟨.roce out.token.val, t.val⟩

/-- **`host_remote_arrival` gives selective feedback to its handler**, in a run with selective repeat. -/
theorem selective_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {said : SelectiveSaid}
    (flag : x.has_selective_roce = true) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (spoken : e.descriptor.kind = said.kind)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY x node a e.descriptor said.echo blank =
      ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r1, read, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, flag, ite_true] at run
  obtain ⟨⟨r2, x1, out1⟩, selective, run⟩ := bound run
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
  rw [spoken] at selective
  cases said <;>
  · dsimp only [SelectiveSaid.kind] at selective
    obtain ⟨⟨r3, x2, out2⟩, call, selective⟩ := bound selective
    simp only [uncurry] at selective
    cases r3 with
    | Err e => simp at selective; obtain ⟨rfl, rfl, rfl⟩ := selective; simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_true] at run
    cases same run
    exact call

/-! ## The case -/

/-- **A call that rewrites one selective pair of the host**: its sender and its record. -/
theorem renewed_pair {indices : List stage_index.HostStageSlot} {ledger ledger' : Ledger}
    {net net' : RustTime.image.SimulationImage} {slot : Nat} {s s' : RustTime.image.HostState} {position : Usize}
    {g : RustTime.image.FlowGeneratorState} {a : Raw} {out : SelectiveReaction} (at' : s.generators.val[position.val]? = some g)
    (write : s'.generators = s.generators.set position out.generator) (sel : s'.roce_selective = out.selective)
    (P : SelectiveReacted s.roce_selective g a out) (counted : Counted s.roce_selective g)
    (receivers : receiversOf s' = receiversOf s) (stages : s'.stages = s.stages) :
    Renewed (row sentBits indices ledger net slot s).rest (row sentBits indices ledger' net' slot s').rest := by
  have list : s'.generators.val = s.generators.val.set position.val out.generator := by rw [write]; simp
  obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp at'
  refine .sends (fun i g0 old done => ?_) (fun all g0 mem => ?_) ?_ ((congrArg recorded sel).trans P.records) rfl receivers
    (fun i g0 g1 old now tcp => ?_) (.of stages) (.still (congrArg (·.val) stages) rfl)
  · change s.generators.val[i]? = some g0 at old
    change ∃ g1 : RustTime.image.FlowGeneratorState, s'.generators.val[i]? = some g1 ∧ _
    rw [list]
    by_cases eq : position.val = i
    · subst eq
      obtain rfl := Option.some.inj (at'.symm.trans old)
      exact ⟨out.generator, List.getElem?_set_self inside, P.flow, P.idle counted done⟩
    · exact ⟨g0, by rw [List.getElem?_set_ne eq]; exact old, rfl, done⟩
  · change g0 ∈ s'.generators.val at mem
    change Counted s'.roce_selective g0
    rw [list] at mem
    rw [sel]
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact P.others counted g0 (all g0 old)
    · exact P.counted counted
  · change s'.generators.val.map fixedOf = s.generators.val.map fixedOf
    rw [list, List.map_set, P.fixed]
    refine List.ext_getElem? fun j => ?_
    by_cases eq : position.val = j
    · subst eq; simp [inside, here]
    · simp [eq]
  · change s.generators.val[i]? = some g0 at old
    change s'.generators.val[i]? = some g1 at now
    rw [list] at now
    by_cases eq : position.val = i
    · subst eq
      obtain rfl := Option.some.inj (at'.symm.trans old)
      obtain ⟨_, roce, _⟩ := P.token
      exact tcp.elim fun _ kind => nomatch roce.symm.trans kind
    · rw [List.getElem?_set_ne eq] at now
      obtain rfl := Option.some.inj (old.symm.trans now)
      exact .same

/-- The packet of the event is selective feedback, at a host with selective records. -/
def SelectiveFeedback (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e said s, packets x a.payload.val = some e ∧ e.descriptor.kind = SelectiveSaid.kind said ∧
    (states x.hosts)[n.state_slot.val]? = some s ∧ s.roce_selective ≠ none

/-- **Selective feedback at a host** is the step `selectiveReplies`, on the shipped
    `host_remote_arrival`, in every run whose flows are no stages. `timed` says that the pair has
    a timer if and only if data is in flight. -/
theorem selective_feedback {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (includes : ∀ {input a plan timer}, selectiveReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival SelectiveFeedback := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, said, s0, stored, spoken, host0, has⟩ := case
  have flag : x.has_selective_roce = true := by
    by_contra off
    exact has ((run.still there).plain (by simpa using off) s0 (List.mem_of_getElem? host0))
  obtain ⟨x1, mid, s, s', i, g, position, cursor, out, F, follow⟩ := selective_fed real.whole real.store spoken (selective_routed flag real.store stored spoken ran)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have sent := F.sent
  rw [own] at sent
  obtain ⟨rows, batch, wires, rings⟩ := asked sent
  let ops := asks a.target out.token out.timers.tick_ns out.timers.timer_ns
  have count : cursor.val = s.next_origin_seq.val + ops.length := by
    have := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result batch).2.1, this]
  have still := run.still there
  have inside := List.mem_of_getElem? F.host
  have sender := List.mem_of_getElem? F.generator
  have flows : g.flow = e.descriptor.flow := found_flow still F.host F.index F.first F.generator
  have P := F.reacts.keeps flows
  have P : SelectiveReacted s.roce_selective g a out :=
    ⟨P.flow, P.fixed, P.records, P.idle, P.counted, P.others, P.kept, P.token, P.swap, P.quits⟩
  obtain ⟨q, kindq, token⟩ := P.token
  have other : (image.packetIdentity out.token.val).kind = .rocePacingTimer := by
    rw [token]; exact given.token still inside sender kindq
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  -- A packet that waits here keeps its INT record.
  have records : DispatchProof.SwitchArm.shown (s'.queue.contents.map (·.val)) (recordsOf s'.pfc) =
      DispatchProof.SwitchArm.shown (s.queue.contents.map (·.val)) (recordsOf s.pfc) := by
    rw [F.row]; exact congrArg _ F.records
  -- The stages that start after the reaction.
  have host1 : (states x1.hosts)[n.state_slot.val]? = some s' := by
    rw [F.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp F.host).1]
  have index1 : (indices x1.hosts)[n.state_slot.val]? = some i := by
    rw [show indices x1.hosts = indices x.hosts from congrArg Prod.fst F.indices]; exact F.index
  have senders : s'.generators.val.map fixedOf = s.generators.val.map fixedOf := by
    rw [F.row, show (s.generators.set position out.generator).val = s.generators.val.set position.val out.generator by simp]
    exact set_view F.generator fixedOf P.fixed
  have A : Answering (reply := none) x x1 n.state_slot.val a s s' ops (none : Option stage_index.HostStageSlot) :=
    ⟨F.host, F.hosts, F.indices, F.switches, F.whole.trans real.whole, F.net, F.ledger, F.flag, F.store,
      ⟨_, named ▸ F.ends, by simp, rfl⟩, by rw [F.row]; rfl, F.paths.weaken fun _ => False.elim, by rw [F.row], by rw [F.row], by rw [F.row],
      by rw [F.row]; exact count⟩
  have renewed : Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val none) x.tcp_sent_segments x.image n.state_slot.val s').rest :=
    renewed_pair F.generator (by rw [F.row]) (by rw [F.row]) P (at_host still.counted F.host g sender) (by rw [F.row]; rfl) (by rw [F.row])
  have counted1 : ∀ g ∈ s'.generators.val, Counted s'.roce_selective g := renewed.counted (show ∀ g ∈ s.generators.val, Counted s.roce_selective g from at_host still.counted F.host)
  obtain ⟨c, ms, q, last, step, T⟩ := followed
    (A.supplied (supplied_start mem kindN begin'.nodes begin'.small begin'.lone sync still F.host F.index) index1 senders rfl counted1
      (renewed.unreleased (show Unreleased s.generators.val s.stages.val from at_host still.unreleased F.host)) keyed_none (by simp)) own host1 index1 follow
  have rest : (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s').rest =
      { (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest with state := erase s' } := by
    simp only [row, records, flows_of F.generator (show s'.generators = _ by rw [F.row]) P.flow]
  let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
    (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)
  let first : Plan Kept :=
    { rest := { input.privateState.rest with state := { input.privateState.rest.state with
        generators := input.privateState.rest.state.generators.set position out.generator, roce_selective := out.selective, pfc := unrecorded out.pfc } }
      wake := input.privateState.wake, waiting := input.privateState.waiting
      join := ⟨false, [], [], [], input.serviceQueue⟩, ops := ops, ends := some .Feedback }
  have state : first.rest.state = erase s' := by rw [F.row]; rfl
  have board := A.board (sentBits := sentBits) (marks := indices x.hosts) (first := first) (i := i) (causes := noCauses)
    (answered_line A mem kindN owner sync live.1 call (by simp)) senders rfl (by rw [F.row]; rfl) state rfl
  rw [F.net, own, ← board] at step
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have back : kindOf e.descriptor.kind = .feedback := by rw [spoken]; cases said <;> rfl
  have sel : s'.roce_selective = out.selective := by rw [F.row]
  have does : replies .host input a (withStarts first i c ms) _ :=
    includes ⟨e.descriptor, said, position, i, g, { out with pfc := unrecorded out.pfc }, c, ms, first,
      (brought run there live.1 call stored).1, spoken, F.index, F.first, F.generator, own ▸ F.reacts, rfl, sel ▸ step, rfl, rfl⟩
  have lone := given.distinct still inside
  have at'' := (List.getElem?_eq_some_iff.mp F.generator).1
  have table : (s.generators.set position out.generator).val = s.generators.val.set position.val out.generator := by simp
  have others : besides g.flow.val (armedIn out.selective (s.generators.set position out.generator).val) =
      besides g.flow.val (armedIn s.roce_selective s.generators.val) := by
    rw [table]; exact armed_others P.flow P.kept F.generator
  have new : (armedIn out.selective (s.generators.set position out.generator).val).lookup g.flow.val =
      armedOf out.selective out.generator := by
    rw [table, ← P.flow]
    refine armed_lookup (i := position.val) ?_ (by rw [List.getElem?_set_self at''])
    rwa [set_view F.generator (·.flow) P.flow]
  have distinct1 := flows_apart senders lone
  have mine : out.generator ∈ s'.generators.val := written_here F.generator (by rw [F.row])
  have quits : ms ≠ [] → Idle out.generator ∧ armedOf out.selective out.generator = none := fun some' =>
    P.quits (at_host still.counted F.host g sender) (step.ended some')
  refine staging (SPRAY := SPRAY) (ends := some .Feedback) (reply := none) (echoes := false) (mark := none) (ops := ops) (rows := rows)
    (logged := by exact ⟨e, stored, F.wrote⟩)
    (now := no_wakes wires fun row inside is => by
      obtain ⟨_, _, k | k, _⟩ := rings row inside <;> rw [is] at k <;> cases k)
    (req := out.timers.superseded_ns.map fun t => ⟨n.id, out.token, t⟩)
    (timer := out.timers.superseded_ns.map fun t => ⟨.roce out.token.val, t.val⟩)
    owned ids distinct listed begin' (fun t => (sized t).2) run given buf held rest' sync wf live mem owner rfl role ran' A T index1 senders
    empty (by rw [F.row]; exact batch) wires ?_ renewed ?_
    F.released (fun news {_ _ _ _} _ => feedback_starts once armed kindN owner call (flow := g.flow.val)
      (by rw [listed.packet identity]; exact back) (by rw [listed.packet identity, flows]; rfl)
      (host_state mem kindN sync F.host) does (own ▸ T.begins) (by rw [state]; exact T.timers) (by rw [T.port]; exact news)
      (by rw [state]; exact T.sole distinct1) (fun entry inside => P.flow ▸ T.apart distinct1 mine (fun some' => (quits some').1) entry inside)
      others (fun seq => ?_) fun some' => new.trans (quits some').2)
    (by simp) (by simp) (by simp)
    (fun m declared p => ?_) ?_
  · intro row inside
    obtain ⟨target, plain, timer, token⟩ := rings row inside
    exact ⟨target, plain, .inr (timer.imp_left fun is => ⟨is, token ▸ other⟩)⟩
  · cases out.timers.superseded_ns with
    | none => trivial
    | some t => exact ⟨congrArg UScalar.val own.symm, rfl, rfl⟩
  · rw [armed_row]
    refine Eq.mpr (congrArg₂ (Swap _ _ · · _ _) (armed_lookup lone F.generator) new) ?_
    exact P.swap (at_host still.counted F.host g sender) seq
  · refine .inl (held_host F.host F.hosts F.switches.1 fun _ _ => ?_)
    rw [F.row]
    exact congrFun (congrArg recordIn F.records) p
  · intro R N l new'
    have wake : N.wake = R.wake := by change s'.tx_ready_pending = s.tx_ready_pending; rw [F.row]
    rw [wake, show N.rest = { R.rest with state := erase s' } from rest, ← state]
    exact does

/-- The packet of the event is feedback that this host only counts. -/
def TalliedFeedback (HPCC : Bool) (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s, packets x a.payload.val = some e ∧ (states x.hosts)[n.state_slot.val]? = some s ∧
    Tallied HPCC s.roce_selective.isSome e.descriptor.kind

/-- **Feedback that a host only counts** is the step `feedbackReplies`. If another host of the run
    has selective records, the handler refuses a selective ACK or NACK at a host without them. -/
theorem tallied_feedback {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (includes : ∀ {input a plan timer}, feedbackReplies HPCC fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival (TalliedFeedback HPCC) := by
  intro x shown before n h a old children slot this case sync wf live mem owner role ready quiet' ran
  have plain := fun case => plain_feedback owned ids distinct routes includes run given once listed armed buf held rest' this
    case sync wf live mem owner role ready quiet' ran
  obtain ⟨e, s, stored, host, feedback⟩ := case
  by_cases selective : ∃ said : SelectiveSaid, e.descriptor.kind = said.kind
  · obtain ⟨said, spoken⟩ := selective
    have none' : s.roce_selective.isSome = false := by rw [spoken] at feedback; cases said <;> exact feedback
    cases flag : x.has_selective_roce with
    | false => exact plain ⟨e, stored, by rw [spoken]; cases said <;> exact flag⟩
    | true =>
      exfalso
      have there := sync.valid.2.2.2.2.2.2.2.2.2
      have real := sync.valid.2.2.1
      subst this
      obtain ⟨blank, _, ran⟩ := routes ran
      obtain ⟨_, _, s1, _, _, _, _, _, _, F, _⟩ := selective_fed real.whole real.store spoken (selective_routed flag real.store stored spoken ran)
      obtain rfl := Option.some.inj (host.symm.trans F.host)
      exact F.reacts.has (Option.isSome_eq_false_iff.mp none' |> Option.isNone_iff_eq_none.mp)
  · refine plain ⟨e, stored, ?_⟩
    cases kind : e.descriptor.kind with
    | RoceSelectiveAck header => exact absurd ⟨.ack header, kind⟩ selective
    | RoceSelectiveNack header => exact absurd ⟨.nack header, kind⟩ selective
    | _ => rw [kind] at feedback; exact feedback

end DispatchProof.HostArm
