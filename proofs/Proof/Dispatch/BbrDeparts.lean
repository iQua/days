import Proof.Dispatch.Retimes
import Proof.Dispatch.TcpAckArrival
import Proof.Dispatch.TickSenders
import Proof.Dispatch.BbrBoards

/-! # The timer that a departure withdraws

A departure event of a sender with BBR can find a lost segment. It then sends the first segment without an ACK again, withdraws the
armed timeout of its flow and starts a new one. `Turns.action` says that the model allows this (`TickTimerEffect`). -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open DaysExecutor hiding SimulationImage
open DispatchSpec EventProof FelProof.Live
open Model Completion
open SwitchArm hiding Kept
open HostArm
open TcpSend (issues)

variable {fabric : DaysExecutor.SimulationImage (family (Role Kept))} {slot : Nat} {input : RoleState (family (Role Kept)) .host} {a : Raw} {mark : Bool} {seq : Nat}
  {plan : Plan Kept} {req : Option scalar.SupersededTimer} {f : event.FlowId}
  {i : stage_index.HostStageSlot} {position : Usize} {nodes : U64} {step : scalar.host.bbr.Step} {next : image.HostState}

/-- **What the state says of the senders of the host.** -/
structure Senders (k : Kept) : Prop where
  single : (k.state.generators.val.map (·.flow)).Nodup
  boards : Boarded k.state.generators.val (scores k.state.tcp_receivers)
  counted : ∀ g ∈ k.state.generators.val, Counted k.state.roce_selective g
  issued : ∀ g ∈ k.state.generators.val, IdsIssued k.net.nodes.val.length k.state.next_payload_seq.val g
  /-- The index finds the sender of the flow. -/
  own : ∀ {i : stage_index.HostStageSlot} {position : Usize} {g f}, k.index = some i →
    stage_index.HostStageIndex.first_generator i.index f = ok (some position, i.index) → k.state.generators.val[position.val]? = some g → g.flow = f

/-- **What the run says of a new packet.** -/
structure Brought (fabric : DaysExecutor.SimulationImage (family (Role Kept))) (f : event.FlowId) (q : image.PacketDescriptor) : Prop where
  data : (fabric.packetIdentity q.id.val).kind = .data
  flow : (fabric.packetIdentity q.id.val).flow = f.val
  first : ∀ d, q.kind = .TcpData d → fabric.tcpAttempt q.id.val = some d.sequence.val

/-- The events of a plan with a timer, a wake and a departure hold no completion and no packet. -/
private theorem quiet {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} {out : Option scalar.ChildEmission}
    (leaves : ∀ c ∈ out, c.kind = .PacingTimer) : ∀ e ∈ emits a seq (issues a timer ready ++ out.toList), e.kind ≠ .txComplete ∧ e.kind ≠ .remoteArrival := by
  intro e mem
  obtain ⟨j, inside, rfl⟩ := List.mem_mapIdx.mp mem
  have there := List.getElem_mem inside
  generalize (issues a timer ready ++ out.toList)[j] = op at there
  rcases List.mem_append.mp there with there | there
  · cases timer <;> cases ready <;> simp [issues] at there <;> rcases there with rfl | rfl <;> simp [kind]
  · simp [leaves op (Option.mem_toList.mp there), kind]

/-- The timers among them. -/
private theorem rung {timer : Option image.TcpTimerState} {ready : Option event.PayloadId} {out : Option scalar.ChildEmission}
    (leaves : ∀ c ∈ out, c.kind = .PacingTimer) :
    ((emits a seq (issues a timer ready ++ out.toList)).filter fun child => child.kind == .retransmissionTimeout) =
      (timer.map fun t => (⟨⟨t.deadline_ns.val, eventPhase .retransmissionTimeout, a.target.val, seq⟩, a.target.val,
        .retransmissionTimeout, t.attempt.val, false⟩ : Event)).toList := by
  rw [emits_append, List.filter_append, rung_of]
  have none' : ((emits a (seq + (issues a timer ready).length) out.toList).filter fun child => child.kind == .retransmissionTimeout) = [] := by
    cases out with
    | none => rfl
    | some c => simp [emits, leaves c rfl, kind]
  rw [none', List.append_nil]

/-- The octets in flight of the sender at a place. -/
theorem window_at {gs : List image.FlowGeneratorState} {t : image.TcpGenerator} : ∀ {j : Nat} {g : image.FlowGeneratorState},
    (gs.map (·.flow)).Nodup → gs[j]? = some g → g.flow = f → g.kind = .Tcp t → windowIn f gs = (t.highest_ack.val, t.next_sequence.val) := by
  unfold windowIn
  induction gs with
  | nil => intro j g _ at'; simp at at'
  | cons h l ih =>
    intro j g single at' flow kind
    rw [List.map_cons, List.nodup_cons] at single
    cases j with
    | zero =>
      obtain rfl := Option.some.inj at'
      simp [flow, kind]
    | succ j =>
      have at' : l[j]? = some g := at'
      have ne : h.flow ≠ f := fun eq => single.1 (by rw [eq, ← flow]; exact List.mem_map_of_mem (List.mem_of_getElem? at'))
      rw [List.findSome?_cons]
      simp only [ne, ite_false]
      exact ih single.2 at' flow kind

/-- **What a departure that withdraws the timer does**: it sends one packet, the first one without an ACK, and starts the timer for it. -/
theorem Takes.resent (S : Senders input.privateState.rest) (small : a.target.val < input.privateState.rest.net.nodes.val.length)
    (T : Takes input.privateState.rest a.target a f .Tick i position nodes step next)
    {old : scalar.SupersededTimer} (is : step.superseded = some old) :
    ∃ g t t' u e q d, input.privateState.rest.state.generators.val[position.val]? = some g ∧ g.flow = f ∧ g.kind = .Tcp t ∧
      t.active_timer = some u ∧ old = ⟨a.target, u.attempt, u.deadline_ns⟩ ∧ t.highest_ack.val < t.next_sequence.val ∧
      next.generators.val = input.privateState.rest.state.generators.val.set position.val t' ∧ t'.flow = f ∧
      next.roce_selective = input.privateState.rest.state.roce_selective ∧
      armedOf next.roce_selective t' = some ⟨.tcp e.attempt.val, e.deadline_ns.val⟩ ∧ step.plan.timer = some e ∧
      a.key.time_ns.val < e.deadline_ns.val ∧ step.plan.packets.val = [q] ∧ e.attempt = q.id ∧ q.id ≠ u.attempt ∧
      q.kind = .TcpData d ∧ d.sequence = t.highest_ack := by
  obtain ⟨g, t, sender, kind⟩ := BbrCall.ran_sender T.steps
  have member := List.mem_of_getElem? sender
  have flow := S.own T.index T.finds sender
  obtain ⟨C, _⟩ := (TcpCounts.counted_tcp kind).mp (S.counted g member)
  obtain ⟨r, o, out, rfl, rfl, steady, W, una, again⟩ := BbrCall.tick_went sender flow kind C.valid (fun e is => (C.timer e is).1)
    (BbrCall.lone_boarded S.boards member) T.steps
  obtain ⟨x, inside, first⟩ := again (by rw [is]; simp)
  have few := W.held.few
  obtain rfl : out = [x] := by
    match out, few, inside with
    | [y], _, inside => rw [List.mem_singleton.mp inside]
  have runs := W.held.runs (by simp)
  obtain ⟨e, active⟩ := Option.ne_none_iff_exists'.mp fun off : o.tcp.active_timer = none => by
    have := W.held.timer.mp off; omega
  rcases W.left.timer with ⟨_, _, none'⟩ | ⟨starts, sup⟩
  · rw [none'] at is; cases is
  rw [active] at starts
  rw [sup] at is
  obtain ⟨u, armed, rfl⟩ := Option.map_eq_some_iff.mp is
  have count : step.plan.packets.val.length = 1 := W.left.length
  obtain ⟨q, one⟩ := List.length_eq_one_iff.mp count
  obtain ⟨_, last, due, _⟩ := W.starts starts
  have attempt : q.id = o.tcp.last_attempt := by
    rcases W.attempt with ⟨p, mem, eq⟩ | ⟨none', _⟩
    · rw [one] at mem; rw [← List.mem_singleton.mp mem]; exact eq
    · cases none'
  rw [← T.counts] at small
  obtain ⟨q', at', carries⟩ := W.left.packet 0 (SackProof.segmentOf x) rfl
  rw [one] at at'
  obtain rfl : q = q' := Option.some.inj at'
  obtain ⟨label, _, _, _, d, tag, begins, _⟩ := carries
  have old := ((S.issued r.gen member r.tcp kind).2.2 u armed).2
  rw [← T.counts] at old
  refine ⟨r.gen, r.tcp, o.gen, u, e, q, d, sender, flow, kind, armed, rfl, (C.timer u armed).1, ?_, ?_, ?_, ?_, starts, ?_, one, last.trans attempt.symm,
    fun same' => ?_, tag, UScalar.eq_of_val_eq (begins.trans (congrArg UScalar.val first))⟩
  · rw [W.left.frame]; exact alloc.vec.Vec.set_val_eq ..
  · exact W.flow.trans flow
  · rw [W.left.frame]; rfl
  · unfold armedOf; rw [W.kind]; simp only [active, Option.map_some]
  · exact W.due C.rto starts
  · rw [← same', label] at old
    simp only [Nat.add_zero, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt small), Nat.div_eq_of_lt small] at old
    omega

/-- Each packet of the step is data of the flow. -/
theorem Takes.packets (S : Senders input.privateState.rest) (T : Takes input.privateState.rest a.target a f .Tick i position nodes step next) :
    ∀ q ∈ step.plan.packets.val, q.flow = f ∧ ∃ d, q.kind = .TcpData d := by
  intro q mem
  obtain ⟨g, t, sender, kind⟩ := BbrCall.ran_sender T.steps
  have member := List.mem_of_getElem? sender
  obtain ⟨C, _⟩ := (TcpCounts.counted_tcp kind).mp (S.counted g member)
  obtain ⟨_, _, _, _, _, _, W, _⟩ := BbrCall.tick_went sender (S.own T.index T.finds sender) kind C.valid (fun e is => (C.timer e is).1)
    (BbrCall.lone_boarded S.boards member) T.steps
  exact ⟨(W.each mem).1, (W.each mem).2.1⟩

/-- One host state has one step. -/
theorem Takes.once {k : Kept} {node : event.NodeId} {move : scalar.host.bbr.Input} {i' : stage_index.HostStageSlot} {position' : Usize} {nodes' : U64}
    {step' : scalar.host.bbr.Step} {next' : image.HostState} (T : Takes k node a f move i position nodes step next)
    (T' : Takes k node a f move i' position' nodes' step' next') : step = step' := by
  obtain rfl := Option.some.inj (T.index.symm.trans T'.index)
  have e := same (T.finds.symm.trans T'.finds)
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at e
  subst e
  obtain rfl : nodes = nodes' := UScalar.eq_of_val_eq (T.counts.trans T'.counts.symm)
  have e := same (T.steps.symm.trans T'.steps)
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  exact e.1

/-- **The model allows the withdrawn timer of a departure.** -/
theorem Turns.action (S : Senders input.privateState.rest) (small : a.target.val < input.privateState.rest.net.nodes.val.length)
    (armed : fabric.armedTimers = armedTimers) (kindA : a.kind = .PacingTimer)
    (owned : timerTokenOwned fabric ⟨a.target.val, .host, slot⟩ input f.val (.roce a.payload.val) = true)
    (entry : fabric.tickSenders.lookup f.val = some (.bbr a.payload.val (windowAt f)))
    (T : Turns f .Tick input a plan req)
    (brought : ∀ {i position nodes step next}, Takes input.privateState.rest a.target a f .Tick i position nodes step next →
      ∀ q ∈ step.plan.packets.val, Brought fabric f q)
    {p : Private (Role Kept .host)} {q : List Nat} {busy : Option Nat} {marks : List Nat} (read : input = ⟨p, q, busy.toList, marks⟩)
    {from' to' : Nat} {rows : List Recorded} (joins : Model.Joins fabric ⟨a.target.val, .host, slot⟩ a mark from' to' q busy marks plan.join rows) :
    TimerAction fabric ⟨a.target.val, .host, slot⟩ (wire a mark) input
      { queued fabric (n := ⟨a.target.val, .host, slot⟩) a mark seq p busy marks plan with supersededTimer := Model.retired req } := by
  obtain ⟨i, position, nodes, step, next, ready, T, leaves, _, rfl, rfl⟩ := T
  cases is : step.superseded with
  | none =>
    refine TimerAction.feedback ?_
    have plain : (wire a mark).kind ≠ .remoteArrival := by change kind a.kind ≠ _; rw [kindA]; exact nofun
    simp [FeedbackTimerEffect, plain, Model.retired]
  | some old =>
    obtain ⟨g, t, t', u, e, q0, d, at', flow, kindG, active, rfl, open', gens, flow', sel, armed', starts, later, one, attempt, other, tag, first⟩ :=
      T.resent S small is
    have B := brought T q0 (by rw [one]; exact List.mem_singleton_self _)
    have busy' : fabric.tickSenders.isEmpty = false := by
      cases eq : fabric.tickSenders with
      | nil => rw [eq] at entry; cases entry
      | cons => rfl
    unfold TimerAction
    rw [ite_eq_right (by simp [busy'])]
    right
    simp only [timerTokenOwned, decide_eq_true_eq] at owned
    obtain ⟨pinned, names, token⟩ := owned
    have before : (armedAt input).lookup f.val = some ⟨.tcp u.attempt.val, u.deadline_ns.val⟩ := by
      change (armedIn _ _).lookup _ = _
      rw [← flow, armed_lookup S.single at']
      unfold armedOf; rw [kindG]; simp only [active, Option.map_some]
    let after : RoleState (family (Role Kept)) .host := (queued fabric (n := ⟨a.target.val, .host, slot⟩) a mark seq p busy marks (pacing input a next step ready)).nextState
    have inside := (List.getElem?_eq_some_iff.mp at').1
    have now : (armedAt after).lookup f.val = some ⟨.tcp e.attempt.val, e.deadline_ns.val⟩ := by
      change (armedIn next.roce_selective next.generators.val).lookup _ = _
      rw [gens, ← flow', ← armed', ← gens]
      refine armed_lookup (i := position.val) ?_ (by rw [gens]; exact List.getElem?_set_self inside)
      rw [gens, set_view at' (·.flow) (flow'.trans flow.symm)]
      exact S.single
    have others : (besides f.val (armedAt after)).Perm (besides f.val (armedAt input)) := by
      change (besides f.val (armedIn next.roce_selective next.generators.val)).Perm _
      rw [gens, sel, ← flow]
      exact List.Perm.of_eq (armed_others (flow'.trans flow.symm) (fun _ _ => rfl) at')
    have sent := rung (a := a) (seq := seq) (timer := step.plan.timer) (ready := ready) (out := step.departure) leaves
    rw [starts] at sent
    have sent : ((queued fabric (n := ⟨a.target.val, .host, slot⟩) a mark seq p busy marks (pacing input a next step ready)).children.filter
        fun child => child.kind == .retransmissionTimeout) = _ := (congrArg (fun t => List.filter _ (emits a seq (issues a t ready ++ _))) starts).trans sent
    unfold TickTimerEffect
    simp only [Model.retired, is, Option.map_some]
    change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ : Prop)
    rw [show (fabric.packetIdentity (wire a mark).payload).flow = f.val from names, entry]
    refine ⟨trivial, rfl, ?_, ?_, none_released armed others, ?_, ?_, ?_, ?_⟩
    · simp only [timerTokenOwned, decide_eq_true_eq]; exact ⟨pinned, names, token⟩
    · unfold SimulationImage.armedTimer; rw [armed]; exact before
    · intro child mem
      rw [sent] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact later
    · rw [sent]
      have : fabric.armedTimer ⟨a.target.val, .host, slot⟩ after f.val = some ⟨.tcp e.attempt.val, e.deadline_ns.val⟩ := by
        unfold SimulationImage.armedTimer; rw [armed]; exact now
      rw [show fabric.armedTimer _ _ _ = _ from this]
      simp [timerScheduleMatches, TimerToken.canRearm, ArmedTimer.carries, TimerToken.payload]
    · have quiet := quiet (a := a) (seq := seq) (timer := step.plan.timer) (ready := ready) (out := step.departure) leaves
      refine ⟨?_, ?_⟩ <;> change List.map _ (List.filter _ (emits a seq _)) = [] <;> rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] <;> intro c mem
      · simpa using (quiet c mem).1
      · simp [(quiet c mem).2]
    · have window : windowAt f ⟨a.target.val, .host, slot⟩ input = (t.highest_ack.val, t.next_sequence.val) := by
        change windowIn f input.privateState.rest.state.generators.val = _
        exact window_at S.single at' flow kindG
      simp only [window]
      refine ⟨by change kind a.kind = _; rw [kindA]; rfl, rfl, rfl, open', _, by rw [sent]; exact List.mem_singleton_self _, ?_⟩
      change (fabric.packetIdentity e.attempt.val).kind = .data ∧ (fabric.packetIdentity e.attempt.val).flow = f.val ∧
        fabric.tcpAttempt e.attempt.val = _ ∧ e.attempt.val ≠ u.attempt.val ∧ e.attempt.val ∉ input.wireCopies ∧
        e.attempt.val ∈ (lined input a step.plan.packets.val).1
      have new : q0.id.val ∈ (pacing input a next step ready).join.fresh := by
        change _ ∈ step.plan.packets.val.map (·.id.val)
        rw [one]; exact List.mem_singleton_self _
      rw [attempt]
      refine ⟨B.data, B.flow, by rw [B.first d tag, first], fun eq => other (UScalar.eq_of_val_eq eq), by rw [read]; exact (joins.unused _ (List.mem_append_left _ new)).1, joins.mem.mpr (.inr (.inr new))⟩

end DispatchProof.TcpTimeout
