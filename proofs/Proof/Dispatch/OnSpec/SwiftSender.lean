import Proof.Dispatch.OnSpec.SwiftMoves

/-! # The steps of a Swift sender in a whole run

Swift recovers with Go-back-N only, so each step has one form. `swift_reply` is about an ACK, a NACK or a resource NACK,
`swift_tick` about the pacing timer, and `swift_timeout` about the retransmission timer. Each says that the step of the
shipped engine is the one of `Swift/Spec.lean`, on the state that the run has, and what it sends.

A concrete case is checked for the tick only ([SwiftFirst.lean](SwiftFirst.lean)). None is checked for the rows of an answer
and of a timeout. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (SenderInv senderConfigOf senderStateOf feedbackHeaderOf dataHeaderOf emissionOf)

/-- The image gave the pair `q` of this flow its configuration. -/
def Configured (net : image.SimulationImage) (flow : event.FlowId) (q : image.SwiftGenerator) : Prop :=
  ∃ s ∈ net.host_states.val, ∃ g₀ ∈ s.generators.val, ∃ q₀, g₀.flow = flow ∧ g₀.kind = .Swift q₀ ∧
    senderConfigOf q = senderConfigOf q₀

section
variable {net : image.SimulationImage} {id slot : Nat} {input : RoleState Rows .host} {g : image.FlowGeneratorState}

/-- **A Swift sender of a run is in a valid state**, and it has the configuration of the image. -/
theorem Healthy.pair (all : Healthy net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest)
    (mem : g ∈ input.privateState.rest.state.generators.val) {q : image.SwiftGenerator} (kind : g.kind = .Swift q) :
    Configured net g.flow q ∧ SenderInv q ∧ g.bytes_emitted.val ≤ q.total_bytes.val := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, host, Option.map_some] at same
  obtain ⟨s₀, first, eq⟩ := Option.map_eq_some_iff.mp same.symm
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  have here : s.generators.val[i]? = some g := by rw [state] at at'; exact at'
  have same := congrArg (·[i]?) eq
  simp only [List.getElem?_map, here, Option.map_some] at same
  obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp same
  have two := (List.forall₂_iff_get.mp (all.1 s₀ first)).2 i (List.getElem?_eq_some_iff.mp at₀).1 (List.getElem?_eq_some_iff.mp at').1
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at₀).2, (List.getElem?_eq_some_iff.mp at').2] at two
  have flow : g₀.flow = g.flow := congrArg Prod.fst eq
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
  obtain ⟨q', kind', inv, sent, config⟩ := two _ old
  cases kind.symm.trans kind'
  exact ⟨⟨s₀, List.mem_of_getElem? first, g₀, List.mem_of_getElem? at₀, _, flow, old, config⟩, inv, sent⟩

end

variable {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat} {id slot : Nat}
  {input : RoleState Rows .host} {res : TransitionResult Rows .host}

/-! ## Feedback -/

/-- **An ACK, a NACK or a resource NACK at a Swift sender.** `onFeedback` is the step of the specification: it moves the
    window or goes back, and it sets the two congestion windows, the pacing gap and the timers. The step sends the timers
    of the specification and releases the timer that the specification supersedes. No packet joins the queue, and no other
    sender changes. -/
def SwiftReply (said : swift.SwiftFeedbackKind) (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool)
    (seq : Nat) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (packet : image.PacketDescriptor) (header : image.SwiftAckHeader) (position : Usize) (g g' : image.FlowGeneratorState)
    (q q' : image.SwiftGenerator) (r : SwiftSpec.FeedbackStepResult) (tick deadline : Option U64),
    Brings content a packet ∧ Into.SwiftSays packet.kind said header ∧
    k.state.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧ g.kind = .Swift q ∧ Configured net g.flow q ∧
    SwiftSpec.onFeedback (senderConfigOf q) (swiftState g q) net.stop_time_ns.val a.key.time_ns.val (feedbackHeaderOf said header) = .ok r ∧
    Became g g' q q' r.state ∧ Recounted g g' q' 1 ∧ tick.map (·.val) = r.paceTimerNs ∧ deadline.map (·.val) = r.newRtoNs ∧
    Follows input a mark seq { still input { k with state := { k.state with generators := k.state.generators.set position g' } } with
      ops := asks a.target q.pacing_timer_payload tick deadline } res (r.supersededRtoNs.map fun t => ⟨.roce q.pacing_timer_payload.val, t⟩)

/-- **Each ACK, NACK and resource NACK at a Swift sender is a step of the specification.** -/
theorem swift_reply {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} (now : OccursAt net slot input.privateState.rest)
    (all : Healthy net ⟨id, .host, slot⟩ input) (does : swiftFeedback content .host input a plan timer) (follows : Follows input a mark seq plan res timer) : ∃ said, SwiftReply said net content a mark seq input res := by
  obtain ⟨packet, said, header, position, i, g, out, brought, spoken, index, finds, at', step, rfl, rfl⟩ := does
  have flow : g.flow = packet.flow := now.occurs.named index finds at'
  have ⟨q, _, _, _, _, _, kind, _⟩ := step
  obtain ⟨config, inv, sent⟩ := all.pair now (List.mem_of_getElem? at') kind
  obtain ⟨r, spec, state, gone, fresh, tick, same', _⟩ := step.spec g.packets_emitted kind inv sent
  have token : out.sender.pacing_timer_payload = q.pacing_timer_payload := by
    obtain ⟨q', kept⟩ := step.keeps (node := a.target) (packet := packet) (now.occurs.counted g (List.mem_of_getElem? at'))
    cases kind.symm.trans kept.before
    exact kept.token
  have ⟨_, _, count, _, _, left, _, _, counts, _, rest, new⟩ := step
  have counted : count.val = g.feedback.arrivals.val + 1 := by
    have := U64.checked_add_bv_spec g.feedback.arrivals 1#u64
    rw [counts] at this
    simpa using this.2.1
  rw [now.occurs.image] at spec
  rw [token] at follows
  refine ⟨said, packet, header, position, g, out.generator, q, out.sender, r, out.timers.pace_timer_ns, out.timers.new_rto_ns, brought, spoken, at', flow,
    kind, config, spec, ⟨same', token, by rw [← state, new], by rw [new]⟩, ⟨by rw [new]; exact counted, by rw [new]; exact left_value rest, by rw [new]⟩,
    tick, fresh, ?_⟩
  rw [← gone, Option.map_map]
  exact ⟨follows.state, follows.sends, follows.cancels⟩

/-! ## The pacing timer -/

/-- The packet `d` is what the specification sends: the place, the size and the mark of a retransmission. It has no time
    stamp yet, and `now` is when it was made. -/
def Emitted (flow : event.FlowId) (now : U64) (d : image.PacketDescriptor) (e : SwiftSpec.Emission) : Prop :=
  d.flow = flow ∧ d.size_bytes.val = e.bytes ∧ d.ecn_marked = false ∧
    ∃ h, d.kind = .SwiftData h ∧ dataHeaderOf h = ⟨e.psn, now.val, e.retransmission, false⟩

/-- **When the link of the host holds a Swift pair back.** With credits, it holds the pair if the credits do not pay for
    its next packet. Without them, it holds the pair if a controller pauses the class of the flow. -/
def Holds (net : image.SimulationImage) (flow : event.FlowId) (q : image.SwiftGenerator) (link : Option image.HostPfcState) (blocked : Bool) :
    Prop :=
  match link, creditOf link with
  | none, _ => blocked = false
  | some _, some credit => ∃ needed : U64, blocked = decide (credit.available_credits < needed) ∧
      if q.next_psn.val < q.total_bytes.val then ∃ size : U64, size.val = SwiftSpec.packetSize q.mtu_bytes.val q.total_bytes.val q.next_psn.val ∧
        credit.packet_units size = ok needed else needed.val = 0
  | some _, none => ∃ class', scalar.image_flow_priority net flow = ok (.Ok class') ∧ blocked = shut link class'.val

/-- **A pacing tick of a Swift sender.** `token` is the flow of the packet that the timer carries. `onPace` is the step of the specification, and
    `Holds` says when the link holds the pair back. The packet of the specification joins the queue at once, and the timers of the specification
    are armed. No other sender changes. -/
def SwiftTick (net : image.SimulationImage) (token : Nat) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host) (res : TransitionResult Rows .host) :
    Prop :=
  let k := input.privateState.rest
  ∃ (position : Usize) (g g' : image.FlowGeneratorState) (q q' : image.SwiftGenerator) (blocked : Bool) (r : SwiftSpec.PaceStepResult)
    (count next sourced : U64) (data : Option image.PacketDescriptor) (tick deadline : Option U64) (b : Born),
    k.state.generators.val[position.val]? = some g ∧ g.flow.val = token ∧ g.kind = .Swift q ∧ q.pacing_timer_payload = a.payload ∧
    Configured net g.flow q ∧ Holds net g.flow q k.state.pfc blocked ∧
    SwiftSpec.onPace (senderConfigOf q) (swiftState g q) net.stop_time_ns.val a.key.time_ns.val blocked = .ok r ∧
    Became g g' q q' r.state ∧ Recounted g g' q' 0 ∧
    Option.Rel (Emitted g.flow a.key.time_ns) data r.emitted ∧ count.val = net.nodes.val.length ∧
    PairTick.Issued a.target count k.state.next_payload_seq next (data.map (·.id)) ∧
    sourced.val = k.state.sourced_packets.val + data.toList.length ∧ tick.map (·.val) = r.paceTimerNs ∧ deadline.map (·.val) = r.rtoTimerNs ∧
    b = ⟨{ k.state with generators := k.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced },
      k.segments, data.toList, [], timerOps a tick deadline ++ readyOps a (idle input) data⟩ ∧
    Follows input a mark seq (takes input a none b) res

/-- `is_paused` reads the set of controllers of the class. -/
theorem paused_reads {l : image.HostPfcState} {p : U8} {b : Bool}
    (run : l.is_paused (core.convert.num.FromUsizeU8.from p) = ok b) : b = shut (some l) p.val := by
  unfold image.HostPfcState.is_paused at run
  obtain ⟨set, slot, run⟩ := bound run
  obtain ⟨n, count, run⟩ := bound run
  have small : (core.convert.num.FromUsizeU8.from p).val = p.val := by simp
  rw [Array.index_usize, Array.getElem?_Usize_eq, small] at slot
  have here : l.paused_by_controller.val[p.val]? = some set := by
    cases h : l.paused_by_controller.val[p.val]? <;> simp [h] at slot; rw [slot]
  unfold alloc.collections.btree.set.BTreeSet.len at count
  split at count
  · rename_i fits
    have value : n.val = set.entries.length := by
      rw [← same count]; simp only [UScalar.val, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := Usize.max; scalar_tac)
    rw [← same run]
    simp only [shut, Option.any_some, openAt, here, Option.all_some]
    cases entries : set.entries with
    | nil =>
      rw [entries] at value
      have : n = 0#usize := UScalar.eq_of_val_eq value
      simp [this]
    | cons _ _ =>
      rw [entries] at value
      have : n ≠ 0#usize := fun zero => by rw [zero] at value; simp at value
      simp [this]
  · simp at count

/-- The test of the link is `Holds`. -/
theorem link_holds {flow : event.FlowId} {q : image.SwiftGenerator} {link : Option image.HostPfcState} {blocked : Bool}
    (usual : SenderInv q) (run : scalar.swift.link_blocked net flow q link = ok (.Ok blocked)) : Holds net flow q link blocked := by
  unfold scalar.swift.link_blocked at run
  unfold Holds
  cases link with
  | none => cases same run; rfl
  | some l =>
    simp only [credit_state_read, bind_ok] at run
    cases credit : creditOf (some l) with
    | none =>
      rw [credit] at run
      obtain ⟨p, class', run⟩ := bound run
      cases p with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok p =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at run
        obtain ⟨b, paused, run⟩ := bound run
        cases same run
        exact ⟨p, class', paused_reads paused⟩
    | some credit' =>
      rw [credit] at run
      obtain ⟨needed, units, run⟩ := bound run
      cases same run
      refine ⟨needed, rfl, ?_⟩
      split at units
      · rename_i more
        rw [ite_eq_left (show q.next_psn.val < q.total_bytes.val from more)]
        obtain ⟨size, sized, units⟩ := bound units
        obtain ⟨size', sized', value⟩ := SwiftProof.packet_size_refines q.mtu_bytes q.total_bytes q.next_psn usual.next_le_total
        have shared : RustSwift.swift.packet_size = swift.packet_size := by with_unfolding_all rfl
        rw [shared] at sized'
        cases same (sized.symm.trans sized')
        exact ⟨size, value, units⟩
      · rename_i more
        rw [ite_eq_right (show ¬q.next_psn.val < q.total_bytes.val from more)]
        cases same units; rfl

/-- **The step of the pacer**: its state, its packet and its timers are those of `onPace`. -/
theorem swift_paces {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    {q : image.SwiftGenerator} (kind : g.kind = .Swift q) (usual : SenderInv q)
    (run : scalar.host.pair.swift c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows')) :
    ∃ blocked q' sr, scalar.swift.link_blocked c.network c.flow q link = ok (.Ok blocked) ∧ pfc = link ∧
      q.pacing_timer_payload = c.parent.payload ∧
      SwiftSpec.onPace (senderConfigOf q) (swiftState g q) c.network.stop_time_ns.val c.parent.key.time_ns.val blocked = .ok sr ∧
      Became g g' q q' sr.state ∧ Recounted g g' q' 0 ∧ sourced.val = v.val + step.data.toList.length ∧
      Option.Rel (Emitted c.flow c.parent.key.time_ns) step.data sr.emitted ∧ step.tick_ns.map (·.val) = sr.paceTimerNs ∧
      step.timer_ns.map (·.val) = sr.rtoTimerNs := by
  obtain ⟨q1, blocked, out, q', kind1, token, gate, pace, rfl, link', _⟩ := PairTick.swift_ticked run
  obtain rfl : q = q1 := image.FlowGeneratorKind.Swift.inj (kind.symm.trans kind1)
  obtain ⟨res, s', be, pe, nt, st, call, refines⟩ := SwiftProof.on_pace_refines q g.bytes_emitted g.packets_emitted
    g.next_emission.departure_time_ns g.next_emission.status c.network.stop_time_ns c.parent.key.time_ns blocked usual
  rw [on_pace_shared] at call
  have token' : s'.pacing_timer_payload = q.pacing_timer_payload := pace_token _ call
  have pace := PairTick.swift_pace_plain pace
  unfold scalar.swift.pace at pace
  rw [call, bind_ok] at pace
  simp only [uncurry] at pace
  cases res with
  | Err e =>
    obtain ⟨_, mapped, pace⟩ := bound pace
    obtain ⟨_, _, mapped⟩ := bound mapped
    cases same mapped
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at pace
  | Ok sent =>
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at pace
  split at refines
  · rename_i _ sr ok' spec
    cases ok'
    obtain ⟨config, state, emitted, tick, timer, inv⟩ := refines
    cases has : sent.emitted with
    | none =>
      rw [has] at pace emitted
      dsimp only at pace
      obtain ⟨_, left, pace⟩ := bound pace
      simp only [Bool.false_eq_true, ite_false] at pace
      have eq := same pace
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl', rfl, rfl, rfl, rfl⟩ := eq
      obtain ⟨data, paced, late, record⟩ := out
      cases rfl'
      exact ⟨blocked, s', sr, gate, link', token, spec, ⟨config, token', state, rfl⟩, ⟨rfl, left_value left, rfl⟩, rfl, by rw [← emitted]; exact .none,
        tick, timer⟩
    | some e =>
      rw [has] at pace emitted
      dsimp only at pace
      obtain ⟨⟨r2, n1, s1⟩, names, pace⟩ := bound pace
      simp only [uncurry] at pace
      cases r2 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at pace
      | Ok id =>
      simp only [bind_ok] at pace
      obtain ⟨d, made, pace⟩ := bound pace
      obtain ⟨_, left, pace⟩ := bound pace
      simp only [Bool.false_eq_true, ite_false] at pace
      have eq := same pace
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl', rfl, rfl, rfl, rfl⟩ := eq
      obtain ⟨data, paced, late, record⟩ := out
      cases rfl'
      cases same made
      exact ⟨blocked, s', sr, gate, link', token, spec, ⟨config, token', state, rfl⟩, ⟨rfl, left_value left, rfl⟩, allocates_one _ names _ rfl,
        by rw [← emitted]; exact .some ⟨rfl, rfl, rfl, _, rfl, rfl⟩, tick, timer⟩
  · rename_i no _; cases no
  · exact refines.elim

/-- **Each tick of a Swift sender is a step of the specification.** A tick of a sender that is no Swift pair has a row of
    its own. -/
theorem swift_tick {flow : event.FlowId} {token : Nat} {b : Born} (named : flow.val = token) (now : OccursAt net slot input.privateState.rest)
    (all : Healthy net ⟨id, .host, slot⟩ input) (does : PairTicks false flow input.privateState.rest (idle input) a b)
    (follows : Follows input a mark seq (takes input a none b) res) :
    SwiftTick net token a mark seq input res ∨ ∃ (position : Usize) (g : image.FlowGeneratorState), input.privateState.rest.finds flow (some position) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧ ∀ q, g.kind ≠ .Swift q := by
  obtain ⟨found, position, g, count, step, g', next, sourced, pfc, sel, finds, at', which, size, run, rfl⟩ := does
  have mem := List.mem_of_getElem? at'
  have own : g.flow = flow := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
  by_cases swift : ∃ q, g.kind = .Swift q
  case neg => exact .inr ⟨position, g, finds, at', fun q is => swift ⟨q, is⟩⟩
  obtain ⟨q, kind⟩ := swift
  obtain ⟨config, inv, _⟩ := all.pair now mem kind
  rw [transport_swift kind, tick_swift] at run
  obtain ⟨⟨_, _, _, _, _, _⟩, run, done⟩ := bound run
  cases same done
  have made := PairTick.swift_made _ run _ rfl
  rw [now.occurs.image] at run size
  obtain ⟨blocked, q', r, gate, rfl, token, spec, became, counts, one, data, tick, timer⟩ := swift_paces kind inv run
  subst own
  exact .inl ⟨position, g, g', q, q', blocked, r, count, next, sourced, step.data, step.tick_ns, step.timer_ns, _, at', named, kind, token, config,
    link_holds inv gate, spec, became, counts, data, size, made.issued, one, tick, timer, rfl, follows⟩

/-! ## The retransmission timer -/

/-- **A timeout of a Swift sender.** `token` is the flow of the packet that the timer carries. `onTimeout` is the step of the specification: the
    pair goes back to its oldest unacknowledged byte. The new timers are those of the specification, and nothing else changes. -/
def SwiftExpires (net : image.SimulationImage) (token : Nat) (a : Raw) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (position : Usize) (g g' : image.FlowGeneratorState) (q q' : image.SwiftGenerator) (r : SwiftSpec.TimeoutStepResult)
    (tick : Option U64) (deadline : U64),
    k.state.generators.val[position.val]? = some g ∧ g.flow.val = token ∧ g.kind = .Swift q ∧ q.pacing_timer_payload = a.payload ∧
    Configured net g.flow q ∧ SwiftSpec.liveTimeout (swiftState g q) a.key.time_ns.val = true ∧
    SwiftSpec.onTimeout (senderConfigOf q) (swiftState g q) net.stop_time_ns.val a.key.time_ns.val = .ok r ∧
    Became g g' q q' r.state ∧ g'.feedback = g.feedback ∧ deadline.val = r.newRtoNs ∧ tick.map (·.val) = r.paceTimerNs ∧
    Fires input a seq { k with state := { k.state with generators := k.state.generators.set position g' } } (Alarm.timers tick (some deadline)) res

/-- **A Swift sender ignores a timer** that is not its own, or whose deadline it moved. Nothing changes. -/
def SwiftStale (token : Nat) (a : Raw) (seq : Nat) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ (position : Usize) (g : image.FlowGeneratorState) (q : image.SwiftGenerator),
    input.privateState.rest.state.generators.val[position.val]? = some g ∧ g.flow.val = token ∧ g.kind = .Swift q ∧
    ¬(SwiftSpec.liveTimeout (swiftState g q) a.key.time_ns.val = true ∧ q.pacing_timer_payload = a.payload) ∧
    Fires input a seq input.privateState.rest [] res

/-- The test of the engine is the one of the specification. -/
theorem live_iff {g : image.FlowGeneratorState} {q : image.SwiftGenerator} :
    SwiftDue q g a ↔ SwiftSpec.liveTimeout (swiftState g q) a.key.time_ns.val = true ∧ q.pacing_timer_payload = a.payload := by
  have live := SwiftProof.live_timeout_refines q g.bytes_emitted g.packets_emitted g.next_emission.departure_time_ns
    g.next_emission.status a.key.time_ns
  rw [live_timeout_shared] at live
  unfold SwiftDue
  rw [live, ok.injEq]

/-- **Each timer of a Swift sender is a timeout of the specification**, or the sender ignores it and nothing changes. A
    timer of a sender that is no Swift pair has a row of its own. -/
theorem swift_timeout {image : SimulationImage Rows} {h : model.TransitionHandler} {mark : Bool}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} (now : OccursAt net slot input.privateState.rest)
    (all : Healthy net ⟨id, .host, slot⟩ input)
    (call : Alarm.Alarms image (Renews (tokenFlow image) anyQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftExpires net (tokenFlow image a) a seq input res ∨ SwiftStale (tokenFlow image a) a seq input res ∨
      ∃ g ∈ input.privateState.rest.state.generators.val, g.flow.val = tokenFlow image a ∧ ∀ q, g.kind ≠ .Swift q := by
  obtain ⟨_, _, kind, _, _, _, _, _, _, rest, ops, last, out, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨flow, position, i, g, new, carried, index, first, at', step, how⟩ := renews
  have own : g.flow = flow := now.occurs.named index first at'
  have token : g.flow.val = tokenFlow image a := by rw [own]; exact carried
  have mem := List.mem_of_getElem? at'
  rcases step with ⟨_, _, is, _⟩ | ⟨_, _, _, is, _⟩ | ⟨_, is, _⟩ | step
  iterate 3 exact .inr (.inr ⟨g, mem, token, fun _ other => by cases is.symm.trans other⟩)
  have ⟨q, is, how'⟩ := step
  cases new with
  | none =>
    obtain ⟨rfl, rfl⟩ := how
    exact .inr (.inl ⟨position, g, q, at', token, is, fun live => how' (live_iff.mpr live), rfl, rfl, rfl⟩)
  | some new =>
    obtain ⟨rfl, rfl⟩ := how
    obtain ⟨config, inv, _⟩ := all.pair now mem is
    obtain ⟨due, _, q1, _, _, late', made⟩ := how'
    have token' := timeout_token _ late'
    obtain ⟨live, mine⟩ := live_iff.mp due
    obtain ⟨q', r, deadline, is', late, spec, config', state, moved, tick, _⟩ := swiftQp_refines step is inv
    rw [now.occurs.image] at spec
    obtain rfl : q' = q1 := by rw [made] at is'; cases is'; rfl
    refine .inl ⟨position, g, new.generator, q, q', r, new.tick, deadline, at', token, is, mine, config, live, spec,
      ⟨config', token', state, by rw [made]⟩, by rw [made], moved, tick, ?_, by rw [← late]; rfl, rfl⟩
    rw [← late, made]; rfl

end DispatchProof.OnSpec
