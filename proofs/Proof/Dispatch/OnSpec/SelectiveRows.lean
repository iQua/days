import Proof.Dispatch.OnSpec.SelectiveSound

/-! # The steps of a sender with selective recovery

An ACK or a NACK (`SelectiveReply`), a timeout (`SelectiveTimeout`), a timer that is out of date (`SelectiveExpired`), and a
pacing tick (`SelectiveTick`). The steps of the receiver are in `SelectiveReceiver`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SelectiveProof (Live ReceiverInv)

/-- **The step writes the record `s'` of the flow**, and no other record of a sender or a receiver. -/
def Records (sel sel' : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) (s' : roce_selective.RoceSelectiveSenderState) :
    Prop :=
  recordFor sel' flow = some s' ∧ (∀ f, f ≠ flow → recordFor sel' f = recordFor sel f) ∧
    ∀ state', sel' = some state' → ∃ state, sel = some state ∧ state'.receivers = state.receivers

theorem records_of {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {s s' : roce_selective.RoceSelectiveSenderState} {back} (found : scalar.selective.find_sender_mut sel flow = ok (some s, back))
    (named : s'.flow = s.flow) : Records sel (back (some s')) flow s' := by
  obtain ⟨_, ⟨_, now⟩, _⟩ := PairTick.relent found named
  exact ⟨recordFor_some now, fun f other => records_kept found named other, fun _ is => lent_receivers found is⟩

/-- **An ACK or a NACK at a sender with selective recovery.** `SelectiveFedOnSpec` is the step of the specification. No packet joins the
    queue, and no other sender changes. -/
def SelectiveReply (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (said : SelectiveSaid) (cls : U8) (position : Usize) (g : image.FlowGeneratorState)
    (r r' : image.RoceGenerator) (s s' : roce_selective.RoceSelectiveSenderState) (out : SelectiveReaction) (plan : Plan HostArm.Kept),
    Brings content a packet ∧ packet.kind = said.kind ∧ st.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧
    g.kind = .Roce r ∧ recordFor st.roce_selective g.flow = some s ∧ scalar.image_flow_priority net g.flow = ok (.Ok cls) ∧
    SelectiveFedOnSpec net.stop_time_ns cls said st.pfc position g r s a out r' s' ∧ out.generator.kind = .Roce r' ∧
    Records st.roce_selective out.selective g.flow s' ∧
    plan = { rest := { input.privateState.rest with state := { st with
                generators := st.generators.set position out.generator, roce_selective := out.selective, pfc := out.pfc } }
             wake := input.privateState.wake, waiting := input.privateState.waiting, join := ⟨false, [], [], [], input.serviceQueue⟩
             ops := asks a.target r'.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns, ends := some .Feedback } ∧
    Follows input a mark seq plan res (out.timers.superseded_ns.map fun t => ⟨.roce r'.pacing_timer_payload.val, t.val⟩)

/-- **A timeout of a sender with selective recovery.** `SelectiveTimedOutOnSpec` is the step of the specification: the sender asks for
    each packet again that is not acknowledged, or ends its last retry. Nothing else changes. -/
def SelectiveTimeout (net : image.SimulationImage) (a : Raw) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (position : Usize) (g : image.FlowGeneratorState) (r r' : image.RoceGenerator) (s s' : roce_selective.RoceSelectiveSenderState)
    (new : Renewal) (cls : U8),
    k.state.generators.val[position.val]? = some g ∧ g.kind = .Roce r ∧ recordFor k.state.roce_selective g.flow = some s ∧
    scalar.image_flow_priority net g.flow = ok (.Ok cls) ∧
    SelectiveTimedOutOnSpec net.stop_time_ns cls k.state.pfc position g r s a new r' s' ∧ new.generator.kind = .Roce r' ∧
    Records k.state.roce_selective new.selective g.flow s' ∧
    res.nextState.privateState.rest = { k with state := { k.state with
      generators := k.state.generators.set position new.generator, pfc := new.pfc, roce_selective := new.selective } } ∧
    res.nextState.serviceQueue = input.serviceQueue ∧ res.children = Alarm.sends a seq (Alarm.timers new.tick new.deadline)

/-- **A sender whose timer is out of date** ignores it. -/
def SelectiveExpired (im : SimulationImage Rows) (a : Raw) (input : RoleState Rows .host) : Prop :=
  ∃ (position : Usize) (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState),
    input.privateState.rest.state.generators.val[position.val]? = some g ∧ g.flow.val = tokenFlow im a ∧ g.kind = .Roce r ∧
    recordFor input.privateState.rest.state.roce_selective g.flow = some s ∧
    (SelectiveSpec.liveTimeout (SelectiveProof.selectiveSenderState g r s) a.key.time_ns.val s.timer_generation.val &&
      decide (r.pacing_timer_payload = a.payload)) = false

/-- **A pacing tick of a sender with selective recovery.** `SelectiveTickedOnSpec` is the step of the specification. The pair sends its
    next packet, or waits for its window or for the link. The packet joins the queue at once. -/
def SelectiveTick (net : image.SimulationImage) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (position : Usize) (g g' : image.FlowGeneratorState) (r r' : image.RoceGenerator) (s s' : roce_selective.RoceSelectiveSenderState)
    (count next sourced : U64) (cls : U8) (step : scalar.host.pair.Tick) (pfc : Option image.HostPfcState)
    (sel : Option roce_selective.HostSelectiveRoceState) (b : Born),
    k.state.generators.val[position.val]? = some g ∧ g.kind = .Roce r ∧ recordFor k.state.roce_selective g.flow = some s ∧
    count.val = net.nodes.val.length ∧ scalar.image_flow_priority net g.flow = ok (.Ok cls) ∧
    SelectiveTickedOnSpec net g.flow cls position count k.state.pfc pfc g r s a k.state.next_payload_seq k.state.sourced_packets next sourced
      step g' r' s' ∧ g'.kind = .Roce r' ∧ Records k.state.roce_selective sel g.flow s' ∧
    b = ⟨{ k.state with
            generators := k.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced, pfc := pfc
            roce_selective := sel },
      k.segments, step.data.toList, [], timerOps a step.tick_ns step.timer_ns ++ readyOps a (idle input) step.data⟩ ∧
    Follows input a mark seq (takes input a none b) res

/-- A timer of the flow `n` is for a sender of the host that is no RoCE pair with DCQCN. -/
def OtherSender (k : HostArm.Kept) (n : Nat) : Prop := ∃ g ∈ k.state.generators.val, g.flow.val = n ∧ Unpaired g

section
variable {HPCC : Bool} {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {id slot : Nat}
  {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}

/-- **Each ACK and each NACK at a sender with selective recovery is a step of the specification**, in a run without stages. -/
theorem selective_reply {seq : Nat} (flat : Unstaged net) (now : OccursAt net slot input.privateState.rest)
    (good : Recovering HPCC net ⟨id, .host, slot⟩ input) (does : selectiveReplies content .host input a plan timer)
    (follows : Follows input a mark seq plan res timer) : SelectiveReply net content a mark seq input res := by
  obtain ⟨packet, said, position, i, g, out, c, ms, first, brought, spoken, index, finds, at', step, rfl, starts, rfl, rfl⟩ := does
  have flow : g.flow = packet.flow := now.occurs.named index finds at'
  rw [now.occurs.image] at step
  have ⟨_, r, s, back, _, _, _, _, kind, found, _⟩ := step
  have look : recordFor input.privateState.rest.state.roce_selective g.flow = some s := flow ▸ recordFor_some found
  have good : Recovers HPCC net _ _ _ _ := good
  obtain ⟨r', s', cls, class', spec, stored, kind', _, named, token⟩ := (good.live _ g r s at' kind look).feeds kind found step
  obtain ⟨rfl, rfl⟩ := unstaged_follows (now.unstaged flat) rfl starts
  rw [withStarts_quiet index rfl] at follows
  exact ⟨packet, said, cls, position, g, r, r', s, s', out, _, brought, spoken, at', flow, kind, look, flow ▸ class', spec, kind',
    flow ▸ stored ▸ records_of found named, rfl, by rw [← token]; exact follows⟩

/-- **Each timer of a sender with selective recovery is a timeout of the specification**, or it is out of date and nothing changes.
    A timer that is not for a Go-back-N pair is for such a sender, or for one that uses HPCC or Swift. -/
theorem selective_timeout_row {image : SimulationImage Rows} {h : model.TransitionHandler} {mark : Bool}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} (one : OneSender net)
    (now : OccursAt net slot input.privateState.rest) (good : Recovering HPCC net ⟨id, .host, slot⟩ input)
    (call : Alarm.Alarms image (Renews (tokenFlow image) anyQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (other : OtherPair input.privateState.rest (tokenFlow image a)) :
    SelectiveTimeout net a seq input res ∨ SelectiveExpired image a input ∧ res.nextState.privateState.rest = input.privateState.rest ∨
      OtherSender input.privateState.rest (tokenFlow image a) := by
  obtain ⟨_, _, kind, _, _, _, _, _, _, rest, ops, last, out, renews, _, _, _, _, rfl⟩ := call
  obtain ⟨flow, position, i, g, new, carried, index, first, at', step, how⟩ := renews
  have own : g.flow = flow := now.occurs.named index first at'
  have token : g.flow.val = tokenFlow image a := by rw [own]; exact carried
  have mem := List.mem_of_getElem? at'
  rw [now.occurs.image] at step
  have good : Recovers HPCC net _ _ _ _ := good
  rcases step with ⟨none', step⟩ | step | step | step
  · obtain ⟨r, is, _⟩ := step
    subst own
    obtain ⟨g', mem', token', not⟩ := other
    obtain ⟨j, at2⟩ := List.getElem?_of_mem mem'
    have same' : j = position.val := now.single one _ _ _ _ at2 at' (UScalar.eq_of_val_eq (token'.trans token.symm))
    subst same'
    cases Option.some.inj (at2.symm.trans at')
    exact absurd ⟨r, is, plain_bare none'⟩ not
  · have ⟨r, s, back, is, found, _⟩ := step
    have look : recordFor input.privateState.rest.state.roce_selective g.flow = some s := own ▸ recordFor_some found
    cases new with
    | none =>
      obtain ⟨rfl, rfl⟩ := how
      obtain ⟨r1, s1, is1, look1, stale⟩ := Live.stale step
      exact .inr (.inl ⟨⟨position, g, r1, s1, at', token, is1, own ▸ look1, stale⟩, rfl⟩)
    | some new =>
      obtain ⟨rfl, rfl⟩ := how
      obtain ⟨r', s', cls, class', spec, stored, is', _, named⟩ := (good.live _ g r s at' is look).expires is
        (anyQp_live (.inr (.inl step)) own (now.occurs.counted g mem)) found step
      exact .inl ⟨position, g, r, r', s, s', new, cls, at', is, look, own ▸ class', spec, is', own ▸ stored ▸ records_of found named, rfl, rfl, rfl⟩
  all_goals
    obtain ⟨_, is, _⟩ := step
    exact .inr (.inr ⟨g, mem, token, fun r other => by cases is.symm.trans other⟩)

/-- **Each tick of a sender with selective recovery is a step of the specification.** A tick that is not for a Go-back-N pair is for
    such a sender, or for one that uses HPCC or Swift. -/
theorem selective_tick {H : Bool} {seq : Nat} {flow : event.FlowId} {b : Born} (one : OneSender net) (now : OccursAt net slot input.privateState.rest)
    (senders : Senders net ⟨id, .host, slot⟩ input)
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (good : Recovering H net ⟨id, .host, slot⟩ input) (does : PairTicks HPCC flow input.privateState.rest (idle input) a b)
    (follows : Follows input a mark seq (takes input a none b) res) (other : OtherPair input.privateState.rest flow.val) :
    SelectiveTick net a mark seq input res ∨ OtherSender input.privateState.rest flow.val := by
  obtain ⟨found, position, g, count, step, g', next, sourced, pfc, sel, finds, at', which, size, run, rfl⟩ := does
  have mem := List.mem_of_getElem? at'
  have own : g.flow = flow := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
  by_cases pair : ∃ r, g.kind = .Roce r
  case neg => exact .inr ⟨g, mem, congrArg (·.val) own, fun r is => pair ⟨r, is⟩⟩
  obtain ⟨r, kind⟩ := pair
  obtain ⟨look, back, borrow⟩ := looks_record which
  cases found with
  | none =>
    obtain ⟨g', mem', token', not⟩ := other
    obtain ⟨j, at2⟩ := List.getElem?_of_mem mem'
    have same' : j = position.val := now.single one _ _ _ _ at2 at' ((UScalar.eq_of_val_eq token').trans own.symm)
    subst same'
    cases Option.some.inj (at2.symm.trans at')
    exact absurd ⟨r, kind, back, own ▸ borrow⟩ not
  | some s =>
  rw [kind] at run
  change scalar.host.pair.tick scalar.host.pair.SELECTIVE _ _ _ _ _ _ _ _ = _ at run
  unfold scalar.host.pair.tick at run
  rw [ite_eq_right (by simp [scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N]), ite_eq_left (by rfl), now.occurs.image] at run
  rw [now.occurs.image] at size
  obtain ⟨cls, class'⟩ := sender_class flowed senders now at'
  subst own
  have good : Recovers H net _ _ _ _ := good
  obtain ⟨r', s', spec, stored, kind', _, named⟩ := (good.live _ g r s at' kind look).ticks kind class' borrow run
  exact .inl ⟨position, g, g', r, r', s, s', count, next, sourced, cls, step, pfc, sel, _, at', kind, look, size, class', spec, kind',
    stored ▸ records_of borrow named, rfl, follows⟩

end

end DispatchProof.OnSpec
