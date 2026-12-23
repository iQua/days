import Proof.Dispatch.OnSpec.Recovering
import Proof.Dispatch.OnSpec.SelectiveReceiver

/-! # The pairs with selective records in every state of a run

`Recovering` says that the pairs with selective records of each host are in a good state (`Recovers`). The checks of the validator
give it at the start (`Recovery`), and each call of the bodies of a run keeps it (`recovering`).

This holds for an image without stages. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SelectiveProof (Live Held ReceiverInv CursorLeMin waitsOn)

/-! ## The three steps of a pair -/

section
variable {HPCC : Bool} {net : image.SimulationImage} {active : Nat → Prop} {gens : List image.FlowGeneratorState}
  {sel sel' : Option roce_selective.HostSelectiveRoceState} {pfc pfc' : Option image.HostPfcState} {position : Usize}
  {g g' : image.FlowGeneratorState} {a : Raw}

/-- What a step writes back: its own record, and no other one. -/
theorem written_back {flow : event.FlowId} {s s' : roce_selective.RoceSelectiveSenderState} {back}
    (found : scalar.selective.find_sender_mut sel flow = ok (some s, back)) (named : s'.flow = s.flow) :
    recordFor (back (some s')) flow = some s' ∧ (∀ f, f ≠ flow → recordFor (back (some s')) f = recordFor sel f) ∧
      ((∀ state, sel = some state → ∀ p ∈ state.receivers.val, ReceiverInv p) →
        ∀ state, back (some s') = some state → ∀ p ∈ state.receivers.val, ReceiverInv p) := by
  obtain ⟨_, ⟨_, now⟩, _⟩ := PairTick.relent found named
  refine ⟨recordFor_some now, fun f other => records_kept found named other, fun all state is => ?_⟩
  obtain ⟨state₀, was, same'⟩ := lent_receivers found is
  rw [same']; exact all state₀ was

/-- An ACK or a NACK. -/
theorem Recovers.feeds (old : Recovers HPCC net active gens sel pfc) (at' : gens[position.val]? = some g)
    (single : ∀ (i j : Nat) g g', gens[i]? = some g → gens[j]? = some g' → g.flow = g'.flow → i = j)
    {packet : image.PacketDescriptor} {said : SelectiveSaid} {node : event.NodeId} {out : SelectiveReaction} (own : g.flow = packet.flow)
    (step : SelectiveReacts node net packet said sel pfc position g a out) :
    Recovers HPCC net active (gens.set position.val out.generator) out.selective out.pfc := by
  have flow : out.generator.flow = g.flow := (step.keeps own).flow
  have ⟨_, r, s, back, _, _, _, _, kind, found, _⟩ := step
  have look : recordFor sel g.flow = some s := own ▸ recordFor_some found
  obtain ⟨r', s', cls, class', spec, stored, kind', live, named, _⟩ := (old.live _ g r s at' kind look).feeds kind found step
  obtain ⟨mine, others, receivers⟩ := written_back found named
  obtain ⟨_, _, _, reacted, _, _, moves⟩ := spec 0
  refine old.one at' single (fun f other => by rw [stored]; exact others f (own ▸ other)) (stored ▸ receivers old.receivers)
    (fun _ => moves.touches) fun r1 s1 is look1 => ?_
  cases kind'.symm.trans is
  rw [flow, own, stored, mine] at look1
  cases look1
  refine ⟨live, fun _ cls1 class1 => ?_⟩
  obtain rfl : cls = cls1 := by rw [flow, own, class'] at class1; cases same class1; rfl
  refine ⟨r, s, _, kind, flow, look, moves, ?_⟩
  · rw [reacted.held]; tauto

/-- A timeout. -/
theorem Recovers.expires (old : Recovers HPCC net active gens sel pfc) (at' : gens[position.val]? = some g)
    (single : ∀ (i j : Nat) g g', gens[i]? = some g → gens[j]? = some g' → g.flow = g'.flow → i = j)
    {flow : event.FlowId} {new : Renewal} (own : g.flow = flow) (counted : Counted sel g)
    (step : selectiveQp net flow pfc sel position g a (some new)) :
    Recovers HPCC net active (gens.set position.val new.generator) new.selective new.pfc := by
  have same' : new.generator.flow = g.flow := congrArg Prod.fst (selective_spares step own counted).1
  have ⟨r, s, back, kind, found, _⟩ := step
  subst own
  have look := recordFor_some found
  obtain ⟨r', s', cls, class', spec, stored, kind', live, named⟩ :=
    (old.live _ g r s at' kind look).expires kind (anyQp_live (.inr (.inl step)) rfl counted) found step
  obtain ⟨mine, others, receivers⟩ := written_back found named
  obtain ⟨_, _, _, reacted, _, _, moves⟩ := spec 0
  refine old.one at' single (fun f other => by rw [stored]; exact others f other) (stored ▸ receivers old.receivers)
    (fun _ => moves.touches) fun r1 s1 is look1 => ?_
  cases kind'.symm.trans is
  rw [same', stored, mine] at look1
  cases look1
  refine ⟨live, fun _ cls1 class1 => ?_⟩
  obtain rfl : cls = cls1 := by rw [same', class'] at class1; cases same class1; rfl
  refine ⟨r, s, _, kind, same', look, moves, ?_⟩
  · rw [reacted.held]; tauto

/-- A pacing tick. The place of the pair belongs to no stage that waits. -/
theorem Recovers.ticks (old : Recovers HPCC net active gens sel pfc) (at' : gens[position.val]? = some g)
    (single : ∀ (i j : Nat) g g', gens[i]? = some g → gens[j]? = some g' → g.flow = g'.flow → i = j)
    {flow : event.FlowId} {count next sourced next' sourced' : U64} {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    {cls : U8} (class' : scalar.image_flow_priority net flow = ok (.Ok cls))
    {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {back} (own : g.flow = flow) (kind : g.kind = .Roce r)
    (fixed : fixedOf g' = fixedOf g) (runs : active position.val) (found : scalar.selective.find_sender_mut sel flow = ok (some s, back))
    (run : scalar.host.pair.selective_repeat
      { network := net, full := false, node := a.target, node_count := count, parent := a, flow := flow, position := position }
      g next sourced pfc sel rows = ok (.Ok step, g', next', sourced', pfc', sel', rows')) :
    Recovers HPCC net active (gens.set position.val g') sel' pfc' := by
  have same' : g'.flow = g.flow := congrArg Prod.fst fixed
  subst own
  have look := recordFor_some found
  obtain ⟨r', s', spec, stored, kind', live, named⟩ := (old.live _ g r s at' kind look).ticks kind class' found run
  obtain ⟨mine, others, receivers⟩ := written_back found named
  obtain ⟨_, _, _, armed, _, how, _, _, _, config, moves⟩ := spec 0
  have awake : ¬Held g r s := by
    rintro ⟨waits, _⟩
    simp [waitsOn, SelectiveProof.selectiveSenderState, SelectiveProof.selectivePacer, armed.tick] at waits
  refine old.one at' single (fun f other => by rw [stored]; exact others f other) (stored ▸ receivers old.receivers)
    (fun _ => moves.touches) fun r1 s1 is look1 => ?_
  cases kind'.symm.trans is
  rw [same', stored, mine] at look1
  cases look1
  refine ⟨live, fun _ cls1 class1 => ?_⟩
  obtain rfl : cls = cls1 := by rw [same', class'] at class1; cases same class1; rfl
  refine ⟨r, s, _, kind, same', look, moves, ?_⟩
  · rcases how with ⟨stops, ticked⟩ | ⟨runs', ticked⟩
    · rw [ticked.blocked_held config]
      simp [awake, stops, runs]
    · simp [awake, runs', ticked.open_held config]

end

/-! ## The start -/

/-- **What the validator checks of the pairs with selective records** (`validate_selective_sender`), beyond `Asked` and `Bound`. The
    cursor of a sender is before its queued repairs, so that it finds the first one: an image without queued repairs has this
    (`no_repairs`). Each receiver passed its check against the sender of its flow. The set of a class holds exactly the pairs that
    wait for the link. -/
structure Recovery (im : image.SimulationImage) : Prop where
  cursors : ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, ∀ r s, g.kind = .Roce r → recordFor h.roce_selective g.flow = some s →
    CursorLeMin s
  receivers : ∀ h ∈ im.host_states.val, ∀ state, h.roce_selective = some state → ∀ p ∈ state.receivers.val,
    ∃ h' ∈ im.host_states.val, ∃ g ∈ h'.generators.val, ∃ r s, g.kind = .Roce r ∧ recordFor h'.roce_selective g.flow = some s ∧
      validate.selective.receiver r s p = ok (.Ok ())
  waits : ∀ h ∈ im.host_states.val, ∀ l, h.pfc = some l → ∀ (i : Nat) g r s cls, h.generators.val[i]? = some g → g.kind = .Roce r →
    recordFor h.roce_selective g.flow = some s → scalar.image_flow_priority im g.flow = ok (.Ok cls) → ∀ (c : Nat) w,
      l.pause_parked.val[c]? = some w → (i ∈ members w ↔ c = cls.val ∧ PfcControl.Host.activeAt h.stages.deref i = true ∧ Held g r s)

/-- An image without selective records has nothing to check. -/
theorem Recovery.bare {im : image.SimulationImage} (none' : ∀ h ∈ im.host_states.val, h.roce_selective = none) : Recovery im := by
  have empty : ∀ h ∈ im.host_states.val, ∀ {flow s}, recordFor h.roce_selective flow = some s → False := fun h mem flow s is => by
    rw [none' h mem, bare_record ⟨_, rfl⟩] at is; cases is
  refine ⟨fun h mem _ _ _ _ _ is => (empty h mem is).elim, fun h mem state is => ?_, fun h mem _ _ _ _ _ _ _ _ _ is => (empty h mem is).elim⟩
  rw [none' h mem] at is; cases is

section
variable {im : image.SimulationImage} {via : Wiring.Choices}

/-- The checks of the validator put a pair with a record in a valid state. -/
theorem Recovery.inv (p : Start.Passed im via) (bound : Start.Bound im) {h : image.HostState} (inH : h ∈ im.host_states.val)
    {g : image.FlowGeneratorState} (inG : g ∈ h.generators.val) {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    (kind : g.kind = .Roce r) (look : recordFor h.roce_selective g.flow = some s) :
    SelectiveProof.SenderInv g r s ∧ RoceProof.Ready r ∧ (r.window_parked = true → r.pacer_armed = false) := by
  obtain ⟨mode, config, control⟩ := bound.pairs h inH g inG r kind
  have asked := p.asked h inH g inG
  unfold Start.Asked at asked
  rw [kind] at asked
  obtain ⟨_, found⟩ := recordFor_found look
  obtain ⟨stated, _, _, _, _, timed⟩ := asked.2 _ _ found
  have ready := RoceProof.controller_ready r mode config (controlled _ control)
  obtain ⟨_, status⟩ := SelectiveProof.state_ends stated
  exact ⟨(SelectiveProof.validate_selective_state_timeout_admits ready.maximum stated timed).1, ready, fun waits =>
    SelectiveProof.parked_idle waits status⟩

/-- **The pairs of an accepted image are in a good state.** -/
theorem Recovery.started {HPCC : Bool} (recovery : Recovery im) (p : Start.Passed im via) (bound : Start.Bound im) {h : image.HostState}
    (inH : h ∈ im.host_states.val) :
    Recovers HPCC im (fun i => PfcControl.Host.activeAt h.stages.deref i = true) h.generators.val h.roce_selective h.pfc := by
  refine ⟨fun i g r s at' kind look => ?_, fun _ l is => (bound.waits h inH l is).order, fun _ l is => recovery.waits h inH l is, fun state is q mem => ?_⟩
  · have inG := List.mem_of_getElem? at'
    obtain ⟨inv, ready, parked⟩ := Recovery.inv p bound inH inG kind look
    exact ⟨⟨inv, recovery.cursors h inH g inG r s kind look, parked⟩, ready⟩
  · obtain ⟨h', inH', g, inG, r, s, kind, look, check⟩ := recovery.receivers h inH state is q mem
    obtain ⟨inv, _⟩ := Recovery.inv p bound inH' inG kind look
    exact (SelectiveProof.validate_selective_receiver_admits inv.facts.mtu inv.facts.total inv.facts.reorder inv.facts.reorderMax check).1

end

/-! ## The whole run -/

/-- `plain` and `Bare` say the same: the host has no record of the flow. -/
theorem plain_bare {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} (none' : plain sel flow) : Bare sel flow := by
  unfold Bare scalar.selective.find_sender_mut
  cases sel with
  | none => exact ⟨_, rfl⟩
  | some s => dsimp only; rw [none' s rfl, bind_ok]; exact ⟨_, rfl⟩

theorem looks_record {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} {found}
    (look : scalar.selective.find_sender sel flow = ok found) :
    recordFor sel flow = found ∧ ∃ back, scalar.selective.find_sender_mut sel flow = ok (found, back) := by
  have lent : ∃ back, scalar.selective.find_sender_mut sel flow = ok (found, back) := by
    unfold scalar.selective.find_sender at look
    unfold scalar.selective.find_sender_mut
    cases sel with
    | none => cases same look; exact ⟨_, rfl⟩
    | some state =>
      obtain ⟨o, position, look⟩ := bound look
      simp only [position, bind_ok]
      cases o with
      | none => cases same look; exact ⟨_, rfl⟩
      | some position =>
        obtain ⟨s, at', look⟩ := bound look
        cases same look
        simp [Slice.index_mut_usize, at']
  refine ⟨?_, lent⟩
  obtain ⟨_, borrow⟩ := lent
  cases found with
  | none => exact recordFor_none borrow
  | some s => exact recordFor_some borrow

/-- No two senders of a host have one flow. -/
theorem OccursAt.single {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k) (one : OneSender net) :
    ∀ (i j : Nat) g g', k.state.generators.val[i]? = some g → k.state.generators.val[j]? = some g' → g.flow = g'.flow → i = j := by
  intro i j g g' at1 at2 flow
  obtain ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, host, Option.map_some] at same
  obtain ⟨s₀, first, eq⟩ := Option.map_eq_some_iff.mp same.symm
  have back : ∀ {i : Nat} {g}, k.state.generators.val[i]? = some g → ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ g₀.flow = g.flow := by
    intro i g at'
    have here : s.generators.val[i]? = some g := by rw [state] at at'; exact at'
    have same := congrArg (·[i]?) eq
    simp only [List.getElem?_map, here, Option.map_some] at same
    obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp same
    exact ⟨g₀, at₀, congrArg Prod.fst eq⟩
  obtain ⟨_, there1, flow1⟩ := back at1
  obtain ⟨_, there2, flow2⟩ := back at2
  exact (one first first there1 there2 (flow1.trans (flow.trans flow2.symm))).2

/-- A present sender has a class. -/
theorem sender_class {net : image.SimulationImage} {id slot : Nat} {input : RoleState Rows .host}
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (senders : Senders net ⟨id, .host, slot⟩ input) (now : OccursAt net slot input.privateState.rest) {i : Nat} {g : image.FlowGeneratorState}
    (at' : input.privateState.rest.state.generators.val[i]? = some g) : ∃ cls, scalar.image_flow_priority net g.flow = ok (.Ok cls) := by
  obtain ⟨s₀, g₀, at₀, there₀, _, fixed, _⟩ := senders.at now at'
  obtain ⟨f, found⟩ := flowed s₀ (List.mem_of_getElem? at₀) g₀ (List.mem_of_getElem? there₀)
  refine ⟨f.priority, ?_⟩
  rw [show g.flow = g₀.flow from (congrArg (·.1) fixed).symm]
  simp [scalar.image_flow_priority, SwitchArm.flow_read found, core.result.Result.Insts.CoreOpsTry.branch]

/-- **The pairs with selective records of the LP are in a good state.** A switch has none. No place belongs to a stage. -/
def Recovering (HPCC : Bool) (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, _⟩, st => let s := st.privateState.rest.state
    Recovers HPCC net (fun _ => True) s.generators.val s.roce_selective s.pfc
  | ⟨_, .switch, _⟩, _ => True

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host}
  {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host}
  {h : model.TransitionHandler}

/-- What a step leaves for its result. -/
def Recovered (HPCC : Bool) (net : image.SimulationImage) (k : HostArm.Kept) : Prop :=
  Recovers HPCC net (fun _ => True) k.state.generators.val k.state.roce_selective k.state.pfc

section
variable {HPCC : Bool} {net : image.SimulationImage} {k : HostArm.Kept}

theorem Recovered.put {k' : HostArm.Kept} {position : Usize} {g' : image.FlowGeneratorState}
    (gens : k'.state.generators = k.state.generators.set position g')
    (this : Recovers HPCC net (fun _ => True) (k.state.generators.val.set position.val g') k'.state.roce_selective k'.state.pfc) :
    Recovered HPCC net k' := by
  unfold Recovered
  rw [gens, alloc.vec.Vec.set_val_eq]
  exact this

/-- A step that changes no record and no set of the link. -/
theorem Recovered.moves (old : Recovered HPCC net k) (k' : HostArm.Kept) (path : Path Carry k.state.generators.val k'.state.generators.val)
    (records : k'.state.roce_selective = k.state.roce_selective)
    (sets : HPCC = false → ∀ l', k'.state.pfc = some l' → ∃ l, k.state.pfc = some l ∧ l'.pause_parked = l.pause_parked) : Recovered HPCC net k' :=
  Recovers.carry old path (fun _ => by rw [records]) (records ▸ old.receivers) sets

theorem Recovered.still (old : Recovered HPCC net k) (k' : HostArm.Kept) (gens : k'.state.generators = k.state.generators)
    (records : k'.state.roce_selective = k.state.roce_selective) (link : k'.state.pfc = k.state.pfc) : Recovered HPCC net k' :=
  old.moves k' (gens ▸ .refl _) records fun _ l' is => ⟨l', link ▸ is, rfl⟩

/-- A step of a sender without a record. -/
theorem Recovered.other (old : Recovered HPCC net k) (single : ∀ (i j : Nat) g g', k.state.generators.val[i]? = some g →
      k.state.generators.val[j]? = some g' → g.flow = g'.flow → i = j) (k' : HostArm.Kept) (position : Usize)
    (g g' : image.FlowGeneratorState) (at' : k.state.generators.val[position.val]? = some g)
    (gens : k'.state.generators = k.state.generators.set position g') (records : k'.state.roce_selective = k.state.roce_selective)
    (touch : HPCC = false → Touches k.state.pfc k'.state.pfc position fun _ _ _ _ => True)
    (bare : ∀ r', g'.kind = .Roce r' → recordFor k.state.roce_selective g'.flow = none) : Recovered HPCC net k' := by
  have := Recovers.one old (g' := g') at' single (sel' := k'.state.roce_selective) (fun _ _ => by rw [records]) (records ▸ old.receivers) touch
    fun r' s' kind look => by rw [records, bare r' kind] at look; cases look
  exact .put gens this

/-- A host that sends pays at most for the packet. -/
theorem Recovered.serves {write} (old : Recovered HPCC net input.privateState.rest)
    (call : Serves r.image (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Recovered HPCC net res.nextState.privateState.rest := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
  split at pick
  · obtain ⟨_, rfl⟩ := pick; exact old.still _ rfl rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
    refine old.moves _ (.refl _) rfl fun _ l' is => ?_
    obtain ⟨l, was, rfl⟩ := Option.map_eq_some_iff.mp (show Option.map _ p.rest.state.pfc = some l' from is)
    exact ⟨l, was, rfl⟩

/-- A timeout of a TCP sender. -/
theorem Recovered.expires {plan : Plan HostArm.Kept} (old : Recovered HPCC net input.privateState.rest)
    (does : TcpTimeout.Timeouts input a plan) : Recovered HPCC net plan.rest := by
  cases does with
  | stale => exact old.still _ rfl rfl rfl
  | due R =>
    refine old.moves _ ((Path.expired_loop (fun due => .none (expired_unpaired due)) _ _ R.expires).trans ?_) rfl fun _ l' is => ⟨l', is, rfl⟩
    have := Path.set (R := Carry) R.sender (.none (prepared_unpaired R.prepares))
    rw [← R.stores] at this
    exact this

end

/-- **What the shared handler of an arriving packet does to the pairs with selective records.** -/
theorem Recovered.replies {content : Sent} {carried : Carried} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} (flat : Unstaged r.net)
    (one : OneSender r.net) (separate : Edges.Separate r.net) (now : OccursAt r.net slot input.privateState.rest) (told : Told r.net content a)
    (senders : Senders r.net ⟨id, .host, slot⟩ input) (old : Recovered r.HPCC r.net input.privateState.rest) (does : hostReplies r.HPCC content carried .host input a plan timer) :
    Recovered r.HPCC r.net plan.rest := by
  have own' := now.occurs.image
  have alone := now.unstaged flat
  have good : ∀ {g : image.FlowGeneratorState}, g ∈ input.privateState.rest.state.generators.val →
      ∀ r, g.kind = .Roce r → Bare input.privateState.rest.state.roce_selective g.flow → Good g r :=
    fun mem _ kind bare => senders.good now mem kind bare
  have single := now.single one
  have counted := now.occurs.counted
  have still := old.still
  have moves := fun k' path records (link : k'.state.pfc = input.privateState.rest.state.pfc) =>
    old.moves k' path records fun _ l' is => ⟨l', link ▸ is, rfl⟩
  have other := old.other single
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact still _ rfl rfl rfl
  | dcqcn =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact still _ rfl rfl rfl
  | tcpData =>
    obtain ⟨_, _, _, _, _, _, _, takes, starts, rfl⟩ := does
    cases takes
    obtain ⟨rfl, _, rfl⟩ := unstaged_arrived (by exact alone) rfl starts
    exact still _ rfl rfl rfl
  | tcpAck =>
    obtain ⟨_, _, _, _, _, _, b', _, _, credits, ends, starts, rfl⟩ := does
    obtain rfl := unstaged_step (.inr (by exact alone)) ends
    have eq := unstaged_senders (by exact alone) starts
    cases credits with
    | rests hears _ =>
      refine moves _ (show Path Carry _ (alloc.vec.Vec.val (Board.senders _)) from ?_) rfl rfl
      rw [eq]
      exact Path.at hears.sender (.none (heard_unpaired hears.step))
    | sends hears _ _ _ prepares =>
      refine moves _ (show Path Carry _ (alloc.vec.Vec.val (Board.senders _)) from ?_) rfl rfl
      rw [eq]
      have mid : ∀ x, (input.privateState.rest.state.generators.set _ x).val[_]? = some x := fun x => by
        rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1
      exact (Path.at hears.sender (.none (heard_unpaired hears.step))).trans (Path.at (mid _) (.none (prepared_unpaired prepares)))
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does
    obtain ⟨rfl, _, rfl⟩ := unstaged_arrived (by exact alone) rfl starts
    exact still _ rfl rfl rfl
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, _, _, _, how, rfl, _⟩ := does
    rcases how with ⟨_, g, _, at', _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact moves _ (Path.at at' .tallied) rfl rfl
    · exact still _ rfl rfl rfl
  | cnp =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    refine moves _ (Path.at at' (.none (fixed_unpaired (feedback_cut step).1.1 fun r is => ?_))) rfl rfl
    obtain ⟨_, other⟩ := noticed step
    cases is.symm.trans other
  | roceFeedback =>
    obtain ⟨packet, header, nack, _, position, _, g, out, _, _, _, brought, spoken, index, found, at', class', step, rfl, starts, rfl, _⟩ := does
    obtain ⟨rfl, rfl⟩ := unstaged_follows (by exact alone) rfl starts
    have own := now.occurs.named index found at'
    have plain := told.cumulative separate brought (n := header.acknowledgment.val)
      (by rw [spoken]; cases nack <;> rfl) (by unfold edgeOf; rw [spoken]; cases nack <;> rfl)
    have bare := now.bare _ plain
    have ⟨r₀, _, _, _, _, kind, _, _, _, link, _⟩ := step
    have flow := ((good (List.mem_of_getElem? at') r₀ kind (own ▸ bare)).reacts kind step).2.2.1
    refine other _ position g out.generator at' rfl rfl (fun _ => respond_touches link) fun r' _ => ?_
    exact bare_record (flow.trans own ▸ bare)
  | selectiveData =>
    obtain ⟨packet, header, state, position, receiver, r', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, data, has, chosen, _, _, arrive, _, _, _,
      rfl, starts, rfl, _⟩ := does
    obtain ⟨rfl, _, rfl⟩ := unstaged_arrived (by exact alone) rfl starts
    refine Recovers.carry old (.refl _) (fun flow => ?_) (fun state' is q mem => ?_) fun _ l' is => ⟨l', is, rfl⟩
    · exact (recordFor_senders _).trans (by rw [← has])
    · cases Option.some.inj is
      rcases List.mem_or_eq_of_mem_set (by simpa using mem) with mem | rfl
      · exact old.receivers state has q mem
      · exact (arrive_received (old.receivers state has receiver (List.mem_of_getElem? chosen.2)) data arrive).2
  | selectiveFeedback =>
    obtain ⟨_, _, position, _, g, out, _, _, _, _, _, index, found, at', step, rfl, starts, rfl, _⟩ := does
    obtain ⟨rfl, rfl⟩ := unstaged_follows (by exact alone) rfl starts
    rw [own'] at step
    exact .put rfl (Recovers.feeds old at' single (now.occurs.named index found at') step)
  | hpccData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, starts, rfl, _⟩ := does.2
    obtain ⟨rfl, _, rfl⟩ := unstaged_arrived (by exact alone) rfl starts
    exact still _ rfl rfl rfl
  | hpccFeedback =>
    have on := does.1
    obtain ⟨_, _, _, _, position, _, g, out, _, _, _, _, _, _, index, found, at', step, rfl, starts, rfl, _⟩ := does.2
    obtain ⟨rfl, rfl⟩ := unstaged_follows (by exact alone) rfl starts
    obtain ⟨_, kept⟩ := step.keeps
    exact other _ position g out.generator at' rfl rfl (fun off => absurd (off.symm.trans on) (by simp)) fun r' is => by
      cases kept.after.symm.trans is
  | pause =>
    obtain ⟨_, header, link, change, sets, _, _, _, left, after, _, _, _, port, _, step, _, resumed, rfl, _⟩ := does
    unfold Resumed at resumed
    split at resumed
    · obtain ⟨_, class', positions, _, _, _, _, at', all, starts, _, is⟩ := resumed
      refine Recovers.revived old counted (awakens (fun _ _ => rfl) starts) fun off l' some' => ?_
      cases Option.some.inj some'
      obtain ⟨order, sets'⟩ := released_class (old.order off link port) at' is
      rw [← positions_all all] at sets'
      exact ⟨link, port, order, sets'⟩
    · obtain ⟨_, _, rfl, rfl, _⟩ := resumed
      exact old.moves _ (.refl _) rfl fun _ l' some' => by cases Option.some.inj some'; exact ⟨link, port, rfl⟩
  | credit =>
    obtain ⟨_, _, link, credit, link1, _, _, _, _, positions, left, after, _, _, _, _, port, refund, _, _, _, unparks, starts, rfl, _⟩ := does
    obtain ⟨_, parked⟩ : link1.paused_by_controller = link.paused_by_controller ∧ link1.pause_parked = link.pause_parked :=
      refund_sets refund
    refine Recovers.revived old counted (awakens (fun _ _ => rfl) starts) fun off l' some' => ?_
    cases Option.some.inj some'
    obtain ⟨_, order, moves⟩ := unparks.wakes (parked ▸ old.order off link port)
    refine ⟨link, port, order, fun c w' at' => ?_⟩
    obtain ⟨w, there, rel⟩ := moves c w' at'
    exact ⟨w, parked ▸ there, fun j _ => rel j⟩
  | notice =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, counts, starts, rfl, _⟩ := does
    obtain ⟨-, C, -, -⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) counts
    have eq := unstaged_senders (fun is => alone (Staged.planned (l := input.privateState.rest.state.stages.val) C.same (by exact is))) starts
    exact still _ eq rfl rfl

/-- **Each step of a host keeps its pairs with selective records in a good state.** -/
theorem Recovering.step (flat : Unstaged r.net) (one : OneSender r.net) (separate : Edges.Separate r.net)
    (now : OccursAt r.net slot input.privateState.rest) (told : a.kind = .RemoteArrival → Told r.net r.values.content a)
    (senders : Senders r.net ⟨id, .host, slot⟩ input)
    (flowed : ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf r.net g.flow = some f)
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Recovering r.HPCC r.net ⟨id, .host, slot⟩ input) : Recovering r.HPCC r.net ⟨id, .host, slot⟩ res.nextState := by
  have old : Recovered r.HPCC r.net input.privateState.rest := old
  change Recovered r.HPCC r.net res.nextState.privateState.rest
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have alone := now.unstaged flat
  have good : ∀ {g : image.FlowGeneratorState}, g ∈ input.privateState.rest.state.generators.val →
      ∀ r, g.kind = .Roce r → Bare input.privateState.rest.state.roce_selective g.flow → Good g r :=
    fun mem _ kind bare => senders.good now mem kind bare
  have single := now.single one
  have still := old.still
  have moves := fun k' path records (link : k'.state.pfc = input.privateState.rest.state.pfc) =>
    old.moves k' path records fun _ l' is => ⟨l', link ▸ is, rfl⟩
  have other := old.other single
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Recovered r.HPCC r.net res.nextState.privateState.rest := fun call =>
    old.serves (write := fun _ d => d) (by rw [writing_none rfl]; exact call)
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Recovered r.HPCC r.net res.nextState.privateState.rest := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩
    exact still _ rfl rfl rfl
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨_, _, b, _, does, planned⟩ := call.does
    rw [planned]
    cases does with
    | preloaded => exact still _ rfl rfl rfl
    | constant _ _ at' size step _ stored =>
      exact moves _ (stored ▸ .set at' (.none (constant_unpaired step))) rfl rfl
    | tcp _ _ at' first _ _ prepares _ stored =>
      exact moves _ (stored ▸ .set at' (.none (prepared_unpaired prepares))) rfl rfl
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · obtain ⟨_, position, i, g, out, _, index, found, at', step, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; exact still _ rfl rfl rfl
      | some new =>
        obtain ⟨_, rfl⟩ := how
        have own := now.occurs.named index found at'
        have counts := counted g (List.mem_of_getElem? at')
        rw [own'] at step
        have touch := (timeout_touches (active := True) own (good (List.mem_of_getElem? at')) step).any
        obtain ⟨fixed, _⟩ := any_spares step own counts
        rcases step with ⟨none', step⟩ | step | step | step
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kept, _⟩ := step
          have flow : new.generator.flow = _ := (congrArg Prod.fst fixed).trans own
          exact other _ position g new.generator at' rfl kept (fun _ => touch) fun r' _ => by rw [flow]; exact bare_record (plain_bare none')
        · exact .put rfl (Recovers.expires old at' single own counts step)
        · obtain ⟨_, kind, _, _, _, _, _, _, _, kept, _⟩ := step
          exact other _ position g new.generator at' rfl kept (fun _ => touch) fun r' is => by
            obtain ⟨_, _, is⟩ := fixed_pair fixed is; cases kind.symm.trans is
        · obtain ⟨_, kind, _, _, _, _, _, _, rfl⟩ := step
          exact other _ position g _ at' rfl rfl (fun _ => touch) fun r' is => by cases is
    · rw [call.result]
      exact old.expires call.does
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    exact Recovered.replies flat one separate now (told call.remote) senders old call.does
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨own, b, mark, does, rfl⟩ := call.does
    cases does with
    | pair _ _ does =>
      obtain ⟨found, position, g, _, _, g', _, _, _, _, finds, at', which, size, step, rfl⟩ := does
      have mem := List.mem_of_getElem? at'
      have own := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
      rw [own'] at step
      have touch := (tick_touches (active := True) trivial own (good mem) (counted g mem) which step).any
      obtain ⟨fixed, _⟩ := tick_keeps own which (counted g mem) step
      by_cases hpcc : ∃ q, g.kind = .Hpcc q
      · obtain ⟨q, kind⟩ := hpcc
        rw [transport_hpcc kind, tick_hpcc] at step
        obtain ⟨⟨_, _, _, _, _⟩, _, eq⟩ := bound step
        cases same eq
        exact other _ position g g' at' rfl rfl (fun _ => touch) fun r' is => by
          obtain ⟨_, _, is⟩ := fixed_pair fixed is; cases kind.symm.trans is
      by_cases swift : ∃ q, g.kind = .Swift q
      · obtain ⟨q, kind⟩ := swift
        rw [transport_swift kind, tick_swift] at step
        obtain ⟨⟨_, _, _, _, _, _⟩, _, eq⟩ := bound step
        cases same eq
        exact other _ position g g' at' rfl rfl (fun _ => touch) fun r' is => by
          obtain ⟨_, _, is⟩ := fixed_pair fixed is; cases kind.symm.trans is
      rw [transport_other hpcc swift] at step
      unfold scalar.host.pair.tick at step
      obtain ⟨record, _, borrow⟩ := looks_record which
      cases found with
      | none =>
        rw [ite_eq_left (by rfl)] at step
        obtain ⟨⟨_, _, _, _, _, _⟩, _, eq⟩ := bound step
        cases same eq
        have flow : g'.flow = _ := (congrArg Prod.fst fixed).trans own
        exact other _ position g g' at' rfl rfl (fun _ => touch) fun r' _ => by rw [flow]; exact record
      | some s =>
        rw [ite_eq_right (by simp [protocolOf, scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N]), ite_eq_left (by rfl)] at step
        obtain ⟨cls, class'⟩ := sender_class flowed senders now at'
        by_cases pair : ∃ r, g.kind = .Roce r
        · obtain ⟨_, kind⟩ := pair
          exact .put rfl (Recovers.ticks old at' single (own ▸ class') own kind fixed trivial borrow step)
        · obtain ⟨_, _, _, _, _, kind, _⟩ := DispatchProof.PairTick.selective_repeat_keeps step
          exact absurd ⟨_, kind⟩ pair
    | source _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
      exact moves _ (Path.at at' (.none (fixed_unpaired step.stepped.choose_spec.2.fixed fun r is => sourceless is step))) rfl rfl
    | compute _ _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ends, _⟩ := does
      obtain ⟨s, _, is, _⟩ := ends.computes
      exact absurd ⟨s, joined_mem is⟩ alone
    | message _ _ _ does =>
      obtain ⟨_, _, _, g', _, _, _, _, _, _, _, _, _, _, at', ends, counts, _, starts, rfl, _⟩ := does
      obtain ⟨-, C, -, -⟩ := locally_completed (fixed := plannedOf) (fun _ _ => rfl) counts
      have eq := unstaged_senders (fun is => alone (Staged.planned (l := input.privateState.rest.state.stages.val) C.same (by exact is))) starts
      refine moves _ (show Path Carry _ (alloc.vec.Vec.val (Board.senders _)) from ?_) rfl rfl
      rw [eq]
      exact Path.at at' (.none (notified_unpaired ends))
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

/-- **The pairs with selective records of each host are in a good state at the start.** -/
theorem Recovering.start {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    (p : Start.Passed r.net via) (checked : Start.Bound r.net) (recovery : Recovery r.net) (flat : Unstaged r.net) {HPCC : Bool}
    {B : model.TransitionHandler → Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts r.net mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ n ∈ r.image.nodes, Recovering HPCC r.net n (before.localState n) := by
  rintro ⟨id, role, slot⟩ mem
  cases role with
  | switch => trivial
  | host =>
    obtain ⟨h, host, state, _⟩ := host_at run.began mem
    obtain ⟨s₀, first⟩ : ∃ s₀, r.net.host_states.val[slot]? = some s₀ :=
      ⟨_, List.getElem?_eq_getElem (List.Forall₂.length_eq start.hosts ▸ (List.getElem?_eq_some_iff.mp host).1)⟩
    have copy := (List.forall₂_iff_get.mp start.hosts).2 slot
      (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
    have inH := List.mem_of_getElem? first
    have runs : (fun i => PfcControl.Host.activeAt s₀.stages.deref i = true) = fun _ => True := by
      funext i
      unfold PfcControl.Host.activeAt
      cases is : (s₀.stages.deref.val[i]?).join with
      | none => simp
      | some s => exact absurd ⟨s, joined_mem (by simpa [alloc.vec.Vec.deref] using is)⟩ (flat s₀ inH)
    have good := recovery.started (HPCC := HPCC) p checked inH
    rw [runs] at good
    change Recovers HPCC r.net (fun _ => True) (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators.val
      (before.localState ⟨id, .host, slot⟩).privateState.rest.state.roce_selective (before.localState ⟨id, .host, slot⟩).privateState.rest.state.pfc
    rw [state, copy.1]
    refine good.carry (.refl _) (fun _ => rfl) good.receivers fun _ l' is => ?_
    rcases link : s₀.pfc with _ | ⟨_, _, _ | (_ | _ | _)⟩ <;> rw [link] at is <;> cases is <;> exact ⟨_, rfl, rfl⟩

/-- **The pairs with selective records of each host are in a good state in every state of a run.** -/
theorem recovering {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (recovery : Recovery im) (separate : Edges.Separate im)
    (flat : Unstaged im) (own : r.net = im) (stop : r.image.stopTimeNs = im.stop_time_ns.val) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Recovering r.HPCC im f.node f.input := by
  have senders := senders_sound p checked flat own stop start run
  subst own
  refine (run.loop.always (Recovering r.HPCC r.net) (Recovering.start p checked recovery flat start run) ?_).1
  intro f mem old
  have senders := senders f mem
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent called pending eq senders
  subst parent eq
  cases role with
  | switch => trivial
  | host =>
    exact Recovering.step flat p.single separate (occurs sync member)
      (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) senders (Start.Passed.flow_of p) called old

end

end DispatchProof.OnSpec
