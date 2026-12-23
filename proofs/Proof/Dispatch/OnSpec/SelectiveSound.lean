import Proof.Dispatch.OnSpec.Recovering
import Proof.Dispatch.OnSpec.SelectiveReceiver

/-! # The steps of the pairs with selective records

`Recovers` is the good state of the pairs with selective records of one host. The checks of the validator give it at the start (`Recovery`),
and here is what the calls of a host do to it. `Keeps'` and `LinkSide.step` use this for each step of a run: the first for the
senders, the second for the sets of the link. -/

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
  obtain ⟨_, _, _, reacted, _, _, moves⟩ := spec.2 0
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
  obtain ⟨_, _, _, reacted, _, _, moves⟩ := spec.2 0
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

/-- **The pairs with selective records of the LP are in a good state.** A switch has none. With `HPCC` true this says nothing of the sets of
    the link. -/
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

/-- A timeout of a TCP sender. -/
theorem Recovered.expires {plan : Plan HostArm.Kept} (old : Recovered HPCC net input.privateState.rest)
    (does : TcpTimeout.Timeouts input a plan) : Recovered HPCC net plan.rest := by
  cases does with
  | stale => exact old.still _ rfl rfl rfl
  | due R =>
    refine old.moves _ ((Path.expired_loop (fun due => .none (expired_apart due).1) _ _ R.expires).trans ?_) rfl fun _ l' is => ⟨l', is, rfl⟩
    have := Path.set (R := Carry) R.sender (.none (prepared_apart R.prepares).1)
    rw [← R.stores] at this
    exact this

end

end

end DispatchProof.OnSpec
