import Proof.Dispatch.TimeoutRoute
import Proof.Dispatch.PairTurn
import Proof.Dispatch.TickFits
import Proof.Dispatch.StageTurn
import Proof.Dispatch.StageAnswer
import Proof.Dispatch.CompletionArm

/-! # The pacing timers of a host

`dispatch_host_pacing_timer` reads the packet of the timer. A RoCE token is the tick of a
queue pair, for Go-back-N, selective repeat or HPCC. A data packet is the tick of the rate or
DCQCN source that owns its flow, or the end of a compute interval. A stage message is at the
end of its lead. `Paces` is the plan of these ticks, and `pacing_arm` is the arm of
`HostPacingTimer`, in runs without Swift. In a run with HPCC the token of a
pair can also be one of HPCC, and no host has selective records. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children

variable {sentBits : SentBits}

/-- **One tick of a host.** `timed` is what the run fixes for a packet that a timer
    carries for later. Each case names the shipped step. -/
inductive Paced (HPCC : Bool) (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) (st : Source) (a : Raw) :
    Option RustTime.image.PacketDescriptor → Born → Option stage_index.HostStageSlot → Prop
  /-- The token of a queue pair. -/
  | pair {flow b} (token : ¬Deferred (image.packetIdentity a.payload.val).kind)
      (named : flow.val = (image.packetIdentity a.payload.val).flow)
      (does : PairTicks HPCC flow st.privateState.rest (idle st) a b) : Paced HPCC image timed st a none b none
  /-- The next packet of a rate or DCQCN source. -/
  | source {u own b} (carries : Deferred (image.packetIdentity a.payload.val).kind) (known : timed a.payload.val = some u)
      (data : u.2.kind = .Data) (does : SourceTicks u.2 st.privateState.rest (idle st) a own b) : Paced HPCC image timed st a own b none
  /-- The flow has no sender here. -/
  | alone {u} (carries : Deferred (image.packetIdentity a.payload.val).kind) (known : timed a.payload.val = some u)
      (data : u.2.kind = .Data) (none' : st.privateState.rest.owned u.2.flow none) :
      Paced HPCC image timed st a none ⟨st.privateState.rest.state, st.privateState.rest.segments, [], [], []⟩ none
  /-- The end of a compute interval. -/
  | compute {u b mark position} (carries : Deferred (image.packetIdentity a.payload.val).kind)
      (known : timed a.payload.val = some u) (data : u.2.kind = .Data)
      (mine : st.privateState.rest.owned u.2.flow (some (.Compute, position)))
      (does : StageTicks false u.2.flow st.privateState.rest (portIn st) a b mark) : Paced HPCC image timed st a none b mark
  /-- The end of the lead of a stage message. -/
  | message {u b mark} (carries : Deferred (image.packetIdentity a.payload.val).kind)
      (known : timed a.payload.val = some u) (notice : u.2.kind = .StageNotify)
      (does : StageTicks true u.2.flow st.privateState.rest (portIn st) a b mark) : Paced HPCC image timed st a none b mark

/-- A source's tick is no compute interval. -/
theorem SourceTicks.steady {d : RustTime.image.PacketDescriptor} {k : Kept} {free : Bool} {a : Raw}
    {own : Option RustTime.image.PacketDescriptor} {b : Born} (one : SourceTicks d k free a own b) :
    ∃ source position, source ≠ .Compute ∧ k.owned d.flow (some (source, position)) := by
  obtain ⟨source, position, _, _, _, _, _, owner, _, steps, _⟩ := one
  exact ⟨source, position, by rintro rfl; exact steps.elim, owner⟩

theorem Paced.once {HPCC : Bool} {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {st : Source} {a : Raw}
    {own own' : Option RustTime.image.PacketDescriptor} {b b' : Born} {mark mark' : Option stage_index.HostStageSlot}
    (one : Paced HPCC image timed st a own b mark) (two : Paced HPCC image timed st a own' b' mark') : own = own' ∧ b = b' ∧ mark = mark' := by
  cases one with
  | pair token named does =>
    cases two with
    | pair _ named' does' =>
      obtain rfl := UScalar.eq_of_val_eq (named.trans named'.symm)
      exact ⟨rfl, does.once does', rfl⟩
    | source carries => exact absurd carries token
    | alone carries => exact absurd carries token
    | compute carries => exact absurd carries token
    | message carries => exact absurd carries token
  | source carries known data does =>
    cases two with
    | pair token => exact absurd carries token
    | source _ known' _ does' => cases known.symm.trans known'; obtain ⟨rfl, rfl⟩ := does.once does'; exact ⟨rfl, rfl, rfl⟩
    | alone _ known' _ none' =>
      cases known.symm.trans known'
      obtain ⟨_, _, _, owner⟩ := does.steady
      cases Kept.owned_once owner none'
    | compute _ known' _ mine =>
      cases known.symm.trans known'
      obtain ⟨_, _, no, owner⟩ := does.steady
      cases Kept.owned_once owner mine; exact absurd rfl no
    | message _ known' notice => cases known.symm.trans known'; cases data.symm.trans notice
  | alone carries known data none' =>
    cases two with
    | pair token => exact absurd carries token
    | source _ known' _ does =>
      cases known.symm.trans known'
      obtain ⟨_, _, _, owner⟩ := does.steady
      cases Kept.owned_once owner none'
    | alone => exact ⟨rfl, rfl, rfl⟩
    | compute _ known' _ mine => cases known.symm.trans known'; cases Kept.owned_once mine none'
    | message _ known' notice => cases known.symm.trans known'; cases data.symm.trans notice
  | compute carries known data mine does =>
    cases two with
    | pair token => exact absurd carries token
    | source _ known' _ does' =>
      cases known.symm.trans known'
      obtain ⟨_, _, no, owner⟩ := does'.steady
      cases Kept.owned_once owner mine; exact absurd rfl no
    | alone _ known' _ none' => cases known.symm.trans known'; cases Kept.owned_once mine none'
    | compute _ known' _ _ does' => cases known.symm.trans known'; exact ⟨rfl, does.once does'⟩
    | message _ known' notice => cases known.symm.trans known'; cases data.symm.trans notice
  | message carries known notice does =>
    cases two with
    | pair token => exact absurd carries token
    | source _ known' data => cases known.symm.trans known'; cases data.symm.trans notice
    | alone _ known' data => cases known.symm.trans known'; cases data.symm.trans notice
    | compute _ known' data => cases known.symm.trans known'; cases data.symm.trans notice
    | message _ known' _ does' => cases known.symm.trans known'; exact ⟨rfl, does.once does'⟩

/-- **The plan of the pacing timers.** -/
def Paces (HPCC : Bool) (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) : Plans (Role Kept)
  | .switch, _, _, _ => False
  | .host, st, a, plan => ∃ own b mark, Paced HPCC image timed st a own b mark ∧ plan = takes st a own b mark

theorem Paces.once {HPCC : Bool} {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {k : NodeKind}
    {st : RoleState (family (Role Kept)) k} {a : Raw} {plan plan' : Plan (Role Kept k)}
    (one : Paces HPCC image timed k st a plan) (two : Paces HPCC image timed k st a plan') : plan = plan' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨own, b, mark, does, rfl⟩ := one
    obtain ⟨own', b', mark', does', rfl⟩ := two
    obtain ⟨rfl, rfl, rfl⟩ := does.once does'
    rfl

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The host of a node, as `TransitionState::host_state` reads it. -/
private theorem host_read {x : Rust} {node : RustTime.image.NodeDescriptor} {t : scalar.HostTables} {h : RustTime.image.HostState}
    {r : core.result.Result RustTime.image.HostState scalar.ExecutionError}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (stateAt : t.states.val[node.state_slot.val]? = some h)
    (run : scalar.TransitionState.host_state x node = ok r) : r = .Ok h := by
  unfold scalar.TransitionState.host_state at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, scalar.HostStore.state, table] at run
  obtain ⟨o, read, run⟩ := bound run
  have eq : o = some h := by
    have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
    simp only [core.slice.Slice.get, core.slice.index.Usize.get] at read
    rw [← same read, ← stateAt, ← at']
    simp
  subst eq
  exact (same run).symm

/-- What the shipped dispatcher runs for the owner of a data packet's flow. -/
def OwnerRuns (SPRAY : Bool) (z y : Rust) (node : RustTime.image.NodeDescriptor) (a : Raw) (d : RustTime.image.PacketDescriptor)
    (before out : Children) : Option (scalar.TickSource × Usize) → Prop
  | none => y = z ∧ out = before
  | some (.Compute, _) => scalar.host.TransitionState.host_compute_timer SPRAY z node a d.flow before = ok (.Ok (), y, out)
  | some (.Dcqcn, position) =>
    scalar.host.TransitionState.host_dcqcn_pacing_timer SPRAY z node a d position before = ok (.Ok (), y, out)
  | some (.Rate, position) =>
    scalar.host.TransitionState.host_rate_pacing_timer SPRAY z node a d position before = ok (.Ok (), y, out)

/-- What the shipped dispatcher runs for the token of a queue pair: the handler of HPCC, or the one that the
    selective records of the host choose. -/
def PairRuns (HPCC SPRAY : Bool) (h : RustTime.image.HostState) (x y : Rust) (node : RustTime.image.NodeDescriptor) (a : Raw)
    (d : RustTime.image.PacketDescriptor) (before out : Children) : Prop :=
  ∃ found PAIR S, scalar.selective.find_sender h.roce_selective d.flow = ok found ∧
    (S = SPRAY ∨ S = false ∧ found = none ∧ PAIR = protocolOf false) ∧
    (PAIR = hpccPair ∨ PAIR = protocolOf found.isSome) ∧
    scalar.host.pair.TransitionState.host_pair_timer PAIR HPCC S x node a d before = ok (.Ok (), y, out)

/-- **The shipped dispatcher**: the packet of the timer chooses the handler. -/
theorem paced {HPCC SPRAY : Bool} {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {before out : Children} {t : scalar.HostTables}
    {h : RustTime.image.HostState} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    (real : Real (hostStorage sentBits) x) (table : tableOf x.hosts = some t) (stateAt : t.states.val[node.state_slot.val]? = some h)
    (stored : packets x a.payload.val = some e)
    (flagged : x.has_selective_roce = false → ∀ s ∈ states x.hosts, s.roce_selective = none)
    (apart : HPCC = true → x.has_selective_roce = false) (single : HPCC = true → SPRAY = false)
    (run : scalar.host.TransitionState.dispatch_host_pacing_timer HPCC SPRAY x node a before = ok (.Ok (), y, out)) :
    (Token HPCC e.descriptor.kind → PairRuns HPCC SPRAY h x y node a e.descriptor before out) ∧
    (e.descriptor.kind = .Data → ∃ found z, scalar.TransitionState.tick_owner x node e.descriptor.flow = ok (.Ok found, z) ∧
      OwnerRuns SPRAY z y node a e.descriptor before out found) ∧
    (e.descriptor.kind = .StageNotify → StageHandler SPRAY true x node a e.descriptor.flow before y out) := by
  have flat : ∀ {SELECTIVE : Bool}, (SELECTIVE = true → HPCC = false) → (SELECTIVE = false → ∀ s ∈ states x.hosts, s.roce_selective = none) →
      scalar.host.TransitionState.host_pacing_timer HPCC SPRAY SELECTIVE x node a before = ok (.Ok (), y, out) →
      (Token HPCC e.descriptor.kind → PairRuns HPCC SPRAY h x y node a e.descriptor before out) ∧
      (e.descriptor.kind = .Data → ∃ found z, scalar.TransitionState.tick_owner x node e.descriptor.flow = ok (.Ok found, z) ∧
      OwnerRuns SPRAY z y node a e.descriptor before out found) ∧
      (e.descriptor.kind = .StageNotify → StageHandler SPRAY true x node a e.descriptor.flow before y out) := by
    intro SELECTIVE alone flagged run
    unfold scalar.host.TransitionState.host_pacing_timer at run
    obtain ⟨r, read, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok d =>
    have at' : d = e.descriptor := by
      unfold scalar.TransitionState.packet at read
      obtain ⟨e', stored', eq⟩ := packet_read real.store read
      rw [← eq, Option.some.inj (stored'.symm.trans stored)]
    subst at'
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    refine ⟨fun token => ?_, fun kind => ?_, fun kind => ?_⟩
    · rcases token with kind | ⟨rfl, kind⟩
      swap
      · -- An HPCC token.
        have off : SELECTIVE = false := by cases SELECTIVE with
          | false => rfl
          | true => cases alone rfl
        subst off
        have none' := flagged rfl h (List.mem_of_getElem? (by rw [table]; exact stateAt))
        refine ⟨none, hpccPair, false, by rw [none']; rfl, .inl (single rfl).symm, .inl rfl, ?_⟩
        simp only [kind, bind_ok, Bool.false_eq_true, ite_false, ite_true, uncurry,
          scalar.host.TransitionState.host_hpcc_pacing_timer] at run
        rw [← kind] at run
        exact run
      simp only [kind, bind_ok] at run
      cases SELECTIVE with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        have none' := flagged rfl h (List.mem_of_getElem? (by rw [table]; exact stateAt))
        refine ⟨none, _, false, by rw [none']; rfl, .inr ⟨rfl, rfl, rfl⟩, .inr rfl, ?_⟩
        rw [← kind] at run
        dsimp only [uncurry] at run
        simp only [ite_true, scalar.host.TransitionState.host_roce_pacing_timer] at run
        rw [show protocolOf _ = 0#u8 from by simp [protocolOf, scalar.host.pair.GO_BACK_N]]
        exact run
      | true =>
        obtain rfl := alone rfl
        simp only [ite_true] at run
        rw [← kind] at run
        dsimp only [uncurry] at run
        simp only [ite_true] at run
        unfold scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective at run
        obtain ⟨r, look, run⟩ := bound run
        unfold scalar.host.TransitionState.has_selective_sender at look
        obtain ⟨s, read', look⟩ := bound look
        obtain rfl := host_read real.whole table stateAt read'
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at look
        obtain ⟨found, search, eq⟩ := bound look
        cases same eq
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        cases found with
        | none =>
          refine ⟨none, _, false, search, .inr ⟨rfl, rfl, rfl⟩, .inr rfl, ?_⟩
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false,
            scalar.host.TransitionState.host_roce_pacing_timer] at run
          rw [show protocolOf _ = 0#u8 from by simp [protocolOf, scalar.host.pair.GO_BACK_N]]
          exact run
        | some s =>
          refine ⟨some s, _, SPRAY, search, .inl rfl, .inr rfl, ?_⟩
          simp only [core.option.Option.is_some, Option.isSome_some, ite_true,
            scalar.host.TransitionState.host_roce_selective_pacing_timer] at run
          rw [show protocolOf _ = 1#u8 from by simp [protocolOf, scalar.host.pair.SELECTIVE]]
          exact run
    · cases HPCC <;> simp only [kind, bind_ok, Bool.false_eq_true, ite_false, ite_true, uncurry] at run
      all_goals
        obtain ⟨⟨r1, z⟩, own, run⟩ := bound run
        cases r1 with
        | Err e => simp at run
        | Ok found =>
        refine ⟨found, z, own, ?_⟩
        rw [← kind] at run
        dsimp only [uncurry] at run
        simp only [bind_ok] at run
        rcases found with _ | ⟨source, position⟩
        · cases same run; exact ⟨rfl, rfl⟩
        · cases source <;> exact run
    · cases HPCC <;> simp only [kind, bind_ok, Bool.false_eq_true, ite_false, ite_true, uncurry] at run
      all_goals exact run
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer at run
  split at run
  · rename_i on
    have off : HPCC = false := by cases HPCC with
      | false => rfl
      | true => rw [apart rfl] at on; cases on
    subst off
    exact flat (SELECTIVE := true) (fun _ => rfl) (fun off => by cases off) run
  · rename_i off
    exact flat (by simp) (fun _ => flagged (by simpa using off)) run

/-- A fact about the senders of each host, at one host. -/
private theorem at_slot {P} {x : Rust} (each : Each P x) {slot : Nat} {s : RustTime.image.HostState}
    (host : (states x.hosts)[slot]? = some s) : P s.generators.val
      ⟨s.roce_selective, (indices x.hosts)[slot]?.map fun i => i.index.generators_by_flow, receiversOf s, s.stages.val,
        (indices x.hosts)[slot]?.map fun i => i.index.stage_views,
        (indices x.hosts)[slot]?.map fun i => i.index.receivers_by_flow, s.next_payload_seq.val⟩ :=
  each.at' (slot := slot) (by unfold senders; rw [List.getElem?_map, host]; rfl)
    (by unfold others; rw [List.getElem?_mapIdx, host]; rfl)

/-- **Who runs a compute stage**, as the validator checks it in the image: a constant source. -/
structure Staffed (net : RustTime.image.SimulationImage) : Prop where
  constant : ∀ h ∈ net.host_states.val, ∀ {p : Nat} {g : RustTime.image.FlowGeneratorState} {r w}, h.generators.val[p]? = some g →
    h.stages.val[p]? = some (some r) → r.role = .Compute w → ∃ c, g.kind = .Constant c

/-- The host `slot` of a reached state is the host `slot` of the image, with the same fixed parts. -/
theorem Still.host_at {net : RustTime.image.SimulationImage} {x : Rust} (still : Still net x) {slot : Nat}
    {h : RustTime.image.HostState} (at' : (states x.hosts)[slot]? = some h) :
    ∃ h0, net.host_states.val[slot]? = some h0 ∧ h0.generators.val.map fixedOf = h.generators.val.map fixedOf ∧
      HostArm.planned h0.stages.val = HostArm.planned h.stages.val := by
  have gens := congrArg (·[slot]?) still.fixed
  have stages := congrArg (·[slot]?) still.planned
  simp only [senders, others, List.getElem?_map, List.getElem?_mapIdx, at', Option.map_some] at gens stages
  cases first : net.host_states.val[slot]? with
  | none => rw [first] at gens; cases gens
  | some h0 =>
  rw [first] at gens stages
  exact ⟨h0, rfl, (Option.some.inj gens).symm, (Option.some.inj stages).symm⟩

/-- A stage of a reached state and its sender are at the same place in the image, with the same fixed parts. -/
theorem Still.staged {net : RustTime.image.SimulationImage} {x : Rust} (still : Still net x) {h : RustTime.image.HostState}
    (host : h ∈ states x.hosts) {p : Nat} {g : RustTime.image.FlowGeneratorState} {r : RustTime.image.CollectiveStage}
    (sender : h.generators.val[p]? = some g) (stage : h.stages.val[p]? = some (some r)) :
    ∃ h0 ∈ net.host_states.val, ∃ g0 r0, h0.generators.val[p]? = some g0 ∧ h0.stages.val[p]? = some (some r0) ∧
      fixedOf g0 = fixedOf g ∧ plannedOf r0 = plannedOf r := by
  obtain ⟨slot, at'⟩ := List.mem_iff_getElem?.mp host
  obtain ⟨h0, first, gens, stages⟩ := still.host_at at'
  have gens := congrArg (·[p]?) gens
  have stages := congrArg (·[p]?) stages
  simp only [HostArm.planned, List.getElem?_map, sender, stage, Option.map_some] at gens stages
  obtain ⟨g0, there, one⟩ := Option.map_eq_some_iff.mp gens
  obtain ⟨o, there', two⟩ := Option.map_eq_some_iff.mp stages
  obtain ⟨r0, rfl, two⟩ := Option.map_eq_some_iff.mp two
  exact ⟨h0, List.mem_of_getElem? first, g0, r0, there, there', one, Option.some.inj two⟩

/-- No call changes the kind of a sender or the role of a stage. -/
theorem Staffed.constant_here {net : RustTime.image.SimulationImage} {x : Rust} (staffed : Staffed net) (still : Still net x)
    {h : RustTime.image.HostState} (host : h ∈ states x.hosts) {p : Nat} {g : RustTime.image.FlowGeneratorState}
    {r : RustTime.image.CollectiveStage} {w} (sender : h.generators.val[p]? = some g) (stage : h.stages.val[p]? = some (some r))
    (role : r.role = .Compute w) : ∃ c, g.kind = .Constant c := by
  obtain ⟨h0, first, g0, r0, at', stage', fixed, same'⟩ := still.staged host sender stage
  obtain ⟨c, kind⟩ := staffed.constant h0 first at' stage' ((congrArg (·.role) same').trans role)
  have fixed := congrArg Prod.snd fixed
  simp only [fixedOf, kind] at fixed
  split at fixed <;> first | cases fixed | exact ⟨_, ‹_›⟩

/-- **The way of a stage message** `p` from the host `m`: its target is another LP of its course, over a
    channel of its own with this delay. -/
structure MessageWay (image : SimulationImage (family (Role Kept))) (course : Course) (m : NodeDescriptor) (p target delay : Nat) :
    Prop where
  away : target ≠ m.id
  peer : ∃ m' ∈ image.nodes, target = m'.id
  course : target ∈ course p
  channel : ∃ c ∈ image.channels, c.source = m.id ∧ c.target = target ∧ c.eventKind = .remoteArrival ∧
    c.lane = .stageNotify ∧ c.minDelayNs = delay

/-- **The ways of the stage messages of an image.** A constant source keeps the time that its message takes. -/
def Ways (image : SimulationImage (family (Role Kept))) (course : Course) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ m ∈ image.nodes, m.kind = .host → ∀ h, net.host_states.val[m.stateSlot]? = some h → ∀ g ∈ h.generators.val, ∀ c,
    g.kind = .Constant c → ∀ p, (image.packetIdentity p).kind = .stageNotify → (image.packetIdentity p).flow = g.flow.val →
      ∀ f, flowOf net g.flow = some f → MessageWay image course m p f.target.val c.first_departure_ns.val

/-- No call changes this time, so the ways hold in a reached state. -/
theorem Ways.here {image : SimulationImage (family (Role Kept))} {course : Course} {net : RustTime.image.SimulationImage}
    {x : Rust} (ways : Ways image course net) (still : Still net x) {m : NodeDescriptor} (mem : m ∈ image.nodes)
    (host : m.kind = .host) {h : RustTime.image.HostState} (at' : (states x.hosts)[m.stateSlot]? = some h)
    {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) {c} (constant : g.kind = .Constant c) {p : Nat}
    (kind : (image.packetIdentity p).kind = .stageNotify) (flow : (image.packetIdentity p).flow = g.flow.val)
    {f} (found : flowOf net g.flow = some f) : MessageWay image course m p f.target.val c.first_departure_ns.val := by
  obtain ⟨h0, first, gens, _⟩ := still.host_at at'
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := gens ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  have same : g0.flow = g.flow := congrArg Prod.fst eq
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, constant] at eq
  split at eq <;> try cases eq
  rename_i c0 kind0
  rw [← (Transport.constant.inj eq).2]
  exact ways m mem host h0 first g0 there c0 kind0 p kind (same ▸ flow) f (same ▸ found)

/-- **The arm of `HostPacingTimer`** in runs without Swift, with and without spraying, on the shipped
    dispatcher: Go-back-N, selective repeat, HPCC, rate and DCQCN, compute intervals and the leads of
    stage messages, in any mix. About the image it takes that the timer of a
    queue pair carries its token (`steady`), who runs the stages (`staffed`), and the ways of the
    stage messages (`ways`). With spraying it also takes the choices of the image (`charted`), and that a
    Go-back-N sender has no sprayed flow (`recovers`). No run has HPCC and spraying (`separate`).
    About the states it takes that a pending token is stored (`tokens`),
    that a host has one sender for a flow (`alone`), and that a packet starts at the host with the
    flow's sender (`starts`). -/
theorem spray_pacing_arm {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (routes : Routes d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer HPCC SPRAY))
    (unmixed : HPCC = true → net.host_states.val.any (·.roce_selective.isSome) = false)
    (tabled : ∀ {x s}, reached x s → ∃ t, tableOf x.hosts = some t)
    (tokens : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending → a.kind = .PacingTimer →
      (image.packetIdentity a.payload.val).kind = .rocePacingTimer →
      ∃ e, packets x a.payload.val = some e ∧ Token HPCC e.descriptor.kind)
    (alone : ∀ {x s} {slot p q : Nat} {h : RustTime.image.HostState} {g g' : RustTime.image.FlowGeneratorState}, reached x s →
      (states x.hosts)[slot]? = some h → h.generators.val[p]? = some g → h.generators.val[q]? = some g' →
      g.flow = g'.flow → p = q)
    (separate : HPCC = true → SPRAY = false) (recovers : SPRAY = true → Recovers net)
    (moded : SPRAY = true → net.spray.isSome = true)
    (charted : SPRAY = true → ∀ plan, net.spray = some plan → Charted plan)
    (steady : Tokens image net)
    (staffed : Staffed net)
    (ways : Ways image course net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (lone : OneSender net) (timers : EmptyTimers net) (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostPacingTimer
      (Queues image (Paces HPCC image fix.timed)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image (Paces HPCC image fix.timed)) fix.marks .HostPacingTimer := by
  refine turn_arm (SPRAY := SPRAY) owned ids oracle distinct listed nodes lone starts ?_ filled sized run buf held rest'
  intro x y s n a old out h there called kindA real owner stateAt older apart news unissued
  obtain ⟨blank, empty, ran⟩ := routes called.ran
  obtain ⟨t, table⟩ := tabled there
  have still := run.still there
  obtain ⟨e, stored, token⟩ : ∃ e, packets x a.payload.val = some e ∧ (Token HPCC e.descriptor.kind ∨
      e.descriptor.kind = .Data ∨ e.descriptor.kind = .StageNotify) := by
    have ticks : (project fix.marks a).kind = .pacingTimer := congrArg EventProof.kind kindA
    rcases (run.begins there _ called.least.1).timer ticks with token | later
    · obtain ⟨e, stored, kind⟩ := tokens there called.least.1 kindA token
      exact ⟨e, stored, .inl kind⟩
    · obtain ⟨u, now, _, kind⟩ := run.carried there _ called.least.1 ⟨ticks, later⟩
      obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
      split at is <;> cases is
      exact ⟨e, stored, .inr kind⟩
  have stateT : t.states.val[n.state_slot.val]? = some h := by rw [table] at stateAt; exact stateAt
  have low : a.target.val < x.image.nodes.val.length := by
    rw [still.image, nodes, ← owner]; exact small _ called.node
  have named : image.packetIdentity a.payload.val =
      ⟨a.payload.val, e.descriptor.flow.val, e.descriptor.size_bytes.val, kindOf e.descriptor.kind⟩ :=
    listed.packet (t := factsOf e.descriptor) (run.known there a.payload.val _ (by simp [reads, stored]))
  have counted := at_slot still.counted stateAt
  have steers : Steers SPRAY x := ⟨still.choosing, fun on => still.sprays.trans (moded on), fun on plan is => charted on plan (still.image ▸ is)⟩
  obtain ⟨roce, data, notice⟩ := paced real table stateT stored still.plain (fun on => still.flag.trans (unmixed on)) separate ran
  have search : ∀ {i : stage_index.HostStageSlot} {position : Usize} {g}, (indices x.hosts)[n.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index e.descriptor.flow = ok (some position, i.index) →
      h.generators.val[position.val]? = some g → g.flow = e.descriptor.flow := fun index first at' =>
    at_slot still.finds stateAt (by rw [index]; rfl) (first_position_of first) at'
  have carried : Deferred (kindOf e.descriptor.kind) → ∃ u, fix.timed a.payload.val = some u ∧ u.2 = e.descriptor := by
    intro deferred
    have due : Books image (project fix.marks a) := by
      change Books image (EventProof.wire a (fix.marks a))
      rw [run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])]
      exact ⟨by simp [EventProof.wire, kindA, EventProof.kind], by
        change Deferred (image.packetIdentity a.payload.val).kind; rw [named]; exact deferred⟩
    obtain ⟨u, now, known, _⟩ := run.carries there _ called.least.1 due
    refine ⟨u, known, ?_⟩
    obtain ⟨e', stored', is⟩ := Option.bind_eq_some_iff.mp now
    obtain rfl := Option.some.inj (stored'.symm.trans stored)
    split at is <;> cases is
    rfl
  have single := OneSender.single lone
  -- The two ticks of a stage.
  have staged : ∀ message, (message = true → e.descriptor.kind = .StageNotify) → Deferred (kindOf e.descriptor.kind) →
      StageHandler SPRAY message x n a e.descriptor.flow blank y out →
      ∃ h' b mark, (∀ p ∈ b.ids, ∀ e, packets y p = some e → Edges.Fits net (factsOf e.descriptor)) ∧ Turn SPRAY x y n.state_slot.val a h h' none b blank out mark
          (fun p => (image.packetIdentity p).kind = .rocePacingTimer) (TickLeaves image course a) ∧
        StageTicks message e.descriptor.flow (rowOf sentBits x n.state_slot.val h).rest (portIn (hostOf sentBits x n.state_slot.val h)) a b mark ∧
        Renewed (rowOf sentBits x n.state_slot.val h).rest (takes (hostOf sentBits x n.state_slot.val h) a none b mark).rest := by
    intro message leads' deferred handled
    have inside := List.mem_of_getElem? stateAt
    have books : Books image (EventProof.wire a false) := ⟨by simp [EventProof.wire, kindA, EventProof.kind], by
      change Deferred (image.packetIdentity a.payload.val).kind; rw [named]; exact deferred⟩
    obtain ⟨i, index⟩ : ∃ i, (indices x.hosts)[n.state_slot.val]? = some i := by
      cases message with
      | false => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, E, _⟩ := compute_ticked real.whole real.store handled; exact ⟨_, E.slot⟩
      | true => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, E, _⟩ := notify_ticked real.whole handled; exact ⟨_, E.slot⟩
    have supplied : Supplied x n.id h i noCauses :=
      { whole := real.whole, store := real.store, low := owner ▸ low, sorted := still.sent.order, older := owner ▸ older
        counted := counted, unreleased := at_slot still.unreleased stateAt, sound := {
        keyed := keyed_none
        finds := fun is => at_slot still.finds stateAt (by rw [index]; exact is)
        sole := fun one two flow => alone there stateAt one two flow } }
    obtain ⟨apart', booked⟩ := apart books
    obtain ⟨z, op, c, ms, q, last, T⟩ := stage_ticked supplied owner apart' stateAt index
      (fun one two role => staffed.constant_here still inside one two role) handled
    have numbered := T.numbered owner low
    have entered := T.stored.entered.perm (made_perm ms)
    -- With spraying each segment of the starts gets its path.
    have drawn : DrawnAll SPRAY x y (ms.flatMap Begun.burst) :=
      steers.injected T.row.injects (fun q new => by
        obtain ⟨⟨home, above, _⟩, _⟩ := T.fresh owner low q (List.mem_append_left _ new)
        exact unissued home above) (by
        have := entered.distinct
        rw [List.map_append, List.nodup_append] at this
        exact this.1)
    have meets : ∀ q ∈ ms.filterMap Begun.packet, Edges.Fits net (factsOf q) := fun q new =>
      start_fits timers still stateAt (T.begets q new)
    refine ⟨_, _, _, fun p inside f now => ?_, stage_turn (SPRAY := SPRAY) (sentBits := sentBits) T owner low older apart' booked stored deferred ?_ drawn ?_,
      by rw [show portIn (hostOf sentBits x n.state_slot.val h) = _ from port_in]; exact T.does index rfl rfl rfl rfl rfl, T.renewed rfl⟩
    · obtain ⟨q, new, rfl⟩ := List.mem_map.mp (show p ∈ (ms.flatMap Begun.burst ++ ms.filterMap Begun.packet).map (·.id.val) by
        rw [List.map_append]; exact inside)
      obtain rfl := Option.some.inj ((entered.fresh q new).2.symm.trans now)
      rcases List.mem_append.mp new with new | new
      · exact T.begins.windows_fit still single stateAt (fun _ g at' idle => ⟨g, at', rfl, idle⟩) rfl q new
      · exact meets q new
    · rintro t ⟨g, sender, is⟩
      have bare := steady.here still inside sender is
      refine ⟨bare, fun eq => not_deferred bare (by rw [eq, named]; exact deferred), fun isNew => ?_⟩
      obtain ⟨p, new, eq⟩ := List.mem_map.mp isNew
      obtain ⟨home, above, _, which, _⟩ := numbered p new
      have fixed := listed.packet (news home above (entered.fresh p (List.mem_append_right _ new)).2 (meets p new))
      rw [eq] at fixed
      refine not_deferred bare (fixed ▸ ?_)
      change Deferred (kindOf p.kind)
      rcases which with k | k <;> rw [k]
      · exact .inl rfl
      · exact .inr rfl
    · intro child rows r is mem remote unmarked target payload time only'
      obtain ⟨way, g, departs, sender, flow, leads⟩ := T.leaves
      cases message with
      | false => cases (show op = none from departs).symm.trans is
      | true =>
        obtain ⟨f, child', look, run', eq⟩ := departs
        obtain rfl := Option.some.inj (eq.symm.trans is)
        obtain ⟨d, constant', rfl⟩ := leads rfl
        obtain ⟨aim, _, _, later⟩ := message_leaves run'
        have notice' := leads' rfl
        have W := ways.here (p := a.payload.val) still called.node (Prod.mk.inj called.role).1.symm stateAt sender constant'
          (by rw [named]; change kindOf _ = _; rw [notice']; rfl) (by rw [named, flow]) (by rw [flow, ← still.image]; exact look)
        have target' : r.event.target.val = f.target.val := by rw [target, aim]
        have here : (descriptor n).id = a.target.val := congrArg (fun i : event.NodeId => i.val) owner
        refine ⟨by rw [named]; change kindOf _ = _; rw [notice']; rfl, ?_, ?_, ?_, ?_, only'⟩
        · rw [target', ← here]; exact W.away
        · rw [target']; exact W.peer
        · obtain ⟨ch, declared, source, aims, sort, lane, delay⟩ := W.channel
          refine ⟨ch, declared, ⟨source.trans here, aims.trans target'.symm, sort.trans ?_, ?_⟩, ?_⟩
          · simp [Recorded.wire, EventProof.wire, remote, EventProof.kind]
          · change some ch.lane = (image.packetIdentity r.event.payload.val).kind.deliveryLane
            rw [lane, payload, named]
            change _ = (kindOf e.descriptor.kind).deliveryLane
            rw [notice']; rfl
          · unfold ChannelAdvance
            rw [lane]
            change r.event.key.time_ns.val = a.key.time_ns.val + ch.minDelayNs
            rw [time, later, delay]
        · rw [target']; exact W.course
  have fit : ∀ {b}, New y h b → ∀ p ∈ b.ids, ∀ e, packets y p = some e → Edges.Fits net (factsOf e.descriptor) := by
    intro b new p inside e now
    obtain ⟨_, _, at', busy, flow, made⟩ := new p inside e now
    exact Edges.fits_data still single (l := h.generators.val) (by unfold senders; rw [List.getElem?_map, stateAt]; rfl) at' busy flow made
  refine ⟨blank, ?_⟩
  rcases token with kind | kind | kind
  · obtain ⟨found, PAIR, S, look, route, names, run'⟩ := roce kind
    have token : kindOf e.descriptor.kind = .rocePacingTimer := by rcases kind with is | ⟨_, is⟩ <;> rw [is] <;> rfl
    obtain ⟨h', b, turn, does, now⟩ := pair_turn real owner low stateAt older stored look (names.imp_right .inr) search steers unissued (route.elim .inl fun ⟨off, none', gbn⟩ => by
        cases on : SPRAY with
        | false => exact .inl off
        | true =>
          refine .inr ⟨off, gbn, fun g mem flow ⟨r, kind⟩ => ?_⟩
          rw [still.image, ← flow]
          exact (recovers on).here still stateAt mem kind (by rw [flow, look, none'])) run'
    refine ⟨h', none, b, none, empty, fit (does.new search counted now), turn.stays, ⟨none, b, none, .pair (by rw [named]; simp [token, Deferred]) (by rw [named]) does, rfl⟩, ?_⟩
    have keep := does
    obtain ⟨_, at0, g0, _, _, _, _, _, _, _, ⟨i0, index0, first0⟩, at', _⟩ := keep
    refine does.renewed (fun {i position} index first {j g} there => ?_) counted
    obtain rfl := Option.some.inj (index0.symm.trans index)
    obtain rfl := Option.some.inj (Prod.mk.inj (same (first0.symm.trans first))).1
    have own := search index0 first0 at'
    exact ⟨fun flow => alone ‹_› stateAt there at' (flow.trans own.symm), fun eq => by
      subst eq; rw [Option.some.inj (there.symm.trans at')]; exact own⟩
  · obtain ⟨found, z, looked, run'⟩ := data kind
    obtain ⟨back, own⟩ := tick_owned (sentBits := sentBits) real.whole table stateT looked
    rw [back] at run'
    have deferred : Deferred (image.packetIdentity a.payload.val).kind := by rw [named]; exact .inl (by rw [kind]; rfl)
    have books : Books image (EventProof.wire a false) := ⟨by simp [EventProof.wire, kindA, EventProof.kind], deferred⟩
    obtain ⟨u, known, desc⟩ := carried (.inl (by rw [kind]; rfl))
    have silent : ¬Noted x a.payload.val := by
      refine run.unnoted there _ (.inr ⟨_, called.least.1, .inl ?_, rfl⟩)
      change Books image (EventProof.wire a (fix.marks a))
      rw [run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])]
      exact books
    rcases found with _ | ⟨source, position⟩
    · obtain ⟨rfl, rfl⟩ := run'
      refine ⟨h, none, _, none, empty, (by simp [Born.ids]), (quiet_turn real stateAt).stays, ⟨none, _, none, .alone deferred known (by rw [desc]; exact kind) (by rw [desc]; exact own), rfl⟩, ?_⟩
      exact .sends (fun _ g at' rests => ⟨g, at', rfl, rests⟩) id rfl rfl rfl rfl
        .same
    · by_cases computes : source = .Compute
      · subst computes
        obtain ⟨h', b, mark, meets, turn, does, renewed⟩ := staged false nofun (.inl (by rw [kind]; rfl)) run'
        exact ⟨h', none, b, mark, empty, meets, turn, ⟨none, b, mark, .compute deferred known (by rw [desc]; exact kind)
          (by rw [desc]; exact own) (by rw [desc]; exact does), rfl⟩, renewed⟩
      have first : ∃ i, (indices x.hosts)[n.state_slot.val]? = some i ∧
          stage_index.HostStageIndex.first_generator i.index e.descriptor.flow = ok (some position, i.index) := by
        obtain ⟨i, owners, index, read, ⟨f, head⟩, _⟩ := own
        exact ⟨i, index, owner_first read head⟩
      obtain ⟨i, index, first⟩ := first
      have left : Handled SPRAY x y t n a e.descriptor source position (fun p => StoreProof.storeView x.packets p.val) blank out := by
        have reads := TcpSend.reads_of real.store
        cases source with
        | Compute => exact absurd rfl computes
        | Dcqcn => exact dcqcn_left real.whole table owner reads real.store run'
        | Rate => exact rate_left real.whole table owner reads real.store run'
      obtain ⟨h', own', b, turn, does, new⟩ := source_turn real table owner low stateT older (apart books).1 stored kind own
        (search index first) counted steers silent left
      exact ⟨h', own', b, none, empty, fit new, turn.stays, ⟨own', b, none, .source deferred known (by rw [desc]; exact kind) (by rw [desc]; exact does), rfl⟩, does.renewed⟩
  · obtain ⟨u, known, desc⟩ := carried (.inr (by rw [kind]; rfl))
    obtain ⟨h', b, mark, meets, turn, does, renewed⟩ := staged true (fun _ => kind) (.inr (by rw [kind]; rfl)) (notice kind)
    exact ⟨h', none, b, mark, empty, meets, turn, ⟨none, b, mark, .message (by rw [named, kind]; exact .inr rfl) known (by rw [desc]; exact kind)
      (by rw [desc]; exact does), rfl⟩, renewed⟩

/-- The arm for a run without per-packet spraying. -/
theorem pacing_arm {image : SimulationImage (family (Role Kept))} {HPCC : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (routes : Routes d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer HPCC false))
    (unmixed : HPCC = true → net.host_states.val.any (·.roce_selective.isSome) = false)
    (tabled : ∀ {x s}, reached x s → ∃ t, tableOf x.hosts = some t)
    (tokens : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending → a.kind = .PacingTimer →
      (image.packetIdentity a.payload.val).kind = .rocePacingTimer →
      ∃ e, packets x a.payload.val = some e ∧ Token HPCC e.descriptor.kind)
    (alone : ∀ {x s} {slot p q : Nat} {h : RustTime.image.HostState} {g g' : RustTime.image.FlowGeneratorState}, reached x s →
      (states x.hosts)[slot]? = some h → h.generators.val[p]? = some g → h.generators.val[q]? = some g' →
      g.flow = g'.flow → p = q)
    (steady : Tokens image net)
    (staffed : Staffed net)
    (ways : Ways image course net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (lone : OneSender net) (timers : EmptyTimers net) (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads false net fits payloads) course fix .HostPacingTimer
      (Queues image (Paces HPCC image fix.timed)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image (Paces HPCC image fix.timed)) fix.marks .HostPacingTimer :=
  spray_pacing_arm (SPRAY := false) owned ids oracle distinct listed nodes small routes unmixed tabled tokens alone (fun _ => rfl) nofun nofun nofun
    steady staffed ways starts filled lone timers sized run buf held rest'

/-- What the scheduling results need of this arm. -/
theorem pacing_lawful {HPCC : Bool} {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {timed : Nat → Option Content} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (Queues image (Paces HPCC image timed)) :=
  Queues.lawful Paces.once machine

end DispatchProof.HostArm
