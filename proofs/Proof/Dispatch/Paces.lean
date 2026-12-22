import Proof.Dispatch.PairTurn
import Proof.Dispatch.SourceTurn
import Proof.Dispatch.CompletionArm

/-! # The pacing timers of a host

`dispatch_host_pacing_timer` reads the packet of the timer. A RoCE token is the tick of a
queue pair, for Go-back-N or for selective repeat. A data packet is the tick of the rate or
DCQCN source that owns its flow. `Paces` is the plan of these ticks, and `pacing_arm` is the
arm of `HostPacingTimer`, in runs without HPCC, Swift, spraying and compute stages. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children Kept

variable {sentBits : SentBits}

/-- **One tick of a host.** `timed` is what the run fixes for a packet that a timer
    carries for later. Each case names the shipped step. -/
inductive Paced (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) (st : Source) (a : Raw) :
    Option RustTime.image.PacketDescriptor → Born → Prop
  /-- The token of a queue pair. -/
  | pair {flow b} (token : ¬Deferred (image.packetIdentity a.payload.val).kind)
      (named : flow.val = (image.packetIdentity a.payload.val).flow)
      (does : PairTicks flow st.privateState.rest (idle st) a b) : Paced image timed st a none b
  /-- The next packet of a rate or DCQCN source. -/
  | source {u own b} (carries : Deferred (image.packetIdentity a.payload.val).kind) (known : timed a.payload.val = some u)
      (does : SourceTicks u.2 st.privateState.rest (idle st) a own b) : Paced image timed st a own b
  /-- The flow has no sender here. -/
  | alone {u} (carries : Deferred (image.packetIdentity a.payload.val).kind) (known : timed a.payload.val = some u)
      (none' : st.privateState.rest.owned u.2.flow none) :
      Paced image timed st a none ⟨st.privateState.rest.state, st.privateState.rest.segments, [], [], []⟩

theorem Paced.once {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {st : Source} {a : Raw}
    {own own' : Option RustTime.image.PacketDescriptor} {b b' : Born} (one : Paced image timed st a own b)
    (two : Paced image timed st a own' b') : own = own' ∧ b = b' := by
  cases one with
  | pair token named does =>
    cases two with
    | pair _ named' does' =>
      obtain rfl := UScalar.eq_of_val_eq (named.trans named'.symm)
      exact ⟨rfl, does.once does'⟩
    | source carries => exact absurd carries token
    | alone carries => exact absurd carries token
  | source carries known does =>
    cases two with
    | pair token => exact absurd carries token
    | source _ known' does' => cases known.symm.trans known'; exact does.once does'
    | alone _ known' none' =>
      cases known.symm.trans known'
      obtain ⟨_, _, _, _, _, _, _, owner, _⟩ := does
      cases Kept.owned_once owner none'
  | alone carries known none' =>
    cases two with
    | pair token => exact absurd carries token
    | source _ known' does =>
      cases known.symm.trans known'
      obtain ⟨_, _, _, _, _, _, _, owner, _⟩ := does
      cases Kept.owned_once owner none'
    | alone => exact ⟨rfl, rfl⟩

/-- **The plan of the pacing timers.** -/
def Paces (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) : Plans (Role Kept)
  | .switch, _, _, _ => False
  | .host, st, a, plan => ∃ own b, Paced image timed st a own b ∧ plan = takes st a own b

theorem Paces.once {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {k : NodeKind}
    {st : RoleState (family (Role Kept)) k} {a : Raw} {plan plan' : Plan (Role Kept k)}
    (one : Paces image timed k st a plan) (two : Paces image timed k st a plan') : plan = plan' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨own, b, does, rfl⟩ := one
    obtain ⟨own', b', does', rfl⟩ := two
    obtain ⟨rfl, rfl⟩ := does.once does'
    rfl

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The host of a node, as `TransitionState::host_state` reads it. -/
private theorem state_read {x : Rust} {node : RustTime.image.NodeDescriptor} {t : scalar.HostTables} {h : RustTime.image.HostState}
    {r : core.result.Result RustTime.image.HostState scalar.ExecutionError}
    (whole : x.local_node = none) (table : x.hosts = .Table t) (stateAt : t.states.val[node.state_slot.val]? = some h)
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
def Runs (z y : Rust) (node : RustTime.image.NodeDescriptor) (a : Raw) (d : RustTime.image.PacketDescriptor)
    (before out : Children) : Option (scalar.TickSource × Usize) → Prop
  | none => y = z ∧ out = before
  | some (.Compute, _) => scalar.host.TransitionState.host_compute_timer false z node a d.flow before = ok (.Ok (), y, out)
  | some (.Dcqcn, position) =>
    scalar.host.TransitionState.host_dcqcn_pacing_timer false z node a d position before = ok (.Ok (), y, out)
  | some (.Rate, position) =>
    scalar.host.TransitionState.host_rate_pacing_timer false z node a d position before = ok (.Ok (), y, out)

/-- **The shipped dispatcher**: the packet of the timer chooses the handler. -/
theorem paced {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {before out : Children} {t : scalar.HostTables}
    {h : RustTime.image.HostState} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    (real : Real (hostStorage sentBits) x) (table : x.hosts = .Table t) (stateAt : t.states.val[node.state_slot.val]? = some h)
    (stored : packets x a.payload.val = some e)
    (flagged : x.has_selective_roce = false → ∀ s ∈ states x.hosts, s.roce_selective = none)
    (run : scalar.host.TransitionState.dispatch_host_pacing_timer false false x node a before = ok (.Ok (), y, out)) :
    (e.descriptor.kind = .RocePacingTimer → ∃ found, scalar.selective.find_sender h.roce_selective e.descriptor.flow = ok found ∧
      scalar.host.pair.TransitionState.host_pair_timer (protocolOf found.isSome) false false x node a e.descriptor before = ok (.Ok (), y, out)) ∧
    (e.descriptor.kind = .Data → ∃ found z, scalar.TransitionState.tick_owner x node e.descriptor.flow = ok (.Ok found, z) ∧
      Runs z y node a e.descriptor before out found) := by
  have flat : ∀ {SELECTIVE : Bool}, (SELECTIVE = false → ∀ s ∈ states x.hosts, s.roce_selective = none) →
      scalar.host.TransitionState.host_pacing_timer false false SELECTIVE x node a before = ok (.Ok (), y, out) →
      (e.descriptor.kind = .RocePacingTimer → ∃ found, scalar.selective.find_sender h.roce_selective e.descriptor.flow = ok found ∧
      scalar.host.pair.TransitionState.host_pair_timer (protocolOf found.isSome) false false x node a e.descriptor before = ok (.Ok (), y, out)) ∧
      (e.descriptor.kind = .Data → ∃ found z, scalar.TransitionState.tick_owner x node e.descriptor.flow = ok (.Ok found, z) ∧
      Runs z y node a e.descriptor before out found) := by
    intro SELECTIVE flagged run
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
    refine ⟨fun kind => ?_, fun kind => ?_⟩
    · simp only [kind, bind_ok] at run
      cases SELECTIVE with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        have none' := flagged rfl h (List.mem_of_getElem? (by rw [table]; exact stateAt))
        refine ⟨none, by rw [none']; rfl, ?_⟩
        rw [← kind] at run
        dsimp only [uncurry] at run
        simp only [ite_true, scalar.host.TransitionState.host_roce_pacing_timer] at run
        rw [show protocolOf _ = 0#u8 from by simp [protocolOf, scalar.host.pair.GO_BACK_N]]
        exact run
      | true =>
        simp only [ite_true] at run
        rw [← kind] at run
        dsimp only [uncurry] at run
        simp only [ite_true] at run
        unfold scalar.host.TransitionState.host_roce_pacing_timer_dispatch_selective at run
        obtain ⟨r, look, run⟩ := bound run
        unfold scalar.host.TransitionState.has_selective_sender at look
        obtain ⟨s, read', look⟩ := bound look
        obtain rfl := state_read real.whole table stateAt read'
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at look
        obtain ⟨found, search, eq⟩ := bound look
        cases same eq
        refine ⟨found, search, ?_⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        cases found with
        | none =>
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false,
            scalar.host.TransitionState.host_roce_pacing_timer] at run
          rw [show protocolOf _ = 0#u8 from by simp [protocolOf, scalar.host.pair.GO_BACK_N]]
          exact run
        | some s =>
          simp only [core.option.Option.is_some, Option.isSome_some, ite_true,
            scalar.host.TransitionState.host_roce_selective_pacing_timer] at run
          rw [show protocolOf _ = 1#u8 from by simp [protocolOf, scalar.host.pair.SELECTIVE]]
          exact run
    · simp only [kind, bind_ok, Bool.false_eq_true, ite_false, uncurry] at run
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
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer at run
  split at run
  · exact flat (SELECTIVE := true) (fun off => by cases off) run
  · rename_i off
    exact flat (fun _ => flagged (by simpa using off)) run

/-- A fact about the senders of each host, at one host. -/
private theorem at_slot {P} {x : Rust} (each : Each P x) {slot : Nat} {s : RustTime.image.HostState}
    (host : (states x.hosts)[slot]? = some s) : P s.generators.val
      ⟨s.roce_selective, (indices x.hosts)[slot]?.map fun i => i.index.generators_by_flow, receiversOf s, s.stages.val⟩ :=
  each.at' (slot := slot) (by unfold senders; rw [List.getElem?_map, host]; rfl)
    (by unfold others; rw [List.getElem?_mapIdx, host]; rfl)

/-- **The arm of `HostPacingTimer`** in runs without HPCC, Swift, spraying and compute
    stages, on the shipped dispatcher: Go-back-N, selective repeat, rate and DCQCN, in any
    mix. The premises about the states are: which packets the timers carry (`tokens`), that a
    host has one sender for a flow (`alone`), that data starts at the host with the flow's
    sender (`starts`), and that no host has a stage (`unstaged`). -/
theorem pacing_arm {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (routes : Routes d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer false false))
    (tabled : ∀ {x s}, reached x s → ∃ t, x.hosts = .Table t)
    (tokens : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending → a.kind = .PacingTimer →
      ∃ e, packets x a.payload.val = some e ∧ (e.descriptor.kind = .RocePacingTimer ∨ e.descriptor.kind = .Data))
    (alone : ∀ {x s} {slot p q : Nat} {h : RustTime.image.HostState} {g g' : RustTime.image.FlowGeneratorState}, reached x s →
      (states x.hosts)[slot]? = some h → h.generators.val[p]? = some g → h.generators.val[q]? = some g' →
      g.flow = g'.flow → p = q)
    (unstaged : ∀ {x s}, reached x s → ∀ h ∈ states x.hosts, ∀ o ∈ h.stages.val, o = none)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (sized : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads false net fits payloads).timers x y s n .HostPacingTimer a old out →
      ∀ p t, (reads (H := Kept) false net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) false net fits payloads).counter s p → fits t)
    (run : InRun d image (reads false net fits payloads) course fix .HostPacingTimer
      (Queues image (Paces image fix.timed)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image (Paces image fix.timed)) fix.marks .HostPacingTimer := by
  refine turn_arm (SPRAY := false) owned ids oracle distinct listed nodes starts ?_ filled sized run buf held rest'
  intro x y s n a old out h there called kindA real owner stateAt older apart _
  obtain ⟨blank, empty, ran⟩ := routes called.ran
  obtain ⟨t, table⟩ := tabled there
  obtain ⟨e, stored, token⟩ := tokens there called.least.1 kindA
  have still := run.still there
  have stateT : t.states.val[n.state_slot.val]? = some h := by rw [table] at stateAt; exact stateAt
  have low : a.target.val < x.image.nodes.val.length := by
    rw [still.image, nodes, ← owner]; exact small _ called.node
  have named : image.packetIdentity a.payload.val =
      ⟨a.payload.val, e.descriptor.flow.val, e.descriptor.size_bytes.val, kindOf e.descriptor.kind⟩ :=
    listed.packet (t := factsOf e.descriptor) (run.known there a.payload.val _ (by simp [reads, stored]))
  have counted := at_slot still.counted stateAt
  obtain ⟨roce, data⟩ := paced real table stateT stored still.plain ran
  have search : ∀ {i : stage_index.HostStageSlot} {position : Usize} {g}, (indices x.hosts)[n.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index e.descriptor.flow = ok (some position, i.index) →
      h.generators.val[position.val]? = some g → g.flow = e.descriptor.flow := fun index first at' =>
    at_slot still.finds stateAt (by rw [index]; rfl) (first_position_of first) at'
  refine ⟨blank, ?_⟩
  rcases token with kind | kind
  · obtain ⟨found, look, run'⟩ := roce kind
    obtain ⟨h', b, turn, does⟩ := pair_turn real owner low stateAt older stored look search run'
    refine ⟨h', none, b, none, empty, turn.stays, ⟨none, b, .pair (by rw [named]; simp [kind, kindOf, Deferred]) (by rw [named]) does, rfl⟩, ?_⟩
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
    have due : Books image (project fix.marks a) := by
      change Books image (EventProof.wire a (fix.marks a))
      rw [run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])]; exact books
    obtain ⟨u, now, known, _⟩ := run.carries there _ called.least.1 due
    have desc : u.2 = e.descriptor := by
      obtain ⟨e', stored', is⟩ := Option.bind_eq_some_iff.mp now
      obtain rfl := Option.some.inj (stored'.symm.trans stored)
      split at is <;> cases is
      rfl
    rcases found with _ | ⟨source, position⟩
    · obtain ⟨rfl, rfl⟩ := run'
      refine ⟨h, none, _, none, empty, (quiet_turn real stateAt).stays, ⟨none, _, .alone deferred known (by rw [desc]; exact own), rfl⟩, ?_⟩
      exact .sends (fun _ g at' rests => ⟨g, at', rfl, rests⟩) id rfl rfl rfl rfl
        fun _ _ _ there now _ unsent => Option.some.inj (there.symm.trans now) ▸ unsent
    · have first : ∃ i, (indices x.hosts)[n.state_slot.val]? = some i ∧
          stage_index.HostStageIndex.first_generator i.index e.descriptor.flow = ok (some position, i.index) := by
        obtain ⟨i, owners, index, read, ⟨f, head⟩, _⟩ := own
        exact ⟨i, index, owner_first read head⟩
      obtain ⟨i, index, first⟩ := first
      have left : Handled x y t n a e.descriptor source position (fun p => StoreProof.storeView x.packets p.val) blank out := by
        have reads := TcpSend.reads_of real.store
        cases source with
        | Compute =>
          obtain ⟨_, _, _, _, _, chosen⟩ := own
          exact absurd rfl (steady (stages := alloc.vec.Vec.deref h.stages) (by simpa using unstaged there h (List.mem_of_getElem? stateAt)) chosen)
        | Dcqcn => exact dcqcn_left real.whole table owner reads real.store run'
        | Rate => exact rate_left real.whole table owner reads real.store run'
      obtain ⟨h', own', b, turn, does⟩ := source_turn real table owner low stateT older (apart books).1 stored kind own
        (search index first) left
      exact ⟨h', own', b, none, empty, turn.stays, ⟨own', b, .source deferred known (by rw [desc]; exact does), rfl⟩, does.renewed⟩

/-- What the scheduling results need of this arm. -/
theorem pacing_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {timed : Nat → Option Content} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (Queues image (Paces image timed)) :=
  Queues.lawful Paces.once machine

end DispatchProof.HostArm
