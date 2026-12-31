import Proof.Dispatch.BbrDeparts
import Proof.Dispatch.OnSpec.BbrOwner
import Proof.Dispatch.TickArm

/-! # The arm of a departure event

The pacing timer of a sender with BBR carries the packet of its row (`PacketKind::TcpPacingTimer`). The shipped dispatcher gives it to
`host_bbr`. The arm is `timer_moves` for the body `Retimes`: the call queues at most one packet and can withdraw the timeout of the flow. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpTimeout (Turns Takes Senders Brought)

variable {sentBits : SentBits} {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
  {loaded : Nat → Option Content} {identity : Nat → Option SwitchArm.Facts}

/-- **What a departure event does**: one step of the sender of its flow. -/
def SenderTicks (image : SimulationImage (family (Role Kept))) : Retimer (Role Kept)
  | .host, st, a, plan, req => ∃ f : event.FlowId, f.val = tokenFlow image a ∧ Turns f .Tick st a plan req
  | .switch, _, _, _, _ => False

theorem SenderTicks.once {k : NodeKind} {input : RoleState (family (Role Kept)) k} {a : Raw} {plan plan' : Plan (Role Kept k)}
    {req req' : Option scalar.SupersededTimer} (one : SenderTicks image k input a plan req) (two : SenderTicks image k input a plan' req') :
    plan = plan' ∧ req = req' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨f, eq, one⟩ := one
    obtain ⟨f', eq', two⟩ := two
    obtain rfl := UScalar.eq_of_val_eq (eq.trans eq'.symm)
    exact one.once two

/-- **What the image says of the packets of departure events.** `loaded` are the packets of the first state. -/
structure Departing (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (loaded : Nat → Option Content) (identity : Nat → Option SwitchArm.Facts) : Prop where
  armed : image.armedTimers = armedTimers
  ticks : image.tickSenders = tickSenders net
  /-- Such a packet belongs to the sender of its flow. -/
  owner : ∀ {p : event.PayloadId} {u : Content}, loaded p.val = some u → u.2.kind = .TcpPacingTimer →
    ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, g.flow = u.2.flow → (u.2.flow, p) ∈ tickersOf (scores s.tcp_receivers)
  /-- The host of the sender has the packet for the whole run. -/
  pinned : ∀ {n : NodeDescriptor}, n ∈ image.nodes → n.kind = .host → ∀ {s}, net.host_states.val[n.stateSlot]? = some s →
    ∀ e ∈ tickersOf (scores s.tcp_receivers), e.2.val ∈ image.pinnedPayloads n.id
  /-- The model has the first octet of each data packet of a sender with BBR. -/
  attempts : ∀ {p t s}, identity p = some t → t.kind = .data → s ∈ net.host_states.val → WithBbr (scores s.tcp_receivers) t.flow →
    image.tcpAttempt p = t.edge.map (· - t.size.val)

/-- **What a departure event finds at its host.** -/
structure DepartsAt (image : SimulationImage (family (Role Kept))) (identity : Nat → Option SwitchArm.Facts) (k : Kept) (a : Raw) (f : event.FlowId) :
    Prop where
  senders : Senders k
  small : a.target.val < k.net.nodes.val.length
  flow : f.val = tokenFlow image a
  token : (image.packetIdentity a.payload.val).kind = .rocePacingTimer
  pinned : a.payload.val ∈ image.pinnedPayloads a.target.val
  entry : image.tickSenders.lookup f.val = some (.bbr a.payload.val (windowAt f))
  attempts : ∀ {p t}, identity p = some t → t.kind = .data → t.flow = f → image.tcpAttempt p = t.edge.map (· - t.size.val)

/-- The senders of a host of the run. -/
theorem Senders.here {x : Rust} (one : OneSender net) (still : Still net x) {n : RustTime.image.NodeDescriptor} {a : Raw}
    {t : scalar.HostTables} {h : RustTime.image.HostState} (E : Ringing x n a t h) :
    Senders (row sentBits t.indices.val x.tcp_sent_segments x.image n.state_slot.val h).rest where
  single := by
    have here : (states x.hosts)[n.state_slot.val]? = some h := by rw [table_states E.table]; exact E.host
    refine List.pairwise_iff_getElem.mpr fun i j hi hj lt eq => ?_
    rw [List.getElem_map, List.getElem_map] at eq
    rw [List.length_map] at hi hj
    have := (one.still still here here (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) eq).2
    omega
  boards := by
    change Boarded h.generators.val (scores (withoutOptions h.tcp_receivers))
    rw [scores_withoutOptions]; exact E.boards
  counted := E.counted
  issued := by
    have here : (states x.hosts)[n.state_slot.val]? = some h := by rw [table_states E.table]; exact E.host
    have := at_host still.issued here
    rw [← still.image] at this
    exact this
  own index first at' := by
    have here : (states x.hosts)[n.state_slot.val]? = some h := by rw [table_states E.table]; exact E.host
    exact found_flow still here (by rw [table_indices E.table]; exact index) first at'

theorem Departing.here (D : Departing image net loaded identity) (steady : Tokens image net) (nodes : net.nodes.val.length = image.nodes.length)
    (small : ∀ m ∈ image.nodes, m.id < image.nodes.length) {x : Rust} (one : OneSender net) (still : Still net x)
    {n : RustTime.image.NodeDescriptor} {a : Raw} {t : scalar.HostTables} {h : RustTime.image.HostState} (E : Ringing x n a t h)
    (mem : descriptor n ∈ image.nodes) (host : (descriptor n).kind = .host) {u : Content} (known : loaded a.payload.val = some u)
    (kind : u.2.kind = .TcpPacingTimer) (flow : u.2.flow.val = tokenFlow image a) (ticks : Ticks image a) {i position count step next}
    (T : Takes (row sentBits t.indices.val x.tcp_sent_segments x.image n.state_slot.val h).rest a.target a u.2.flow .Tick i position count step next) :
    DepartsAt image identity (row sentBits t.indices.val x.tcp_sent_segments x.image n.state_slot.val h).rest a u.2.flow := by
  have S := Senders.here (sentBits := sentBits) one still E
  have here : (states x.hosts)[n.state_slot.val]? = some h := by rw [table_states E.table]; exact E.host
  obtain ⟨g, s, sender, tcp⟩ := BbrCall.ran_sender T.steps
  have own := S.own T.index T.finds sender
  obtain ⟨h0, first, gens, _⟩ := still.host_at here
  have inside := List.mem_of_getElem? first
  have tickers : tickersOf (scores h.tcp_receivers) = tickersOf (scores h0.tcp_receivers) := by
    have := congrArg (·[n.state_slot.val]?) still.tickers
    simpa only [others, List.getElem?_map, List.getElem?_mapIdx, here, first, Option.map_some, Option.some.injEq] using this
  have at0 := congrArg (·[position.val]?) gens
  have sender : h.generators.val[position.val]? = some g := sender
  simp only [List.getElem?_map, sender, Option.map_some] at at0
  obtain ⟨g0, there, fixed⟩ := Option.map_eq_some_iff.mp at0
  have gen := List.mem_of_getElem? there
  have flow0 : g0.flow = u.2.flow := (congrArg Prod.fst fixed).trans own
  obtain ⟨s0, tcp0⟩ : ∃ s0, g0.kind = .Tcp s0 := by
    have := congrArg Prod.snd fixed
    simp only [fixedOf, tcp] at this
    split at this <;> first | exact ⟨_, ‹_›⟩ | cases this
  have row' := D.owner known kind h0 inside g0 gen flow0
  have paired : WithBbr (scores h0.tcp_receivers) u.2.flow := ⟨_, row', rfl⟩
  have single : ((tickersOf (scores h0.tcp_receivers)).map Prod.fst).Nodup := by
    rw [← tickers]
    unfold tickersOf
    cases is : scores h.tcp_receivers with
    | none => exact List.nodup_nil
    | some rows =>
      cases bbr : rows.bbr with
      | none => simp [bbr]
      | some table =>
        simp only [Option.bind_some, bbr, Option.map_some, Option.getD_some, List.map_map]
        exact ((E.boards rows is).2.2 table bbr).1
  refine ⟨S, ?_, flow, ticks, ?_, ?_, fun is data same' => D.attempts is data inside (same' ▸ paired)⟩
  · change _ < x.image.nodes.val.length
    rw [still.image, nodes, ← E.owner]; exact small _ mem
  · rw [← E.owner]; exact D.pinned mem host first _ row'
  · have := tick_bbr D.ticks (fun a b c d e => one.at_host a b c d e) inside gen tcp0 (token := a.payload) (by rw [flow0]; exact row') single
    rw [flow0] at this; exact this

/-- The dispatcher gives the timer to the sender with BBR. -/
theorem sender_ticks {SPRAY : Bool} {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {before out : Children}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} (real : Real (hostStorage sentBits) x)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .TcpPacingTimer)
    (run : scalar.host.TransitionState.dispatch_host_pacing_timer SPRAY x node a before = ok (.Ok (), y, out)) :
    scalar.host.bbr.TransitionState.host_bbr SPRAY x node a e.descriptor.flow .Tick before = ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok d =>
  have at' : d = e.descriptor := by
    unfold scalar.TransitionState.packet at read
    obtain ⟨e', stored', eq⟩ := packet_read real.store read
    rw [← eq, Option.some.inj (stored'.symm.trans stored)]
  subst at'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  simp only [kind, bind_ok, Bool.false_eq_true, ite_false, ite_true, uncurry] at run
  exact run

/-- The packets of the step of a departure event. -/
def Bears (image : SimulationImage (family (Role Kept))) (identity : Nat → Option SwitchArm.Facts) (k : Kept) (a : Raw)
    (ps : List RustTime.image.PacketDescriptor) : Prop :=
  ∃ f, DepartsAt image identity k a f ∧ ∃ i position count step next, Takes k a.target a f .Tick i position count step next ∧ ps = step.plan.packets.val

/-- **The call is the body.** -/
theorem SenderTicks.body {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool} {input : RoleState (family (Role Kept)) n.kind}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {r : TransitionResult (family (Role Kept)) n.kind}
    (armed : image.armedTimers = armedTimers) (listed : Listed image identity) (kindA : a.kind = .PacingTimer)
    {ps : List RustTime.image.PacketDescriptor} (sends : OnRow (Bears image identity) _ input a ps)
    (known : ∀ q ∈ ps, identity q.id.val = some (factsOf q))
    (call : Queues image (fun k st b plan => SenderTicks image k st b plan req) h n a mark input seq rows none r) :
    Retimes image (SenderTicks image) h n a mark input seq rows req { r with supersededTimer := Model.retired req } := by
  have keep := call
  obtain ⟨p, q, busy, marks, from', to', plan, call⟩ := call
  obtain ⟨id, k, slot⟩ := n
  obtain rfl : k = .host := call.host
  obtain rfl : id = a.target.val := call.owner
  obtain ⟨f, D, i, position, count, step, next, T, rfl⟩ := sends
  obtain ⟨f', flow, turn⟩ := call.does
  obtain rfl : f = f' := UScalar.eq_of_val_eq (D.flow.trans flow.symm)
  have brought : ∀ {i' position' count' step' next'}, Takes input.privateState.rest a.target a f .Tick i' position' count' step' next' →
      ∀ q ∈ step'.plan.packets.val, Brought image f q := by
    intro i' position' count' step' next' T' q mem
    obtain rfl := T.once T'
    have identity' := known q mem
    obtain ⟨own, d, kind⟩ := T.packets D.senders q mem
    have packet := listed.packet identity'
    have data : (factsOf q).kind = .data := by change kindOf q.kind = _; rw [kind]; rfl
    refine ⟨by rw [packet]; exact data, by rw [packet]; exact congrArg UScalar.val own, fun d' is => ?_⟩
    rw [D.attempts identity' data own]
    change (edgeOf q).map _ = _
    simp only [edgeOf, is, Option.map_some]
    exact congrArg some (Nat.add_sub_cancel ..)
  refine ⟨kindA, r, keep, rfl, fun s is => ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, T', _, _, rfl, _⟩ := turn
    obtain ⟨_, _, _, u, _, _, _, _, _, _, _, rfl, _⟩ := T'.resent D.senders D.small is
    rfl
  · rw [call.result]
    exact turn.action D.senders D.small armed kindA (decide_eq_true ⟨D.pinned, D.flow.symm, D.token⟩) D.entry brought call.read call.joins

/-- **The arm of a departure event.** `on` says that the timer has the packet of a sender with BBR, and `routes` that the dispatcher gets it. -/
theorem departures {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup) (listed : Listed image fix.identity) (tokens : Tokens image net)
    (nodes : net.nodes.val.length = image.nodes.length) (departing : Departing image net fix.loaded fix.identity)
    (away : ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → course p = [])
    (on : ∀ {x y n a old out}, d.ops.dispatch_into x n .HostPacingTimer a old = ok (.Ok (), y, out) → TimedBy image fix.loaded .TcpPacingTimer a)
    (routes : ∀ {x y n a old out e}, a.kind = .PacingTimer → (descriptor n).kind = .host → Real (hostStorage sentBits) x →
      packets x a.payload.val = some e → e.descriptor.kind = .TcpPacingTimer → d.ops.dispatch_into x n .HostPacingTimer a old = ok (.Ok (), y, out) →
      ∃ blank, blank.val = [] ∧ scalar.host.TransitionState.dispatch_host_pacing_timer SPRAY x n a blank = ok (.Ok (), y, out))
    (sprayer : Sprayer SPRAY net) (one : OneSender net) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (HostArm.states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostPacingTimer (Retimes image (SenderTicks image)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Retimes image (SenderTicks image)) fix.marks .HostPacingTimer := by
  refine ⟨Retimes.protocol ids oracle, HandlesFrom.everywhere (timer_moves (scope := fun _ => True) (moves := SenderTicks image) (note := Bears image fix.identity)
    owned ids oracle distinct listed tokens nodes
    (Turns.timely (flow := fun b f => f.val = tokenFlow image b))
    (fun {x y s n a old out} _ there live role mem real ran => ?_)
    (fun {x y s n a old out seq rows req r} _ there called _ sent call => ?_) sprayer (fun there => has_table (run.still there).form) one small filled starts sized
    run buf held rest')⟩
  · have kindA : a.kind = .PacingTimer := by
      have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
    have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
    obtain ⟨ticks, u, loaded, kind⟩ := on ran
    have now : content x a.payload.val = some u := run.tokens there _ u loaded (away _ ticks) (by rw [show (image.packetIdentity a.payload.val).kind = _ from ticks]; simp [Deferred])
    obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
    split at is <;> cases is
    obtain ⟨blank, empty, ran⟩ := routes kindA kindN real stored kind ran
    refine ⟨kindN, .inr ⟨kindA, by rw [show (image.packetIdentity a.payload.val).kind = _ from ticks]; simp [Deferred]⟩, blank, empty, fun {t h} E => ?_⟩
    have still := run.still there
    have flow : e.descriptor.flow.val = tokenFlow image a := by
      unfold tokenFlow
      rw [listed.packet (run.known there _ _ (identity_whole stored (by rw [kind]; decide)))]; rfl
    obtain ⟨h2, ps, plan, req, M, _, _, i, position, count, step, next, T, rfl⟩ := TcpTimeout.paced_moved (sentBits := sentBits) E.whole E.table E.store E.host E.owner
      E.ready E.counted E.boards E.sorted E.older (.inr rfl)
      (fun index first at' => found_flow still (by rw [table_states E.table]; exact E.host) index first at') (sender_ticks real stored kind ran)
    exact ⟨h2, _, plan, req, { M with does := ⟨_, flow, M.does⟩ }, _,
      departing.here tokens nodes small one still E mem kindN loaded kind flow ticks T, i, position, count, step, next, T, rfl⟩
  · obtain ⟨ps, sends, known⟩ := sent
    have kindA : a.kind = .PacingTimer := by
      have := (Prod.mk.inj called.role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
    exact SenderTicks.body departing.armed listed kindA sends (fun q mem => (known q mem).1) call

/-- What the scheduling results need of this arm. -/
theorem departures_lawful {choice : Choice (family (Role Kept))} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (Retimes image (SenderTicks image)) :=
  Retimes.lawful SenderTicks.once machine

end DispatchProof.HostArm
