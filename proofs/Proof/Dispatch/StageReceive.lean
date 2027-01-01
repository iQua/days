import Proof.Dispatch.StageAnswer
import Proof.Dispatch.StageStatic
import Proof.Dispatch.SprayPaths
import Proof.Dispatch.StageTurn
import Proof.Dispatch.StageLaws
import Proof.Dispatch.AnswerFits

/-! # Data for a stage

A stage waits for the bytes of the flows that come to its host. Each data packet of such a flow
is counted, and the stages that then have all their inputs start in the same call, after the
answer of the receiver. `Arrived` is this step on the tables of the host. `received` is the
run-level half of a receiver whose data may start stages. The step is the same for each
transport. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

variable {sentBits : SentBits}

/-- **What received bytes do to the tables**: the stages that wait for `flow` count them, and
    those that are ready start. -/
def Arrived (net : image.SimulationImage) (node : event.NodeId) (now : U64)
    (flow : event.FlowId) (progress : scalar.InboundProgress) (b : Board) (ms : List Begun) (c : Board) : Prop :=
  ∃ stages index causes,
    scalar.record_inbound_progress (lentSenders b.senders) (lentStages b.stages) b.index flow progress node b.causes =
      ok (.Ok (), lentSenders b.senders, stages, index, causes) ∧
    Ensues net node now { b with stages := keptStages stages, index := index, causes := causes } ms c

theorem Arrived.once {net : image.SimulationImage} {node : event.NodeId} {now : U64} {flow : event.FlowId}
    {progress : scalar.InboundProgress} {b c c' : Board} {ms ms' : List Begun}
    (one : Arrived net node now flow progress b ms c) (two : Arrived net node now flow progress b ms' c') :
    c' = c ∧ ms' = ms := by
  obtain ⟨stages, index, causes, counts, follows⟩ := one
  obtain ⟨stages', index', causes', counts', follows'⟩ := two
  have eq := same (counts.symm.trans counts')
  cases eq
  exact follows.once follows'

/-- **A segment that arrives is one delivery of the stage specification.** Each stage that the index
    names for the flow and that waits counts the `n` bytes that extend the prefix of the receiver.
    `Opens.spec` and `opened_spec` say what the starts are. -/
theorem Arrived.counts {net : image.SimulationImage} {node : event.NodeId} {now : U64} {flow : event.FlowId}
    {q size n : U64} {b c : Board} {ms : List Begun} (does : Arrived net node now flow (.Segment q size n) b ms c) :
    ∃ b1, Tallies n.val (waiters b.index flow) b.stages.val b1.stages.val ∧ b1.senders = b.senders ∧
      Ensues net node now b1 ms c := by
  obtain ⟨stages, index, causes, counts, follows⟩ := does
  exact ⟨{ b with stages := keptStages stages, index := index, causes := causes }, by have := counted_spec counts; exact this, rfl, follows⟩

/-- The receiver reads the data packet's choice in `x` before delivery.
    A reply gets rank zero under Adaptive and the read value otherwise. -/
def AnswerSent (S : Bool) (x w y : Rust) (packet : image.PacketDescriptor) (node : image.NodeDescriptor) (a : Raw) (blank mid : Children) :
    Option (image.PacketDescriptor × Bool) → Prop
  | none => y = w ∧ mid = blank
  | some (reply, ready) => ∃ echoed,
      (S = true → scalar.host.TransitionState.echoed_choice S x packet.id = ok echoed) ∧
      scalar.host.TransitionState.send_reply S w node a reply echoed ready blank = ok (.Ok (), y, mid)

/-- **A reply gets its label at this arrival**, from the packet or the adaptive reset. -/
theorem echoed_back {S : Bool} {x : Rust} {a : Raw} {packet reply : image.PacketDescriptor} {echoed : Option U32} (choosing : Choosing x)
    (read : S = true → scalar.host.TransitionState.echoed_choice S x packet.id = ok echoed) (named : packet.id = a.payload)
    (incoming : S = true → ∃ e, packets x a.payload.val = some e ∧ e.descriptor = packet ∧ forward packet.kind = true)
    (flow : reply.flow = packet.flow) (given : S = true ∧ echoed ≠ none) : Echoes x a.payload reply := by
  obtain ⟨rfl, given⟩ := given
  obtain ⟨e, stored, rfl, _⟩ := incoming rfl
  refine ⟨e, stored, flow, .inl ?_⟩
  have read := read rfl
  rw [echo_choice] at read
  split at read
  · exact .inr (by assumption)
  refine .inl fun none' => given ?_
  rw [scalar.TransitionState.spray_packet_choice, named] at read
  unfold drawnFor at none'
  cases has : x.spray with
  | none => rw [has] at read; exact (same read).symm
  | some rt =>
    rw [has] at read none'
    dsimp only at read
    rw [StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (choosing.table rt has), bind_ok] at read
    simp only [Option.bind_some, choiceAt] at none'
    cases entry : StoreProof.storeMap choiceOf rt.packets a.payload.val with
    | none => rw [entry] at read; simpa [core.option.Option.map] using read.symm
    | some _ => simp [entry] at none'

/-- The answer is recorded after the arrival. -/
theorem AnswerSent.logged {S : Bool} {x w y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank mid : Children}
    {out : Option (image.PacketDescriptor × Bool)} {ends : Option scalar.ArrivalDisposition}
    (whole : w.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf w.packets)
    {packet : image.PacketDescriptor} (sent : AnswerSent S x w y packet node a blank mid out) (logged : Logged x w a ends []) :
    Logged x y a ends (out.map (·.1)).toList := by
  cases out with
  | none => obtain ⟨rfl, _⟩ := sent; exact logged
  | some q =>
    obtain ⟨_, _, sent⟩ := sent
    exact logged.then (qs := [q.1]) (HostReply.replied_wrote whole store sent)

/-- What the code tells of the answer (`Made`). Without an answer the counter of the ids stays. -/
def AnswerMade (x : Rust) (a : Raw) (packet : image.PacketDescriptor) (t t₀ : image.HostState) (echoes : Bool) :
    Option (image.PacketDescriptor × Bool) → Prop
  | none => t₀.next_payload_seq = t.next_payload_seq
  | some (reply, _) => Made x a packet t t₀ reply echoes

/-- The side tables of a host with other rows of the TCP receivers. -/
def rerowed (rows : Slice image.TcpReceiverState) : image.TcpReceivers → image.TcpReceivers
  | .Plain _ => .Plain rows
  | .WithSack table => .WithSack { table with rows := rows }

@[simp] theorem rerowed_self (table : image.TcpReceivers) : rerowed (tcpRows table) table = table := by cases table <;> rfl

/-- `deref_mut` lends the rows of the receivers. -/
theorem rows_lent (table : image.TcpReceivers) :
    ∃ back, image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut table = ok (tcpRows table, back) ∧
      ∀ rows, back rows = rerowed rows table := by
  cases table <;> exact ⟨_, rfl, fun _ => rfl⟩

/-- The parts of a host, lent from any shape of the store, for a receiver whose data may count for a
    stage. It gives back the senders as they were. -/
theorem receiver_parts {x : Rust} {node : image.NodeDescriptor} {v : scalar.HostView} {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (run : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back)) :
    ∃ s i, (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i ∧
      index = i.index ∧ v.generators = lentSenders s.generators ∧ v.stages = lentStages s.stages ∧
      v.pfc = s.pfc ∧ v.roce_receivers = s.roce_receivers ∧ v.received_packets = s.received_packets ∧
      v.next_payload_seq = s.next_payload_seq ∧ v.sourced_packets = s.sourced_packets ∧
      v.in_service = s.in_service ∧ v.tx_ready_pending = s.tx_ready_pending ∧
      v.roce_selective = s.roce_selective ∧
      ∀ stages index' wake next sourced total pfc receivers selective, ∃ hs, back (.Ok ({ v with
          generators := lentSenders s.generators, stages := stages
          tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced
          received_packets := total, pfc := pfc, roce_receivers := receivers
          roce_selective := selective }, index')) = { x with hosts := hs } ∧
        layout hs = relaid x.hosts node.state_slot.val (some { i with index := index' }) ∧
        states hs = (states x.hosts).set node.state_slot.val { s with
            tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced
            received_packets := total, pfc := pfc, roce_receivers := receivers
            roce_selective := selective, stages := keptStages stages } := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  obtain ⟨put, lend, puts⟩ := rows_lent s.tcp_receivers
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry, lend] at run
  cases same run
  exact ⟨s, i, at' ▸ E.state, at' ▸ E.index, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ _ _ _ _ _ _ _ => ⟨_, rfl, Prod.ext (at' ▸ E.indexed _ _) (E.formed _ _), (at' ▸ E.stored _ _).trans (by simp only [puts, rerowed_self]; rfl)⟩⟩

/-- The receiver reads the active choice of the data packet. Its answer
    uses that value or, with adaptive routing, the initial rank zero. -/
theorem Copied.return_path {x w y : Rust} {e : StoreSpec.Entry image.PacketDescriptor}
    {reply : image.PacketDescriptor} {echoed : Option U32}
    (copy : Copied true w y reply echoed) (steers : Steers true x) (before : KeepsPaths x w)
    (after : Choosing y) (net : y.image = x.image)
    (stored : packets x e.descriptor.id.val = some e) (current : ¬Spent x e.descriptor.id.val)
    (chosen : chosenPath true x e.descriptor.id.val ≠ none)
    (read : scalar.host.TransitionState.echoed_choice true x e.descriptor.id = ok echoed)
    (data : forward e.descriptor.kind = true) (flow : reply.flow = e.descriptor.flow) (kind : kindOf reply.kind = .feedback)
    (need : sprays x.image reply = true) : ∃ path, decodes true y reply = ok (some path) := by
  obtain ⟨eligible, plan, f, is, at', routed⟩ := Start.sprays_iff.mp need
  obtain ⟨runtime, entry, path, has, live, way⟩ := Start.chosen_active steers.choosing (steers.on rfl)
    stored current chosen (by simp [ordinaryReply, data]) (choice_forward data) is (flow ▸ at') routed
  let value := if Routing.adaptive x.image then 0#u32 else entry.value
  have echo : echoed = some value := by
    unfold value
    rw [echo_choice] at read
    split at read
    · rename_i on
      rw [ite_eq_left on]
      exact (same read).symm
    rename_i off
    rw [ite_eq_right off]
    rw [scalar.TransitionState.spray_packet_choice, has] at read
    dsimp only at read
    rw [StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (steers.choosing.table runtime has),
      bind_ok, live] at read
    simpa [core.option.Option.map,
      scalar.TransitionState.spray_packet_choice.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SprayPacketEntryU32.call_once] using read.symm
  have assigned := copy rfl (before.choosing steers.choosing) (before.sprays.trans (steers.on rfl)) _ echo
  obtain ⟨rt, holds, rank⟩ := Option.bind_eq_some_iff.mp assigned
  rw [Start.decodes_choice after (net ▸ is) holds eligible at' routed, rank, forward_kind, kind, net]
  unfold value
  dsimp only
  split
  · rename_i adaptive
    obtain ⟨plan', eq, mode⟩ := Routing.adaptive_iff.mp adaptive
    cases Option.some.inj (eq.symm.trans is)
    exact (steers.charted rfl plan is).zero (List.mem_of_getElem? at') routed _ mode true
  rw [data] at way
  exact Start.leads_reply (steers.charted rfl plan is) (List.mem_of_getElem? at') routed way

section
variable {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler} {SPRAY : Bool}
    {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- A whole packet is delivered, and it is no header. -/
theorem delivered_whole {x : Rust} {p : Nat} {e : StoreSpec.Entry RustTime.image.PacketDescriptor} (stored : packets x p = some e)
    (whole : kindOf e.descriptor.kind ≠ .roceTrimmed) :
    ∀ e', packets x p = some e' → (some scalar.ArrivalDisposition.Delivered = some .Trimmed ↔ kindOf e'.descriptor.kind = .roceTrimmed) :=
  fun e' stored' => ⟨nofun, fun is => absurd (Option.some.inj (stored'.symm.trans stored) ▸ is) whole⟩

/-- **The answer has its path**: it takes over its return rank (`Copied.return_path`). -/
theorem AnswerSent.steered {S : Bool} (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (sprayer : Sprayer SPRAY net) {x w x1 : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {slot : Nat} {ops : List scalar.ChildEmission} {mark mark' : Option stage_index.HostStageSlot} {blank mid : Children}
    {t s₁ s' : RustTime.image.HostState} {packet : RustTime.image.PacketDescriptor} {out : Option (RustTime.image.PacketDescriptor × Bool)}
    (there : reached x before) (flying : (project fix.marks a) ∈ before.pending) (call : a.kind = .RemoteArrival)
    (whole : x.local_node = none) (T : Taken x w slot packet t s₁ mark)
    (incoming : S = true → ∃ e, packets x a.payload.val = some e ∧ e.descriptor = packet ∧ forward packet.kind = true)
    (sent : AnswerSent S x w x1 packet n a blank mid out) (F : Answering x x1 slot a t s' (out.map (·.1)) ops mark')
    (named : packet.id = a.payload) (made : ∀ r ∈ out, r.1.flow = packet.flow ∧ kindOf r.1.kind = .feedback)
    (straight : S = SPRAY ∨ Unsteered net packet.flow) : ∀ r ∈ out.map (·.1), HasPath SPRAY x x1 r := by
  have still := run.still there
  intro r is need
  obtain ⟨on, need⟩ := Bool.and_eq_true_iff.mp need
  subst on
  obtain ⟨⟨reply, ready⟩, some', rfl⟩ := Option.map_eq_some_iff.mp (show out.map (·.1) = some r from is)
  have M := made _ some'
  obtain rfl : S = true := straight.resolve_right fun un => by
    rw [still.image, Unsteered.plain (M.1.symm ▸ un)] at need; cases need
  obtain ⟨e, stored, rfl, data⟩ := incoming rfl
  rw [some'] at sent
  obtain ⟨_, read, send⟩ := sent
  obtain ⟨_, _, _, copy, _⟩ := replied (T.whole.trans whole) T.store send
  have arrived : chosenPath true x a.payload.val ≠ none := by
    have known : fix.identity a.payload.val = some ((factsOf e.descriptor).original net) := run.known there _ _ (identity_of stored)
    refine run.arrived there _ flying (by change kind a.kind = _; rw [call]; rfl) ?_
    change (image.packetIdentity a.payload.val).kind.deliveryLane = _
    rw [listed.packet known]; exact Facts.original_lane (choice_lane (choice_forward data))
  have active : ¬Spent x a.payload.val := fun done => by
    have gone : (packets x a.payload.val).map _ = none := run.spent there _ done
    rw [stored] at gone; cases gone
  exact .inl (copy.return_path (sprayer.steers still) T.paths (F.paths.choosing still.choosing) F.net
    (named ▸ stored) (named ▸ active) (named ▸ arrived) (read rfl) data M.1 M.2 need)

/-- **The run-level half of a receiver whose data may start stages.** The host is `t` before the
    call, and `t₀` with the new counters of the stages after the receiver. The packet ended in
    `w`, the answer is `out`, and `act` are the starts. With `S = false` the handler gives no paths (`how`, `straight`). -/
theorem started_reply {S : Bool}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x x1 shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children mid blank : Children} {t t₀ : RustTime.image.HostState} {packet : RustTime.image.PacketDescriptor}
    {out : Option (RustTime.image.PacketDescriptor × Bool)} {f : RustTime.image.FlowDescriptor} {echoes : Bool}
    {hops : Option Hops} {i : stage_index.HostStageSlot} {progress : scalar.InboundProgress}
    {stages : stage_index.ProbedTable (Option RustTime.image.CollectiveStage)} {index : stage_index.HostStageIndex}
    {causes : scalar.PendingCauses} {ends : Option scalar.ArrivalDisposition} {blocks : Option RustTime.image.SackReply}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (own : n.id = a.target) (call : a.kind = .RemoteArrival)
    (slot : (indices x.hosts)[n.state_slot.val]? = some i)
    (counts : scalar.record_inbound_progress (lentSenders t.generators) (lentStages t.stages) i.index packet.flow progress n.id
      noCauses = ok (.Ok (), lentSenders t.generators, stages, index, causes))
    {s' : RustTime.image.HostState} {ops : List scalar.ChildEmission} {rows : List Recorded}
    {bitmap : Option RustTime.image.SackReply}
    (row' : s' = { t₀ with stages := keptStages stages, queue := s'.queue, next_origin_seq := s'.next_origin_seq })
    (F : Answering x x1 n.state_slot.val a t s' (out.map (·.1)) ops (some { i with index := index }))
    (batch : Batch a t.next_origin_seq blank rows s'.next_origin_seq mid)
    (wires : rows.map Recorded.wire = emits a t.next_origin_seq.val ops)
    (rings : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧ (row.event.kind = .TxReady ∨
      row.event.kind = .PacingTimer ∧ (image.packetIdentity row.event.payload.val).kind = .rocePacingTimer ∨
        row.event.kind = .RetransmissionTimeout))
    (now : ∀ o ∈ ops, o.kind = .TxReady → o.time_ns = a.key.time_ns)
    (names : ∀ o ∈ ops, o.kind = .TxReady →
      o.payload.val ∈ s'.queue.contents.map (·.val) ∨ (image.packetIdentity o.payload.val).kind ≠ .data)
    (timers : x1.superseded_timers = x.superseded_timers)
    (paths : ∀ r ∈ out.map (·.1), HasPath SPRAY x x1 r)
    (act : scalar.host.TransitionState.activate_causes S x1 n a causes mid = ok (.Ok (), shown, children))
    (empty : blank.val = []) (other : (image.packetIdentity a.payload.val).kind ≠ .feedback)
    (target : flowOf x.image packet.flow = some f) (here : n.id = f.target)
    (made : AnswerMade x a packet t t₀ echoes out) (fitting : ∀ r ∈ out, fits (factsOf r.1))
    (hears : Reception net t { t₀ with stages := t.stages })
    (pfc : Moves t.pfc t₀.pfc a.payload.val (out.map (·.1.id.val)) hops)
    (tcp : Attaches t.tcp_receivers t₀.tcp_receivers (out.map (·.1.id.val)) blocks)
    (bits : AddsReply (bitmapsOf t.swift_receivers) (bitmapsOf t₀.swift_receivers) (out.map (·.1.id.val)) bitmap)
    (does : ∀ s' ms c, s' = { t₀ with queue := s'.queue, next_origin_seq := s'.next_origin_seq, stages := keptStages stages } →
      let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val t)
      let first := { settles input a (erase s') s'.tx_ready_pending out echoes hops none ends blocks bitmap with ops := ops }
      Arrived x.image a.target a.key.time_ns packet.flow progress
        { boardAfter input first i with stages := t.stages } ms c →
      replies .host input a (withStarts first i c ms) none)
    (echo : echoes = true → fix.marks a = packet.ecn_marked ∧ (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity a.payload.val).flow = packet.flow.val)
    (logged : Logged x x1 a ends (out.map (·.1)).toList)
    (trimmed : ∀ e, packets x a.payload.val = some e → (ends = some .Trimmed ↔ kindOf e.descriptor.kind = .roceTrimmed))
    (silenced : ends = some .Trimmed → echoes = false)
    (how : Releasing S SPRAY net) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have still := run.still there
  have kindN : (descriptor n).kind = .host := by rw [shape] at role; exact (Prod.mk.inj role).1.symm
  let i' : stage_index.HostStageSlot := { i with index := index }
  let s₁ : RustTime.image.HostState := { t₀ with stages := keptStages stages }
  -- What the counters keep.
  obtain ⟨-, C, table, -⟩ := noted (fixed := uncounted) (fun _ _ => rfl) counts
  obtain ⟨-, -, -, keys⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) counts
  have progressed : Progress t.stages.val (keptStages stages).val := C.same
  have gens : t₀.generators = t.generators := hears.senders
  have hears' : Reception net t s₁ := ⟨hears.senders, hears.selective, hears.received, hears.replies, progressed, hears.boards, hears.card⟩
  have finds : tableAt (reindexed x.hosts n.state_slot.val (some i')) n.state_slot.val = tableAt (indices x.hosts) n.state_slot.val := by
    unfold tableAt
    rw [reindexed_at, slot]
    exact congrArg some table
  have made' : ∀ r ∈ out, Made x a packet t s₁ r.1 echoes := by
    intro r is
    cases is
    have made : Made x a packet t t₀ _ echoes := made
    exact ⟨made.id, made.counter, made.mark, made.kind, made.flow⟩
  have pay : s'.next_payload_seq = t₀.next_payload_seq := by rw [row']
  have sel : s'.roce_selective = t₀.roce_selective := by rw [row']
  have gens' : s'.generators = t.generators := by rw [row']; exact gens
  have plans : s'.stages = keptStages stages := by rw [row']
  have boards' : scores s'.tcp_receivers = scores t.tcp_receivers := by rw [row']; exact hears.boards
  -- The starts.
  have host1 : (states x1.hosts)[n.state_slot.val]? = some s' := by
    rw [F.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp F.host).1]
  have slot1 : (indices x1.hosts)[n.state_slot.val]? = some i' := by
    have eq : indices x1.hosts = reindexed x.hosts n.state_slot.val (some i') := congrArg Prod.fst F.slots
    rw [eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot).1
  have shown1 : ∀ r ∈ out.map (·.1), r.id.val % image.nodes.length = a.target.val ∧
      t.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧ r.id.val / image.nodes.length < s'.next_payload_seq.val := by
    intro r is
    obtain ⟨⟨r, wakes'⟩, sentR, rfl⟩ := Option.map_eq_some_iff.mp (show out.map (·.1) = some r from is)
    have low : a.target.val < image.nodes.length := owner ▸ begin'.small _ mem
    have made := made' (r, wakes') sentR
    rw [made.id, show x.image.nodes.val.length = image.nodes.length from
      (congrArg (fun m : RustTime.image.SimulationImage => m.nodes.val.length) still.image).trans begin'.nodes, idOf_mod low, idOf_div low]
    have : s'.next_payload_seq.val = t.next_payload_seq.val + 1 := by rw [row']; exact made.counter
    exact ⟨rfl, Nat.le_refl _, by omega⟩
  have K : Keeps' t.roce_selective (boardOf x t i noCauses) (boardOf x1 s' i' causes) :=
    (inbound_keeps (b := boardOf x t i noCauses) counts).2.2.alike ⟨rfl, rfl, rfl, rfl⟩ ⟨gens', plans, rfl, congrArg tickersOf boards'⟩
  have old := supplied_start mem kindN begin'.nodes begin'.small begin'.lone sync still F.host slot
  have supplied := F.supplied old slot1 (by rw [gens']) K.table
    (by rw [row', show ({ s₁ with queue := s'.queue, next_origin_seq := s'.next_origin_seq } : RustTime.image.HostState).generators = t.generators from gens]
        exact fun g mem => (old.counted g mem).heard hears.selective)
    (K.unreleased old.unreleased) (by rw [gens', boards']; exact old.agrees) (keys keyed_none) fun r is _ => by
      rw [show x.image.nodes.val.length = image.nodes.length from (congrArg (fun m : RustTime.image.SimulationImage => m.nodes.val.length) still.image).trans begin'.nodes]
      exact (shown1 r is).2.2
  obtain ⟨c, ms, q, last, S⟩ := stages_started supplied own host1 slot1 (stage_releases act)
  have starts := (S.ends host1 slot1).released how still F.host (by rw [gens']) (F.paths.choosing still.choosing) F.net
  have stays : ∀ r ∈ out.map (·.1), packets shown r.id.val = packets x1 r.id.val := by
    intro r is
    refine S.holds.kept _ fun q inside eq => ?_
    have blank' := (S.holds.fresh q inside).1
    obtain ⟨m, _, _, enters⟩ := F.stock
    rw [show out.map (·.1) = some r from is] at enters
    rw [eq, enters.2] at blank'
    simp [added, StoreSpec.Map.put] at blank'
  let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
    (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val t)
  have line := answered_line F mem kindN owner sync live.1 call fun r is => ⟨(shown1 r is).1, (shown1 r is).2.1⟩
  have arrived : Arrived x.image a.target a.key.time_ns packet.flow progress
      { boardAfter input { settles input a (erase s') s'.tx_ready_pending out echoes hops none ends blocks bitmap with ops := ops } i with stages := t.stages } ms c := by
    refine ⟨stages, index, causes, ?_, ?_⟩
    · have senders : (boardAfter input { settles input a (erase s') s'.tx_ready_pending out echoes hops none ends blocks bitmap with ops := ops } i).senders = t.generators := gens'
      dsimp only
      rw [senders, ← own]; exact counts
    have := S.follows
    rw [F.net, own] at this
    have board := F.board (sentBits := sentBits) (marks := indices x.hosts) (first := { settles input a (erase s') s'.tx_ready_pending out echoes hops none ends blocks bitmap with ops := ops }) (i := i') (causes := causes)
      line (by rw [gens']) rfl rfl rfl rfl
    rw [← board] at this
    have same' : boardAfter input { settles input a (erase s') s'.tx_ready_pending out echoes hops none ends blocks bitmap with ops := ops } i' causes =
        { boardAfter input { settles input a (erase s') s'.tx_ready_pending out echoes hops none ends blocks bitmap with ops := ops } i with stages := keptStages stages, index := index, causes := causes } := by
      unfold boardAfter; rw [← plans]; rfl
    rwa [same'] at this
  refine received_ops (out := out) (SPRAY := SPRAY) (mark := some i') (ends := ends) listed returns run owned sync wf live mem owner shape role ran F stays
    target (own ▸ here) (by rw [row']; exact ⟨hears'.1, hears'.2, hears'.3, hears'.4, hears'.5, hears'.6, hears'.7⟩) (by rw [row']; exact pfc) (by rw [row']; exact tcp)
    (bitmap := bitmap) (by rw [row']; exact bits) (fun r is => by rw [row']; exact ⟨(made' r is).1, (made' r is).2, (made' r is).3, (made' r is).4, (made' r is).5⟩) fitting echo finds
    ⟨fun _ joins old v is => by
      have now : some index.stage_views = some v := by
        rw [← is]
        exact (congrArg (·.map fun i : stage_index.HostStageSlot => i.index.stage_views)
          (List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot).1 : (reindexed x.hosts n.state_slot.val (some i'))[n.state_slot.val]? = some i')).symm
      obtain rfl := Option.some.inj now
      have := counted_indexed counts (old i.index.stage_views (by simp only [othersOf, row, slot, Option.map_some]))
      change Viewed joins s'.generators.val.length s'.stages.val index.stage_views
      rw [gens', plans]
      exact this,
    (congrArg (·.map fun i : stage_index.HostStageSlot => i.index.receivers_by_flow)
      (List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot).1 : (reindexed x.hosts n.state_slot.val (some i'))[n.state_slot.val]? = some i')).trans
      (by simp only [othersOf, row, slot, Option.map_some]; exact congrArg some (counted_heard counts))⟩
    fun renewed minted sound echo' records plan => ?_
  exact staging (SPRAY := SPRAY) (reply := out.map (·.1)) (ops := ops) (echoes := echoes) (rows := rows)
    (req := none) (timer := none) owned ids distinct listed begin' sized run given buf held rest' sync wf live mem owner shape role
    ran F starts slot1 (by rw [gens']) empty batch wires rings
    renewed trivial (by rw [timers]; simp) (fun _ _ _ _ _ silent _ => data_effect other silent) minted paths sound echo' records
    (Eq.mpr (congrArg (fun plan => replies .host _ a (withStarts plan i' c ms) none) plan)
      (show replies .host _ a (withStarts { settles _ a (erase s') s'.tx_ready_pending out echoes hops (some i') ends blocks bitmap with ops := ops } i' c ms) none from
        does s' ms c (by rw [row']) arrived))
    logged (now := now) (names := names) (trimmed := trimmed) (silenced := silenced)

/-- With only a wake, the answer itself supplies the entire batch before the stage releases. -/
theorem received {S : Bool}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x w x1 shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children mid blank : Children} {t t₀ : RustTime.image.HostState} {packet : RustTime.image.PacketDescriptor}
    {out : Option (RustTime.image.PacketDescriptor × Bool)} {f : RustTime.image.FlowDescriptor} {echoes : Bool}
    {hops : Option Hops} {i : stage_index.HostStageSlot} {progress : scalar.InboundProgress}
    {stages : stage_index.ProbedTable (Option RustTime.image.CollectiveStage)} {index : stage_index.HostStageIndex}
    {causes : scalar.PendingCauses} {ends : Option scalar.ArrivalDisposition} {blocks : Option RustTime.image.SackReply}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (own : n.id = a.target) (call : a.kind = .RemoteArrival) (whole : x.local_node = none)
    (slot : (indices x.hosts)[n.state_slot.val]? = some i)
    (counts : scalar.record_inbound_progress (lentSenders t.generators) (lentStages t.stages) i.index packet.flow progress n.id
      noCauses = ok (.Ok (), lentSenders t.generators, stages, index, causes))
    (T : Taken x w n.state_slot.val packet t { t₀ with stages := keptStages stages } (some { i with index := index }))
    (incoming : S = true → ∃ e, packets x a.payload.val = some e ∧ e.descriptor = packet ∧ forward packet.kind = true)
    (sent : AnswerSent S x w x1 packet n a blank mid out)
    (act : scalar.host.TransitionState.activate_causes S x1 n a causes mid = ok (.Ok (), shown, children))
    (empty : blank.val = []) (other : (image.packetIdentity a.payload.val).kind ≠ .feedback)
    (target : flowOf x.image packet.flow = some f) (here : n.id = f.target) (named : packet.id = a.payload)
    (made : AnswerMade x a packet t t₀ echoes out) (fitting : ∀ r ∈ out, fits (factsOf r.1))
    (port : t₀.queue = t.queue ∧ t₀.in_service = t.in_service ∧ t₀.departed_packets = t.departed_packets ∧
      t₀.next_origin_seq = t.next_origin_seq)
    (hears : Reception net t { t₀ with stages := t.stages })
    (pfc : Moves t.pfc t₀.pfc a.payload.val (out.map (·.1.id.val)) hops)
    (tcp : Attaches t.tcp_receivers t₀.tcp_receivers (out.map (·.1.id.val)) blocks)
    (bits : bitmapsOf t₀.swift_receivers = bitmapsOf t.swift_receivers)
    (does : ∀ s' ms c, s' = { t₀ with queue := s'.queue, next_origin_seq := s'.next_origin_seq, stages := keptStages stages } →
      let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val t)
      let first := settles input a (erase s') s'.tx_ready_pending out echoes hops none ends blocks
      Arrived x.image a.target a.key.time_ns packet.flow progress
        { boardAfter input first i with stages := t.stages } ms c →
      replies .host input a (withStarts first i c ms) none)
    (echo : echoes = true → fix.marks a = packet.ecn_marked ∧ (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity a.payload.val).flow = packet.flow.val := by simp)
    (logged : Logged x w a ends [])
    (trimmed : ∀ e, packets x a.payload.val = some e → (ends = some .Trimmed ↔ kindOf e.descriptor.kind = .roceTrimmed))
    (silenced : ends = some .Trimmed → echoes = false := by simp)
    (how : Releasing S SPRAY net := by exact .inl rfl) (straight : S = SPRAY ∨ Unsteered net packet.flow := by exact .inl rfl) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have still := run.still there
  have kindN : (descriptor n).kind = .host := by rw [shape] at role; exact (Prod.mk.inj role).1.symm
  let i' : stage_index.HostStageSlot := { i with index := index }
  let s₁ : RustTime.image.HostState := { t₀ with stages := keptStages stages }
  -- The answer.
  have made' : ∀ r ∈ out, Made x a packet t s₁ r.1 echoes := by
    intro r is
    cases is
    have made : Made x a packet t t₀ _ echoes := made
    exact ⟨made.id, made.counter, made.mark, made.kind, made.flow⟩
  obtain ⟨s', row', F, sends, timers⟩ : ∃ s', s' = { s₁ with queue := s'.queue, next_origin_seq := s'.next_origin_seq } ∧
      Answering x x1 n.state_slot.val a t s' (out.map (·.1)) (wakes a out) (some i') ∧
      Sends a t.next_origin_seq s'.next_origin_seq blank mid out ∧ x1.superseded_timers = x.superseded_timers := by
    cases out with
    | none =>
      obtain ⟨rfl, rfl⟩ := sent
      refine ⟨s₁, rfl, T.silent whole named (by change _ ≤ t₀.next_payload_seq.val; rw [show t₀.next_payload_seq = _ from made]) port, rfl, T.timers⟩
    | some q =>
      obtain ⟨reply, ready⟩ := q
      obtain ⟨echoed, read, sent⟩ := sent
      exact sent_answer returns still.image.symm sync live.1 mem owner kindN own call whole T sent named (made' _ rfl)
        (echoed_back still.choosing read named incoming (made' _ rfl).flow) port
  have paths : ∀ r ∈ out.map (·.1), HasPath SPRAY x x1 r :=
    sent.steered listed run begin'.sprayer there live.1 call whole T incoming F named (fun r is => ⟨(made' r is).flow, (made' r is).kind⟩) straight
  obtain ⟨rows, batch, wires, rings⟩ := rows_of F.cursor sends
  exact started_reply (t₀ := t₀) (SPRAY := SPRAY) (out := out) (bitmap := none) (ends := ends)
    (hops := hops) (blocks := blocks) (echoes := echoes) owned ids distinct listed returns begin' sized
    run given buf held rest' sync wf live mem owner shape role ran own call slot counts row' F batch wires
    (fun row inside => ⟨(rings row inside).1, (rings row inside).2.1, .inl (rings row inside).2.2⟩)
    wakes_due (F.named image) timers paths act empty other target here made fitting hears pfc tcp bits does
    echo (sent.logged (T.whole.trans whole) T.store logged) trimmed silenced how

end

end DispatchProof.HostArm
