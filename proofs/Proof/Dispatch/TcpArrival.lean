import Proof.Dispatch.TcpReply
import Proof.Dispatch.AnswerFits
import Proof.Dispatch.TcpRoute

/-! # The TCP cases of a remote arrival

`tcp_data` is the whole arm for a TCP segment at its receiver, from the shipped
`host_remote_arrival` to the run: for every form of the host and packet stores, with or without
DCTCP and per-packet spraying. The stages that wait for the flow count the segment, and those that
are ready start in the same call. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-- The packet is a TCP segment. -/
def TcpData (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .TcpData header

/-- **What a TCP segment does to its host.** The receiver takes it and sends an acknowledgment, which is the plan `first`.
    The stages that wait for the flow count the bytes (`Arrived`), and those that are ready start. -/
def tcpDataReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet header i advance first ms c, Acknowledges (Brings sent) input a packet header i advance first timer ∧
      Arrived input.privateState.rest.net a.target a.key.time_ns packet.flow
        (.Segment header.sequence packet.size_bytes advance) (boardAfter input first i) ms c ∧
      plan = withStarts first i c ms

/-- **The state and the event fix the step of TCP data.** -/
theorem tcp_data_once {sent : Sent} {k input a plan plan' timer timer'} (one : tcpDataReplies sent k input a plan timer)
    (two : tcpDataReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := one
    obtain ⟨packet', header', i', advance', first', ms', c', takes', arrived', rfl⟩ := two
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Acknowledges.once (fun _ _ _ a b => a.once b) takes takes'
    obtain ⟨rfl, rfl⟩ := arrived.once arrived'
    exact ⟨rfl, rfl⟩

/-- **Each TCP receiver of the image is at the target of its flow.** The validator refuses a receiver at another host. -/
def Aimed (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ m ∈ image.nodes, m.kind = .host → ∀ s, net.host_states.val[m.stateSlot]? = some s → ∀ r ∈ (tcpRows s.tcp_receivers).val,
    ∀ f, flowOf net r.flow = some f → f.target.val = m.id

/-- The receivers of a reached host are those of the image. -/
theorem Aimed.here {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust} (aimed : Aimed image net)
    (still : Still net x) {m : NodeDescriptor} (mem : m ∈ image.nodes) (kind : m.kind = .host) {s : RustTime.image.HostState}
    (host : (states x.hosts)[m.stateSlot]? = some s) {r : RustTime.image.TcpReceiverState} (inside : r ∈ (tcpRows s.tcp_receivers).val)
    {f : RustTime.image.FlowDescriptor} (found : flowOf net r.flow = some f) : f.target.val = m.id := by
  have replies := congrArg (·[m.stateSlot]?) still.replies
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at replies
  cases first : net.host_states.val[m.stateSlot]? with
  | none => rw [first] at replies; cases replies
  | some s0 =>
  rw [first] at replies
  have same := (List.cons.inj (Prod.mk.inj (Option.some.inj replies)).1).1
  have there : (r.flow, r.ack_size_bytes) ∈ (receiversOf s).tcp.map fun r => (r.flow, r.ack_size_bytes) := List.mem_map_of_mem inside
  rw [same] at there
  obtain ⟨r0, inside', eq⟩ := List.mem_map.mp there
  exact aimed m mem kind s0 first r0 inside' f (by rw [show r0.flow = r.flow from congrArg Prod.fst eq]; exact found)

/-- **The two receivers of a TCP segment.** The host asks its SACK table first. `SACK` says that the table has a receiver of the flow. -/
theorem tcp_data_called {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.TcpDataHeader} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (kind : e.descriptor.kind = .TcpData header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    ∃ flow SACK, scalar.image_flow x.image e.descriptor.flow = ok (.Ok flow) ∧
      (∀ s, (states x.hosts)[node.state_slot.val]? = some s → sacked s.tcp_receivers e.descriptor.flow false = SACK) ∧
      scalar.host.TransitionState.tcp_data_with SPRAY flow.dctcp SACK x node a e.descriptor header blank = ok (.Ok (), y, out) := by
  obtain ⟨flow, route, ⟨hit, run⟩ | ⟨miss, _, run⟩⟩ := tcp_data_routed store stored kind run
  · exact ⟨flow, true, route, fun s host => sacked_probe whole host hit, sack_data kind route run⟩
  · exact ⟨flow, false, route, fun s host => sacked_probe whole host miss, run⟩

/-- A data packet addressed to a TCP receiver has positive size. Supplied by
    the validator's ownership check and the sender's minimum segment size. -/
def NonemptySegments (net : image.SimulationImage) (fits : SwitchArm.Facts → Prop) : Prop :=
  ∀ t, Given net t ∨ fits t → t.kind = .data →
    ∀ s ∈ net.host_states.val, ∀ r ∈ (tcpRows s.tcp_receivers).val, r.flow = t.flow → 1 ≤ t.size.val

/-- A reached receiver has the flow of a receiver in the first image. -/
theorem NonemptySegments.here {net : image.SimulationImage} {fits : SwitchArm.Facts → Prop} (segments : NonemptySegments net fits)
    {x : Rust} (still : Still net x) {t : SwitchArm.Facts} (known : Given net t ∨ fits t) (data : t.kind = .data)
    {slot : Nat} {s : image.HostState} (host : (states x.hosts)[slot]? = some s) {r : image.TcpReceiverState}
    (inside : r ∈ (tcpRows s.tcp_receivers).val) (flow : r.flow = t.flow) : t.size ≠ 0#u64 := by
  have replies := congrArg (·[slot]?) still.replies
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, host, Option.map_some] at replies
  obtain ⟨s0, first, fixed⟩ := Option.map_eq_some_iff.mp replies.symm
  have there : (r.flow, r.ack_size_bytes) ∈ (receiversOf s).tcp.map fun r => (r.flow, r.ack_size_bytes) :=
    List.mem_map_of_mem inside
  rw [← (List.cons.inj (Prod.mk.inj fixed).1).1] at there
  obtain ⟨r0, mem, eq⟩ := List.mem_map.mp there
  have pos := segments t known data s0 (List.mem_of_getElem? first) r0 mem ((congrArg Prod.fst eq).trans flow)
  intro zero
  simp [zero] at pos

/-- **The arm for a TCP segment.** -/
theorem tcp_data {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (begin' : Starting SPRAY image net course fix.identity reached) (aimed : Aimed image net) (segments : NonemptySegments net fits)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (includes : ∀ {input a plan timer}, tcpDataReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival TcpData := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, stored, kind'⟩ := case
  have still := run.still there
  have kindN : NodeKind.host = (descriptor n).kind := (Prod.mk.inj role).1
  obtain ⟨flow, SACK, route, asked, ran⟩ := tcp_data_called real.whole real.store stored kind' ran
  obtain ⟨w, x1, mid, s, s₁, i, stages, index, causes, position, r, r', advance, id, count, total, cursor, echoed, table, receivers, found,
    reply, blocks, does⟩ := tcp_received real.whole real.store (hosted_by kindN) asked (fun _ {_ _ _ _} host slot first item =>
      segments.here still (run.fits there _ _ (identity_whole stored (by rw [kind']; simp [kindOf])))
        (by rw [show (factsOf e.descriptor).kind = kindOf e.descriptor.kind from rfl, kind']; rfl)
        host (List.mem_of_getElem? item) (receiver_named still host slot first item)) ran
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have whole : kindOf e.descriptor.kind ≠ .roceTrimmed := by rw [kind']; simp [kindOf]
  obtain ⟨brought', mark⟩ := brought run there live.1 call stored
  have packet := listed.packet (run.known there _ _ (identity_whole stored whole))
  have data : (image.packetIdentity a.payload.val).kind = .data := by rw [packet]; simp [factsOf, kind', kindOf]
  obtain ⟨nodes, many, minted⟩ := does.minted
  have row := does.row
  have called := receiver_named still does.taken.host does.slot does.first does.receiver
  have here : n.id = flow.target := UScalar.eq_of_val_eq (Aimed.here aimed still mem kindN.symm does.taken.host
    (List.mem_of_getElem? does.receiver) (by rw [called]; unfold flowOf; rw [← still.image, route]; rfl)).symm
  have ack : (acknowledgment flow.dctcp e.descriptor header.sent_time_ns r' id).kind = .TcpAck _ := rfl
  obtain ⟨sameId, sameFlow, sameMark, answer, unedged, undated⟩ := does.answers.kept ack
  refine received (SPRAY := SPRAY) owned ids distinct listed returns begin' (fun t => (sized t).2) run given buf held
    rest' sync wf live mem owner rfl role ran' own call real.whole does.slot does.tallies (t₀ := s₁) (hops := none) (echoes := flow.dctcp)
    (out := some (reply, s.in_service.isNone && !s.tx_ready_pending)) (blocks := blocks)
    does.taken (fun _ => ⟨e, stored, rfl, by rw [kind']; rfl⟩) ⟨_, fun _ => does.echo, does.sent⟩ does.act empty (by rw [data]; simp) (by unfold flowOf; rw [route]; rfl) here named
    ⟨by rw [sameId, ← own, ← many]; exact DispatchProof.made minted, by rw [row]; exact does.counts.2.2, sameMark, answer, sameFlow⟩ (fun q is => ?fits)
    (by rw [row]; exact ⟨rfl, rfl, rfl, rfl⟩) (((show { s₁ with stages := s.stages } = s₁ by rw [row]) ▸ does.hears net)) (by change _ = _; rw [row])
    (by rw [row]; change Attaches _ _ (some reply.id.val) _; rw [sameId]; exact does.attaches) (by rw [row])
    (fun s' ms c after => ?step) (fun _ => ⟨mark, data, by rw [packet]; rfl⟩)
    (ends := some .Delivered) (logged := ⟨e, stored, does.wrote⟩) (trimmed := delivered_whole stored whole)
  case step =>
    intro input first arrived
    have took := tcp_acknowledges (sentBits := sentBits) (s' := { s' with stages := s.stages }) does own brought' kind' route
      (by rw [after, row])
    exact includes ⟨e.descriptor, header, i, advance, _, ms, c, took, arrived, rfl⟩
  case fits =>
    cases is
    refine (does.hears net).sized_answer_fits sized run there does.taken.host stored (by rw [kind']; rfl) answer sameFlow
      (by rw [undated]; nofun) (by rw [kind']; cases does.answers <;> rfl) (base := (acknowledgment flow.dctcp e.descriptor header.sent_time_ns r' id).size_bytes) ?_ (does.answers.sized does.receives)
      (by have no : nsccAck true reply.kind = false := by cases does.answers <;> rfl
          rw [no]; nofun) (by rw [unedged]; nofun)
    refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, .head _, List.mem_map.mpr ⟨r', ?_, ?_⟩⟩)
    · change r' ∈ (tcpRows s₁.tcp_receivers).val
      rw [does.rows]
      exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp does.receiver).1)
    · rw [does.receives.rows.2.1, called, sameFlow]; rfl

end DispatchProof.HostArm
