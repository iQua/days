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
      Arrived input.privateState.rest.net a.target a.key.time_ns input.privateState.rest.state.roce_selective packet.flow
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

/-- **The arm for a TCP segment.** -/
theorem tcp_data {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (begin' : Starting SPRAY image net course fix.identity reached)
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
  obtain ⟨flow, route, here, ran⟩ := tcp_data_routed real.store stored kind' ran
  obtain ⟨w, x1, mid, s, s₁, i, stages, index, causes, position, r, r', advance, id, count, total, cursor, echoed, does⟩ :=
    tcp_received real.whole real.store ran
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  obtain ⟨brought', mark⟩ := brought run there live.1 call stored
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have packet := listed.packet identity
  have data : (image.packetIdentity a.payload.val).kind = .data := by rw [packet]; simp [factsOf, kind', kindOf]
  obtain ⟨nodes, many, minted⟩ := does.minted
  have row := does.row
  refine received (SPRAY := SPRAY) owned ids distinct listed returns begin' (fun t => (sized t).2) run given buf held
    rest' sync wf live mem owner rfl role ran' own call real.whole does.slot does.tallies (t₀ := s₁) (hops := none) (echoes := flow.dctcp)
    (out := some (acknowledgment flow.dctcp e.descriptor header.sent_time_ns r' id, s.in_service.isNone && !s.tx_ready_pending))
    does.taken ⟨_, does.sent⟩ does.act empty (by rw [data]; simp) (by unfold flowOf; rw [route]; rfl) here named
    ⟨by rw [← own, ← many]; exact DispatchProof.made minted, by rw [row]; exact does.counts.2.2, rfl, rfl, rfl⟩ (fun q is => ?fits)
    (by rw [row]; exact ⟨rfl, rfl, rfl, rfl⟩) (((show { s₁ with stages := s.stages } = s₁ by rw [row]) ▸ does.hears net)) (by change _ = _; rw [row])
    (fun s' ms c after => ?step) (fun _ => ⟨mark, data, by rw [packet]; rfl⟩)
    (ends := some .Delivered) (logged := fun _ => ⟨e, stored, does.wrote⟩)
  case step =>
    intro input first arrived
    have took := tcp_acknowledges (sentBits := sentBits) (s' := { s' with stages := s.stages }) does own brought' kind' route
      (by rw [after, row])
    refine includes ⟨e.descriptor, header, i, advance, _, ms, c, took, ?_, ?_⟩
    · have sel : s₁.roce_selective = s.roce_selective := by rw [row]
      rw [sel] at arrived; exact arrived
    · rfl
  case fits =>
    cases is
    refine (does.hears net).answer_fits sized run there does.taken.host stored (by rw [kind']; rfl) rfl rfl ?_ nofun
    have called := receiver_named (run.still there) does.taken.host does.slot does.first does.receiver
    refine List.mem_append_left _ (List.mem_flatten.mpr ⟨_, .head _, List.mem_map.mpr ⟨r', ?_, ?_⟩⟩)
    · rw [row]
      have table : (Slice.set s.tcp_receivers position r').val = s.tcp_receivers.val.set position.val r' := by simp
      change r' ∈ (Slice.set s.tcp_receivers position r').val
      rw [table]
      exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp does.receiver).1)
    · rw [(received_fixed does.receives).1, called]; rfl

end DispatchProof.HostArm
