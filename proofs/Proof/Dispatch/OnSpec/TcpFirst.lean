import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.Occurs
import Proof.Dispatch.TcpPrepared
import Proof.Dispatch.TcpAckSpec
import Proof.Tcp.Initial

/-! # The first segment of a TCP sender -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **The first segment of a TCP sender.** The packet of the image is the reserved send of the specification
    (`reservation`), at its time and with all the bytes that one segment can carry. The sender counts it (`advance`),
    fills the rest of its window (`BatchResult`) and arms its timer (`install`). No other sender changes. `Sources` is the step of the handler, which fixes the rest of `plan`: the place of the
    segments in the queue, the wake-up and the record of sent segments. -/
def TcpFirst (net : image.SimulationImage) (brings : Raw → Seen) (marks : Mark) (carried : Nat → Nat → Option Hops) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (time : Option Nat) (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (position : Usize)
    (g : image.FlowGeneratorState) (s t u : TcpProof.Host.Sender) (n f count nodes emitted : U64)
    (tm : Option image.TcpTimerState) (ps : TcpProof.Host.Packets) (ready : Option event.PayloadId) (plan : Plan HostArm.Kept),
    let source : TcpProof.Host.Source := { node := a.target, nodes := nodes, flow := packet.flow, now := a.key.time_ns }
    let first := TcpProof.Host.stored (TcpProof.Host.blocked g count n) t
    brings a = some (time, packet) ∧ packet.kind = .TcpData header ∧
    k.state.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧ g.kind = .Tcp s ∧
    TcpProof.Host.reservation g s packet header a.key.time_ns ∧
    packet.size_bytes.val = min s.mss_bytes.val (s.total_bytes.val - s.next_sequence.val) ∧
    t = TcpProof.Host.advance s n f packet.id ∧ count.val = g.packets_emitted.val + 1 ∧
    n.val = s.next_sequence.val + packet.size_bytes.val ∧ f.val = s.bytes_in_flight.val + packet.size_bytes.val ∧
    nodes.val = net.nodes.val.length ∧
    TcpProof.Host.BatchResult source t k.state.next_payload_seq count none true u plan.rest.state.next_payload_seq emitted ps ∧
    tm.map TcpProof.Host.clock = TcpProof.Host.install source u false ∧
    plan.join.stays = true ∧ plan.join.fresh = ps.val.map (·.id.val) ∧ plan.ops = TcpSend.issues a tm ready ∧
    plan.rest.state.generators.val = k.state.generators.val.set position.val
      (TcpProof.Host.planned first (TcpProof.Host.armed u tm) emitted false) ∧
    (∃ b, Sources input a { packet with ecn_marked := marks a } b ∧
      plan = inject input a { packet with ecn_marked := marks a } (carried a.payload.val a.target.val) b) ∧
    Follows input a mark seq plan res

/-- **The first segment of each TCP sender of a run is a step of the specification.** The other sources have rows of
    their own. -/
theorem tcp_first {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → Option Hops} {a : Raw}
    {seq : Nat} {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {time : Option Nat}
    {d : image.PacketDescriptor} {b : Born} {header : image.TcpDataHeader} {position : Usize} (now : Occurs net input.privateState.rest)
    (came : brings a = some (time, d)) (does : Sources input a { d with ecn_marked := marks a } b) (kind : d.kind = .TcpData header)
    (found : input.privateState.rest.finds d.flow (some position))
    (is : plan = inject input a { d with ecn_marked := marks a } (carried a.payload.val a.target.val) b)
    (follows : Follows input a mark seq plan res) : TcpFirst net brings marks carried a mark seq input res := by
  subst is
  have source := does
  cases does with
  | preloaded alone =>
    obtain ⟨i, at', ran⟩ := alone
    obtain ⟨i', at2, ran'⟩ := found
    obtain rfl := Option.some.inj (at'.symm.trans at2)
    cases (Prod.mk.inj (same (ran.symm.trans ran'))).1
  | constant _ plain => exact absurd kind (plain _)
  | @tcp header position g g1 g2 nodes cursor v1 v2 seeded sent plan generators ready found kind generator first seeds size prepares records stored head =>
    have ⟨s, tcp⟩ : ∃ s, g.kind = .Tcp s := by
      unfold scalar.tcp.initial at first
      cases is : g.kind with
      | Tcp t => exact ⟨t, rfl⟩
      | _ => simp [is] at first
    have T := ((TcpCounts.counted_tcp tcp).mp (now.counted g (List.mem_of_getElem? generator))).1
    obtain ⟨reserved, whole, count, n, f, rfl, counts, _, bytes, flight, valid⟩ := TcpProof.Host.initial_sent tcp T.valid T.sent first
    obtain ⟨u, emitted, batch, clocks, rfl, _, _⟩ := TcpPrepared.planned_spec rfl rfl valid (by simp) prepares
    rw [now.image] at size
    exact ⟨time, d, header, position, g, s, _, u, n, f, count, nodes, emitted, plan.timer, plan.packets, ready, _, came, kind, generator,
      now.named found.choose_spec.1 found.choose_spec.2 generator, tcp, reserved, whole, rfl, counts, bytes, flight, size, (by exact batch), clocks,
      rfl, rfl, rfl, stored, ⟨_, source, rfl⟩, follows⟩

end DispatchProof.OnSpec
