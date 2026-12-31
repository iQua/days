import Proof.Dispatch.BbrSource
import Proof.Dispatch.OnSpec.TcpTimeout
import Proof.Dispatch.TcpPrepared
import Proof.Dispatch.TcpAckSpec
import Proof.Tcp.Initial

/-! # The first segment of a TCP sender -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The reserved segment advances the TCP counters before the first SACK window. Its sender cannot
    have an armed clock while the reserved send is pending. The segment leaves the scoreboard in order. -/
private theorem first_inputs {net : image.SimulationImage} {k : HostArm.Kept} {src : scalar.tcp.Source}
    {position : Usize} {g : image.FlowGeneratorState} {s : image.TcpGenerator} {count n f v : U64} {id : event.PayloadId}
    {charged : alloc.vec.Vec image.FlowGeneratorState} (now : Occurs net k)
    (at' : k.state.generators.val[position.val]? = some g) (own : g.flow = src.flow) (tcp : g.kind = .Tcp s)
    (on : sacked k.state.tcp_receivers src.flow true = true) (waits : g.next_emission.status = .Scheduled)
    (grows : s.next_sequence.val ≤ n.val) (valid : TcpProof.Host.Valid (TcpProof.Host.advance s n f id))
    (stored : charged.val = k.state.generators.val.set position.val
      (TcpProof.Host.stored (TcpProof.Host.blocked g count n) (TcpProof.Host.advance s n f id))) :
    ∃ rows, rows.gen = TcpProof.Host.stored (TcpProof.Host.blocked g count n) (TcpProof.Host.advance s n f id) ∧
      rows.tcp = TcpProof.Host.advance s n f id ∧
      Sack.StepInputs src { k.state with generators := charged, sourced_packets := v } position .Start rows none := by
  have idle : Sack.deadline s = none := by
    obtain ⟨x, slot, h, still, host, state, _⟩ := now
    rw [state] at at'
    have issued := at_host still.issued host g (List.mem_of_getElem? at')
    unfold Sack.deadline
    cases clock : s.active_timer with
    | none => rfl
    | some e => exact absurd waits ((issued s tcp).2.2 e clock).1
  have old := ((TcpCounts.counted_tcp tcp).mp (now.counted _ (List.mem_of_getElem? at'))).1.valid
  obtain ⟨rows, _, kind, pre⟩ := now.boards.takes (src := src) (input := .Start) on at' own tcp old idle
  rw [idle] at pre
  let t := TcpProof.Host.advance s n f id
  let first := TcpProof.Host.stored (TcpProof.Host.blocked g count n) t
  refine ⟨{ rows with gen := first, tcp := t }, rfl, rfl, ?_, own, rfl, pre.mode, pre.entries, pre.first, ?_, idle, valid.flight, ?_, rfl⟩
  · change charged.val[position.val]? = some first
    rw [stored, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
  · exact rep_grown (s := s) (t := t) (kind ▸ pre.valid) valid.sent grows rfl
  · have room := pre.capacity
    rw [kind] at room
    exact room

/-- **The first segment of a TCP sender.** The packet of the image is the reserved send of the specification
    (`reservation`), at its time and with all the bytes that one segment can carry. The sender counts it (`advance`),
    fills the rest of its window and arms its timer. A plain sender uses `BatchResult` and `install`. A sender with
    a scoreboard uses `Sack.Written` and leaves the plain ledger alone. A sender with BBR makes the step `.Start` of its rows. No other sender changes. `Sources` fixes
    the positions of the segments in the queue, the wake-up and the record of sent segments. -/
def TcpFirst (net : image.SimulationImage) (brings : Raw → Seen) (marks : Mark) (carried : Carried) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (time : Option Nat) (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (position : Usize)
    (g : image.FlowGeneratorState) (s t : TcpProof.Host.Sender) (n f count nodes : U64)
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
    (((sacked k.state.tcp_receivers packet.flow true = false ∧ ∃ u emitted,
        TcpProof.Host.BatchResult source t k.state.next_payload_seq count none true u plan.rest.state.next_payload_seq emitted ps ∧
        tm.map TcpProof.Host.clock = TcpProof.Host.install source u false ∧
        plan.rest.state.generators.val = k.state.generators.val.set position.val
          (TcpProof.Host.planned first (TcpProof.Host.armed u tm) emitted false)) ∨
      (sacked k.state.tcp_receivers packet.flow true = true ∧
        ∃ (charged : alloc.vec.Vec image.FlowGeneratorState) (v : U64) (rows : Sack.StepRows) (step : scalar.sack.Step)
          (o : Sack.Output) (kept : Option image.TcpTimerState),
          let h := { k.state with generators := charged, sourced_packets := v }
          charged.val = k.state.generators.val.set position.val first ∧ v.val = k.state.sourced_packets.val + 1 ∧
          rows.gen = first ∧ rows.tcp = t ∧ Sack.StepInputs source h position .Start rows none ∧
          Sack.Written source h position .Start rows none step plan.rest.state o kept ∧
          step.plan.packets = ps ∧ step.plan.timer = tm ∧ plan.rest.segments = k.segments ∧
          plan.rest.state.generators.val = k.state.generators.val.set position.val o.gen)) ∧ plan.ops = TcpSend.issues a tm ready ∨
      (WithBbr (scores k.state.tcp_receivers) packet.flow ∧
        ∃ (charged : alloc.vec.Vec image.FlowGeneratorState) (v : U64) (rows : BbrProof.Host.Rows) (step : scalar.host.bbr.Step),
          let h := { k.state with generators := charged, sourced_packets := v }
          charged.val = k.state.generators.val.set position.val first ∧ v.val = k.state.sourced_packets.val + 1 ∧
          rows.gen = first ∧ rows.tcp = t ∧ BbrProof.Host.At source h position rows ∧
          scalar.host.bbr.step source h position .Start = ok (.Ok step, plan.rest.state) ∧
          step.plan.packets = ps ∧ step.plan.timer = tm ∧ plan.rest.segments = k.segments ∧
          plan.ops = TcpSend.issues a tm ready ++ step.departure.toList)) ∧
    plan.join.stays = true ∧ plan.join.fresh = ps.val.map (·.id.val) ∧
    (∃ b, Sources input a { packet with ecn_marked := marks a } b ∧
      plan = inject input a { packet with ecn_marked := marks a } (carried a.payload.val a.target.val) b) ∧
    Follows input a mark seq plan res

/-- **The first segment of each TCP sender of a run is a step of the specification.** The other sources have rows of
    their own. -/
theorem tcp_first {net : image.SimulationImage} {brings : Raw → Seen} {marks : Mark} {carried : Carried} {a : Raw}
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
  | @tcp header position g g1 g2 nodes cursor v1 v2 seeded sent plan generators ready found kind bare free generator first seeds size prepares records stored head =>
    obtain ⟨_, s, _, tcp, _⟩ := first_charged first
    have T := ((TcpCounts.counted_tcp tcp).mp (now.counted g (List.mem_of_getElem? generator))).1
    obtain ⟨reserved, whole, count, n, f, rfl, counts, _, bytes, flight, valid⟩ := TcpProof.Host.initial_sent tcp T.valid T.sent first
    obtain ⟨u, emitted, batch, clocks, rfl, _, _⟩ := TcpPrepared.planned_spec rfl rfl valid (by simp) prepares
    rw [now.image] at size
    exact ⟨time, d, header, position, g, s, _, n, f, count, nodes, plan.timer, plan.packets, ready, _, came, kind, generator,
      now.named found.choose_spec.1 found.choose_spec.2 generator, tcp, reserved, whole, rfl, counts, bytes, flight, size,
      .inl ⟨.inl ⟨bare, u, emitted, (by exact batch), clocks, stored⟩, rfl⟩, rfl, rfl, ⟨_, source, rfl⟩, follows⟩
  | @sack header position g g1 nodes v charged step host ready found kind on free generator first size stored steps head =>
    obtain ⟨waits, s, _, tcp, _⟩ := first_charged first
    have own := now.named found.choose_spec.1 found.choose_spec.2 generator
    have T := ((TcpCounts.counted_tcp tcp).mp (now.counted g (List.mem_of_getElem? generator))).1
    obtain ⟨reserved, whole, count, n, f, rfl, counts, sourced, bytes, flight, valid⟩ := TcpProof.Host.initial_sent tcp T.valid T.sent first
    obtain ⟨rows, gen, sender, pre⟩ := first_inputs (src := ⟨a.target, nodes, d.flow, a.key.time_ns⟩) (v := v)
      now generator own tcp on waits (by rw [bytes]; exact Nat.le_add_right ..) valid stored
    obtain ⟨o, kept, written⟩ := Sack.start_spec pre steps
    have set : host.generators.val = input.privateState.rest.state.generators.val.set position.val o.gen := by
      rw [written.frame]
      change (charged.set position o.gen).val = _
      rw [alloc.vec.Vec.set_val_eq, stored, List.set_set]
    rw [now.image] at size
    exact ⟨time, d, header, position, g, s, _, n, f, count, nodes, step.plan.timer, step.plan.packets, ready, _, came, kind,
      generator, own, tcp, reserved, whole, rfl, counts, bytes, flight, size, .inl ⟨.inr ⟨on, charged, v, rows, step, o, kept,
        stored, sourced, gen, sender, pre, written, rfl, rfl, rfl, set⟩, rfl⟩, rfl, rfl, ⟨_, source, rfl⟩, follows⟩
  | @paced header position g g1 nodes v charged step host ready found kind on generator first size mine stored steps leaves head =>
    obtain ⟨_, s, _, tcp, _⟩ := first_charged first
    have own := now.named found.choose_spec.1 found.choose_spec.2 generator
    have counted := now.counted g (List.mem_of_getElem? generator)
    have T := ((TcpCounts.counted_tcp tcp).mp counted).1
    obtain ⟨_, rows, _, _, _, gen, _, _, _, _, _, W, _⟩ := paced_went generator first mine stored steps counted now.agreed
    obtain ⟨reserved, whole, count, n, f, rfl, counts, sourced, bytes, flight, valid⟩ := TcpProof.Host.initial_sent tcp T.valid T.sent first
    have sender := image.FlowGeneratorKind.Tcp.inj (W.rows.kind.symm.trans (congrArg (·.kind) gen))
    rw [now.image] at size
    exact ⟨time, d, header, position, g, s, _, n, f, count, nodes, step.plan.timer, step.plan.packets, ready, _, came, kind,
      generator, own, tcp, reserved, whole, rfl, counts, bytes, flight, size, .inr ⟨on, charged, v, rows, step,
        stored, sourced, gen, sender, W.rows, steps, rfl, rfl, rfl, rfl⟩, rfl, rfl, ⟨_, source, rfl⟩, follows⟩

end DispatchProof.OnSpec
