import Proof.Dispatch.Arrival
import Proof.Dispatch.HostBorrow

/-! # The pacing tick of a queue pair

Go-back-N, selective RoCE, HPCC and Swift share one handler, `host_pair_timer`. A tick
is the transport's own step on its sender (`pair.tick`). The rest is the host's part: it
lends the pair, sends the timers, queues the packet that the step sends, and stores it.
`pair_ticked` and `pair_stored` say so for all four, in every shape of the host store. -/

namespace DispatchProof.PairTick

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick HostArm

/-- What the tick `step` leaves in the port: its timers go out first, then the packet,
    if it sends one, departs. -/
def Sent (look : Look) (parent : event.Event) (step : scalar.host.pair.Tick)
    (port after : scalar.HostPort) (before out : Children) : Prop :=
  ∃ cursor mid, scalar.qp.timers parent.target parent parent.payload step.tick_ns step.timer_ns
      port.next_origin_seq before = ok (.Ok (), cursor, mid) ∧
    match step.data with
    | none => after = { port with next_origin_seq := cursor } ∧ out = mid
    | some data => Departs look parent data true none { port with next_origin_seq := cursor } after mid out

/-- **What the pacing tick of a queue pair does to the Scalar state before the packet
    store is written**, for all four transports. The token names the flow's first pair,
    and only its host changes. The transport's own step `tick` sees the pair's part of
    that host and nothing else, and the port is as `Sent` says. -/
theorem pair_ticked {PAIR : U8} {HPCC : Bool} {x y : Rust} {node : image.NodeDescriptor}
    {parent : event.Event} {packet : image.PacketDescriptor} {before out : Children}
    {rows rows' : scalar.host.RoceRows} {sent : Option image.PacketDescriptor} {look : Look}
    (whole : x.local_node = none) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (run : scalar.host.pair.TransitionState.pair_tick PAIR HPCC x node parent packet rows before =
      ok (.Ok sent, y, rows', out)) :
    ∃ s i position g back full count step g' seq sourced pfc selective port,
      Lent x node.state_slot.val packet.flow position s i g back ∧ count.val = x.image.nodes.val.length ∧
      scalar.host.pair.tick PAIR HPCC
        { network := x.image, full := full, node := node.id, node_count := count, parent := parent
          flow := packet.flow, position := position }
        g s.next_payload_seq s.sourced_packets s.pfc s.roce_selective rows =
          ok (.Ok step, g', seq, sourced, pfc, selective, rows') ∧
      sent = step.data ∧ Sent look parent step (view s g x.packets).port port before out ∧
      y = back (.Ok (some (position, { generator := g', next_payload_seq := seq, sourced_packets := sourced
                                       pfc := pfc, selective := selective, port := port }))) := by
  unfold scalar.host.pair.TransitionState.pair_tick at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok o =>
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨h, i, g, L, rfl⟩ := lent whole source
  obtain ⟨n, convert, run⟩ := bound run
  obtain ⟨count, read, run⟩ := bound run
  obtain ⟨⟨r2, g', seq, sourced, pfc, selective, rows1⟩, ticked, run⟩ := bound run
  cases r2 with
  | Err e =>
    simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok step =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r3, cursor, mid⟩, timers, run⟩ := bound run
  cases r3 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  dsimp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch] at run
  try simp only [bind_ok] at run
  try dsimp only at run
  have size := Arrival.node_count convert read
  rw [owner] at timers
  cases data : step.data with
  | none =>
    simp only [data] at run
    cases same run
    exact ⟨h, i, position, g, back, full, count, step, g', seq, sourced, pfc, selective, _, L, size, ticked,
      data.symm, ⟨cursor, _, timers, by simp [data]⟩, rfl⟩
  | some d =>
    simp only [data] at run
    obtain ⟨⟨r4, after, all⟩, leave, run⟩ := bound run
    cases r4 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    dsimp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch] at run; try simp only [bind_ok] at run
    have went := departs (look := look)
      (port := { (view h g x.packets).port with next_origin_seq := cursor }) owner reads leave
    have joined : { after with packets := (view h g x.packets).port.packets
                               in_service := (view h g x.packets).port.in_service } = after := by
      have a := went.packets
      have b := went.busy
      dsimp only at a b
      rw [← a, ← b]
    rw [joined] at run
    cases same run
    exact ⟨h, i, position, g, back, full, count, step, g', seq, sourced, pfc, selective, after, L, size, ticked,
      data.symm, ⟨cursor, mid, timers, by simpa [data] using went⟩, rfl⟩

/-- A parked pair leaves the port as it is. -/
theorem parked_sent {look : Look} {parent : event.Event} {port after : scalar.HostPort}
    {before out : Children} (went : Sent look parent scalar.host.pair.PARKED port after before out) :
    after = port ∧ out = before := by
  obtain ⟨cursor, mid, timers, rest⟩ := went
  unfold scalar.host.pair.PARKED at timers rest
  unfold scalar.qp.timers at timers
  cases same timers
  exact rest

/-- The two closures by which the tick reads its flow's data class. -/
abbrev gateClass (HPCC : Bool) :=
  scalar.host.pair.go_back_n.closure.Insts.CoreOpsFunctionFnOnceTupleResultU8ExecutionError HPCC
abbrev paceClass (HPCC : Bool) :=
  scalar.host.pair.go_back_n.closure_1.Insts.CoreOpsFunctionFnOnceTupleResultU8ExecutionError HPCC

/-- **The Go-back-N step.** A closed link commits the park and sends nothing. An open
    link runs `qp::pace`, whose timers and packet are the step's. -/
theorem go_back_n_ticked {HPCC : Bool} {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState}
    {next seq v sourced : U64} {link pfc : Option image.HostPfcState} {rows rows' : scalar.host.RoceRows}
    {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.go_back_n HPCC c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows')) :
    ∃ roce controller due g1, g.kind = .Roce roce ∧ scalar.pfc.host.armed c.parent c.flow g = ok (.Ok ()) ∧
      scalar.pfc.host.activate c.parent c.flow c.full roce = ok (controller, due) ∧
      ((∃ blocked, scalar.host.link_gate HPCC (gateClass HPCC) link c.position g due (c.network, c.flow) =
            ok (.Ok (some blocked), pfc, g1) ∧
          step = scalar.host.pair.PARKED ∧ g' = g1 ∧ seq = next ∧ sourced = v) ∨
        (scalar.host.link_gate HPCC (gateClass HPCC) link c.position g due (c.network, c.flow) =
            ok (.Ok none, pfc, g1) ∧
          ∃ paced roce', scalar.qp.pace (paceClass HPCC) g1 due next v c.node c.node_count c.parent c.flow
              c.network.stop_time_ns (c.network, c.flow) = ok (.Ok paced, g', roce', seq, sourced) ∧
            step.tick_ns = paced.tick_ns ∧ step.timer_ns = paced.timer_ns ∧
            match paced.emission with
            | none => step.data = none
            | some e => ∃ data, scalar.qp.data c.flow c.parent.key.time_ns e = ok data ∧ step.data = some data)) := by
  unfold scalar.host.pair.go_back_n at run
  obtain ⟨r1, armed, run⟩ := bound run
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases kind : g.kind with
  | Roce roce =>
    simp only [kind] at run
    obtain ⟨snap, _, run⟩ := bound run
    obtain ⟨⟨controller, due⟩, active, run⟩ := bound run
    obtain ⟨⟨r2, pfc1, g1⟩, gate, run⟩ := bound run
    refine ⟨roce, controller, due, g1, rfl, armed, active, ?_⟩
    cases r2 with
    | Err e =>
      simp [uncurry, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok blocked =>
    simp only [uncurry, bind_ok] at run
    cases blocked with
    | some blocked =>
      dsimp only at run
      split at run
      · obtain ⟨_, _, run⟩ := bound run
        cases same run
        exact .inl ⟨blocked, gate, rfl, rfl, rfl, rfl⟩
      · cases same run
        exact .inl ⟨blocked, gate, rfl, rfl, rfl, rfl⟩
    | none =>
    dsimp only at run
    obtain ⟨⟨r3, g2, roce', seq1, sourced1⟩, paced, run⟩ := bound run
    cases r3 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok p =>
    dsimp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch] at run
    try simp only [bind_ok] at run
    try dsimp only at run
    have made : ∀ {o}, core.option.Option.map
          (scalar.host.pair.go_back_n.closure_3.Insts.CoreOpsFunctionFnOnceTupleRoceEmissionPacketDescriptor HPCC)
          p.emission (c.flow, c.parent.key.time_ns) = ok o →
        match p.emission with
        | none => o = none
        | some e => ∃ data, scalar.qp.data c.flow c.parent.key.time_ns e = ok data ∧ o = some data := by
      intro o map
      cases emission : p.emission with
      | none =>
        rw [emission] at map
        simpa [core.option.Option.map, eq_comm] using map
      | some e =>
        rw [emission] at map
        unfold core.option.Option.map at map
        obtain ⟨d, call, map⟩ := bound map
        cases same map
        exact ⟨d, call, rfl⟩
    cases snap with
    | none =>
      obtain ⟨o, map, run⟩ := bound run
      cases same run
      exact .inr ⟨gate, p, roce', paced, rfl, rfl, made map⟩
    | some old =>
      obtain ⟨r4, _, run⟩ := bound run
      cases r4 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok row =>
      simp only [bind_ok] at run
      obtain ⟨o, map, run⟩ := bound run
      cases same run
      exact .inr ⟨gate, p, roce', paced, rfl, rfl, made map⟩
  | _ => simp [kind, scalar.host.pair.Context.unexpected] at run

/-- **What a queue pair's pacing timer does after `pair_tick`**, for every transport,
    without spraying. The tick's trace
    rows are recorded, and the packet it sends becomes resident with this
    instant as its source time. Nothing else changes. -/
theorem pair_stored {PAIR : U8} {HPCC : Bool} {x y : Rust} {node : image.NodeDescriptor}
    {parent : event.Event} {packet : image.PacketDescriptor}
    {before out : alloc.vec.Vec event.Event}
    (run : scalar.host.pair.TransitionState.host_pair_timer PAIR HPCC false x node parent packet before =
      ok (.Ok (), y, out)) :
    ∃ w rows sent,
      scalar.host.pair.TransitionState.pair_tick PAIR HPCC x node parent packet
        { controller := none, sender := none } before = ok (.Ok sent, w, rows, out) ∧
      (Inv w.packets →
        (∃ ps, Recorded { w with packets := ps } y) ∧ Inv y.packets ∧
        match sent with
        | none => entries y = entries w
        | some d => entries w d.id.val = none ∧
          entries y = (entries w).put d.id.val ⟨d, some parent.key.time_ns.val, ⟨0, false⟩⟩) := by
  unfold scalar.host.pair.TransitionState.host_pair_timer at run
  obtain ⟨⟨r, w, rows, mid⟩, tick, run⟩ := bound run
  cases r with
  | Err e =>
    simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok sent =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨v, _, run⟩ := bound run
  cases sent with
  | none =>
    cases same run
    exact ⟨w, rows, none, tick, fun inv => ⟨⟨w.packets, _, _, _, _, rfl⟩, inv, rfl⟩⟩
  | some d =>
    dsimp only at run
    obtain ⟨⟨r1, z⟩, enter, run⟩ := bound run
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r2, u'⟩, log, run⟩ := bound run
    cases r2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run
    refine ⟨w, rows, some d, tick, fun inv => ?_⟩
    obtain ⟨absent, ⟨ps, rfl⟩, kept, view⟩ :=
      entered (x := { w with mechanism_transitions := v }) inv enter
    have noted := recorded log
    have store := noted.packets
    refine ⟨⟨ps, .trans ⟨_, _, _, _, rfl⟩ noted⟩, by rw [store]; exact kept, absent, ?_⟩
    simp only [entries, store]
    exact view

end DispatchProof.PairTick
