import Proof.Dispatch.BbrStart
import Proof.Dispatch.HostSource
import Proof.Dispatch.SackBoards
import Proof.Dispatch.TcpInside

/-! # What a source with BBR did

`Sources.paced` is a premise about two calls of the program: the count of the first packet and the start of BBR. This file says what the two
calls did to the host. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- A sender with BBR that agrees with its rows has a timer while data is in flight. -/
theorem Boarded.watched {l : List image.FlowGeneratorState} {o : Scores} (boards : Boarded l o) {g : image.FlowGeneratorState} (mem : g ∈ l)
    (on : WithBbr o g.flow) : Watched g := by
  obtain ⟨rows, host, row, is, bbr, inside⟩ := paced_row.mp on
  intro t kind off
  obtain ⟨b, _, steady⟩ := ((boards rows is).2.2 host bbr).2 g mem t row kind inside
  exact steady.calm off

/-- The source, as the step names it. -/
abbrev srcOf (a : Raw) (d : image.PacketDescriptor) (nodes : U64) : BbrProof.Host.Source :=
  { node := a.target, nodes := nodes, flow := d.flow, now := a.key.time_ns }

/-- **The first packet and the start of BBR in one call**, for a host `h` with the sender `g`. -/
theorem paced_went {h host : image.HostState} {a : Raw} {d : image.PacketDescriptor} {header : image.TcpDataHeader} {position : Usize}
    {g g1 : image.FlowGeneratorState} {nodes v v1 : U64} {charged : alloc.vec.Vec image.FlowGeneratorState} {step : scalar.host.bbr.Step}
    {sel : Option roce_selective.HostSelectiveRoceState}
    (generator : h.generators.val[position.val]? = some g)
    (first : scalar.tcp.initial a.target a.key.time_ns d header g v = ok (.Ok (), g1, v1)) (mine : g1.flow = d.flow)
    (charges : charged.val = h.generators.val.set position.val g1)
    (steps : scalar.host.bbr.step (srcOf a d nodes) { h with generators := charged, sourced_packets := v1 } position .Start = ok (.Ok step, host))
    (counted : Counted sel g) (boards : Boarded h.generators.val (scores h.tcp_receivers)) :
    ∃ s r o out, g.kind = .Tcp s ∧ r.gen = g1 ∧ s.total_bytes = r.tcp.total_bytes ∧ fixedOf g1 = fixedOf g ∧ Counted sel g1 ∧ g.flow = d.flow ∧
      g.next_emission.status = .Scheduled ∧
      BbrCall.Went (srcOf a d nodes) { h with generators := charged, sourced_packets := v1 } position r r.tcp.active_timer r.table.live 0 none
        step host o out ∧ o.tcp.highest_ack = r.tcp.highest_ack ∧ step.superseded = none ∧
      host.generators.val = h.generators.val.set position.val o.gen := by
  obtain ⟨one, same'⟩ := TcpCounts.initial counted first
  obtain ⟨waits, s, t, kindS, kindT, next, shape⟩ := first_charged first
  obtain ⟨s', kindS', _, size⟩ := TcpCounts.started first
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindS.symm.trans kindS')
  have flow : g.flow = d.flow := (congrArg Prod.fst same').symm.trans mine
  have inside := (List.getElem?_eq_some_iff.mp generator).1
  have here : charged.val[position.val]? = some g1 := by rw [charges, List.getElem?_set_self inside]
  have was := ((TcpCounts.counted_tcp kindS).mp counted).1
  have now := ((TcpCounts.counted_tcp kindT).mp one).1
  obtain ⟨r, o, out, genR, rfl, W, una, none'⟩ := BbrCall.first_went (host := { h with generators := charged, sourced_packets := v1 })
    here mine kindT kindS flow was.within (by rw [next, size]) shape (fun e is => (now.timer e is).1)
    (BbrCall.lone_boarded boards (List.mem_of_getElem? generator)) steps
  have total : s.total_bytes = r.tcp.total_bytes := by rw [shape]
  refine ⟨s, r, o, out, kindS, genR, total, same', one, flow, waits, W, una, none', ?_⟩
  have stored : host.generators.val = (charged.set position o.gen).val := by rw [W.left.frame]; rfl
  rw [stored, alloc.vec.Vec.set_val_eq, charges, List.set_set]

end DispatchProof.HostArm
