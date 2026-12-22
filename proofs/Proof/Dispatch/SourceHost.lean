import Proof.Dispatch.SprayTick
import Proof.Dispatch.SourceStore
import Proof.Dispatch.Arrival

/-! # A tick of a rate or DCQCN source, on its host

`Hosted` says what the host part of the two ticks leaves, for a stale token as well: a
stale token sends nothing and sets no timer. `Kept` says what the whole call leaves of the
packets. -/

namespace DispatchProof.SourceTick

open Aeneas Aeneas.Std Result RustTime
open Completion Arrival

/-- What a tick decides: it sends its packet, the next tick, the packet of the next tick,
    and whether the packet of this tick ends unsent. -/
abbrev Decision := Bool × Option (event.PayloadId × U64) × Option image.PacketDescriptor × Bool

/-- A stale token decides nothing. -/
def settled (o : Option Decision) : Decision := o.getD (false, none, none, false)

/-- **What the host part of a tick leaves.** `made` is the source's own step. -/
def Hosted (x y : Rust) (t : scalar.HostTables) (node : image.NodeDescriptor) (a : event.Event)
    (d : image.PacketDescriptor) (position : Usize) (look : Look) (before out : Children)
    (made : U64 → image.HostState → image.FlowGeneratorState → image.FlowGeneratorState → U64 → U64 → Prop)
    (tick : Decision) : Prop :=
  ∃ h h' g g' count seq sourced port,
    t.states.val[node.state_slot.val]? = some h ∧ h.generators.val[position.val]? = some g ∧
    count.val = x.image.nodes.val.length ∧ made count h g g' seq sourced ∧
    Departs look a d tick.1 (next node.id tick.2.1) (view h g x.packets).port port before out ∧
    Stored h h' position { generator := g', next_payload_seq := seq, sourced_packets := sourced
                           pfc := h.pfc, selective := h.roce_selective, port := port } ∧
    Rehosted x y t node.state_slot.val h'

def rateTick (t : scalar.source.Tick) : Decision := (t.emitted, t.next, t.fresh, t.terminal)
def dcqcnTick (t : scalar.dcqcn.Tick) : Decision := (t.emitted, t.next, t.fresh, t.terminal)

theorem dcqcn_hosted {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {position : Usize} {before out : Children}
    {record record' : Option dcqcn.DcqcnTransitionRecord} {tick : Option scalar.dcqcn.Tick}
    {t : scalar.HostTables} {look : Look}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (run : scalar.host.TransitionState.dcqcn_tick x node parent packet position record before =
      ok (.Ok tick, y, record', out)) :
    Hosted x y t node parent packet position look before out
      (fun count h g g' seq sourced => ∃ full, scalar.dcqcn.tick node.id count x.image.stop_time_ns full parent packet g
        h.next_payload_seq h.sourced_packets record = ok (.Ok tick, g', seq, sourced, record'))
      (settled (tick.map dcqcnTick)) := by
  unfold scalar.host.TransitionState.dcqcn_tick at run
  obtain ⟨r0, convert, run⟩ := bound run
  obtain ⟨count, read, run⟩ := bound run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok v =>
  obtain ⟨h, g, hostAt, generatorAt, rfl, put⟩ := viewed whole table source
  obtain ⟨⟨r2, g', seq, sourced, rec⟩, ticked, run⟩ := bound run
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok val =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases val with
  | none =>
    cases same run
    obtain ⟨h', stored, moved⟩ := put { view h g x.packets with generator := g', next_payload_seq := seq, sourced_packets := sourced }
    exact ⟨h, h', g, g', count, seq, sourced, _, hostAt, generatorAt, node_count convert read, ⟨full, ticked⟩,
      ⟨by simp [settled], by simp [settled], rfl, rfl, _, _, ⟨rfl, rfl⟩, by simp [settled, Offers]⟩, stored, moved⟩
  | some step =>
  simp only [pacing, bind_ok] at run
  obtain ⟨⟨r3, port, all⟩, leave, run⟩ := bound run
  cases r3 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, bind_ok] at run
  have went := departs (look := look) owner reads leave
  have joined : { port with packets := (view h g x.packets).port.packets
                            in_service := (view h g x.packets).port.in_service } = port := by
    rw [← went.packets, ← went.busy]
  rw [joined] at run
  cases same run
  obtain ⟨h', stored, moved⟩ := put
    { generator := g', next_payload_seq := seq, sourced_packets := sourced, pfc := h.pfc
      selective := h.roce_selective, port := port }
  exact ⟨h, h', g, g', count, seq, sourced, port, hostAt, generatorAt, node_count convert read, ⟨full, ticked⟩, went, stored,
    moved⟩

theorem rate_hosted {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {position : Usize} {before out : Children}
    {tick : Option scalar.source.Tick} {t : scalar.HostTables} {look : Look}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (run : scalar.host.TransitionState.rate_tick x node parent packet position before =
      ok (.Ok tick, y, out)) :
    Hosted x y t node parent packet position look before out
      (fun count h g g' seq sourced => scalar.source.rate node.id count x.image.stop_time_ns parent packet g
        h.next_payload_seq h.sourced_packets = ok (.Ok tick, g', seq, sourced))
      (settled (tick.map rateTick)) := by
  unfold scalar.host.TransitionState.rate_tick at run
  obtain ⟨r0, convert, run⟩ := bound run
  obtain ⟨count, read, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok v =>
  obtain ⟨h, g, hostAt, generatorAt, rfl, put⟩ := viewed whole table source
  obtain ⟨⟨r2, g', seq, sourced⟩, ticked, run⟩ := bound run
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok val =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases val with
  | none =>
    cases same run
    obtain ⟨h', stored, moved⟩ := put { view h g x.packets with generator := g', next_payload_seq := seq, sourced_packets := sourced }
    exact ⟨h, h', g, g', count, seq, sourced, _, hostAt, generatorAt, node_count convert read, ticked,
      ⟨by simp [settled], by simp [settled], rfl, rfl, _, _, ⟨rfl, rfl⟩, by simp [settled, Offers]⟩, stored, moved⟩
  | some step =>
  simp only [pacing, bind_ok] at run
  obtain ⟨⟨r3, port, all⟩, leave, run⟩ := bound run
  cases r3 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, bind_ok] at run
  have went := departs (look := look) owner reads leave
  have joined : { port with packets := (view h g x.packets).port.packets
                            in_service := (view h g x.packets).port.in_service } = port := by
    rw [← went.packets, ← went.busy]
  rw [joined] at run
  cases same run
  obtain ⟨h', stored, moved⟩ := put
    { generator := g', next_payload_seq := seq, sourced_packets := sourced, pfc := h.pfc
      selective := h.roce_selective, port := port }
  exact ⟨h, h', g, g', count, seq, sourced, port, hostAt, generatorAt, node_count convert read, ticked, went, stored, moved⟩

/-- **The DCQCN tick on the Scalar state is the specification's tick.** At the
    due token of an admitted DCQCN source, the generator, the record and the
    two cursors are those of `DcqcnHostSpec.tick`, and the port departs. -/
theorem dcqcn_refines {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {position : Usize} {before out : Children}
    {record record' : Option dcqcn.DcqcnTransitionRecord} {tick : scalar.dcqcn.Tick}
    {t : scalar.HostTables} {look : Look} {h : image.HostState} {g : image.FlowGeneratorState}
    {d : image.DcqcnGenerator}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (hostAt : t.states.val[node.state_slot.val]? = some h)
    (generatorAt : h.generators.val[position.val]? = some g)
    (due : DcqcnProof.TickDue g d parent) (admitted : DcqcnProof.Admitted g d x.image.stop_time_ns)
    (run : scalar.host.TransitionState.dcqcn_tick x node parent packet position record before =
      ok (.Ok (some tick), y, record', out)) :
    ∃ h' g' count full seq sourced port,
      DcqcnProof.Refined node.id count x.image.stop_time_ns full parent packet g d
        h.next_payload_seq h.sourced_packets record tick g' seq sourced record' ∧
      Departs look parent packet tick.emitted (next node.id tick.next)
        (view h g x.packets).port port before out ∧
      Stored h h' position { generator := g', next_payload_seq := seq, sourced_packets := sourced
                             pfc := h.pfc, selective := h.roce_selective, port := port } ∧
      Rehosted x y t node.state_slot.val h' := by
  obtain ⟨h0, h', g0, g', count, seq, sourced, port, host0, generator0, _, ⟨full, ticked⟩, went, stored,
    moved⟩ := dcqcn_hosted whole table owner reads run
  obtain rfl := Option.some.inj (hostAt.symm.trans host0)
  obtain rfl := Option.some.inj (generatorAt.symm.trans generator0)
  obtain ⟨res, a, b, c, r, ran, result⟩ := DcqcnProof.tick_refines node.id count x.image.stop_time_ns
    full parent packet g d h.next_payload_seq h.sourced_packets record due admitted
  rw [ticked] at ran
  simp only [ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ran
  exact ⟨h', g', count, full, seq, sourced, port, result, went, stored, moved⟩

/-- What the whole call leaves of the packets and of their paths, and what it records. A stale
    token leaves them as they were. -/
def Kept (SPRAY : Bool) (x y : Rust) (a : event.Event) (d : image.PacketDescriptor) (tick : Decision) : Prop :=
  (∃ ps sprayer, Recorded { x with packets := ps, spray := sprayer } y) ∧
    Wrote (if tick.1 then [.sourced d] else []) x y ∧ Inv y.packets ∧ Settles SPRAY x y d tick.1 ∧
    ∃ mid, Token (entries x) mid d.id.val a.key.time_ns tick.1 tick.2.2.2 ∧ Enters mid (entries y) tick.2.2.1

theorem Kept.stale {SPRAY : Bool} {x : Rust} (inv : Inv x.packets) {a d} : Kept SPRAY x x a d (settled none) :=
  ⟨⟨x.packets, x.spray, .refl x⟩, .refl x, inv, ⟨.of rfl rfl, fun _ => rfl⟩, _, rfl, rfl⟩

end DispatchProof.SourceTick
