import Proof.Dispatch.PfcChoice
import Proof.Dispatch.FlowSearch
import Proof.Trim.Adapter

/-! # What a port that trims does with an arriving packet

`queue::trim` (`executor/src/scalar/queue.rs`) decides before the common step of an arrival. `asked` is what it asks
`trim::arrive`, and `trim_run` reads the answer, the new link control and the new packet table off one successful call. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime
open Model Completion SwitchArm SwitchReady

/-- The control of a port whose trimming part is now `port`. -/
def withPort : Option image.SwitchLinkControl → trim.TrimQueueState → Option image.SwitchLinkControl
  | some (.Trim _), port => some (.Trim port)
  | some (.Sack side), port => some (.Sack { side with trim := some port })
  | control, _ => control

/-- Whether the sender of the packet is selective. The shipped lookup goes from the flow to its source. -/
def selective (net : image.SimulationImage) (packet : image.PacketDescriptor) : Bool :=
  match packet.kind with
  | .RoceData _ => ((flowAt net packet.flow).bind fun flow => (ControlFrame.result do
      let nd ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.NodeDescriptor) net.nodes (UScalar.cast .Usize flow.source)
      let host ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.HostState) net.host_states (UScalar.cast .Usize nd.state_slot)
      scalar.selective.find_sender host.roce_selective flow.id).join).isSome
  | _ => false

/-- **What a port that trims asks about a packet.** `decision` is that of the data queue. -/
def asked (net : image.SimulationImage) (decision : Option QueueSpec.Action) (packet : image.PacketDescriptor) :
    Option trim.TrimArrival :=
  if EcnProof.data packet.kind = true then
    decision.map fun act => .Data (EcnProof.action (QueueProof.toAqm act)) (decide (act = .drop) && selective net packet)
  else some (match packet.kind with
    | .RoceTrimmed _ => .Trimmed
    | _ => .Control)

/-- Whether the link leads to the target of the packet. -/
def lastHop (net : image.SimulationImage) (link : Option event.LinkId) (packet : image.PacketDescriptor) : Bool :=
  ((flowAt net packet.flow).bind fun flow => link.bind fun l =>
    (net.links.val[(UScalar.cast .Usize l).val]?).map fun ld => decide (ld.target = flow.target)).getD false

/-- The packet table after an outcome: a cut packet has its new size and the kind of a header. -/
def Cut (net : image.SimulationImage) (link : Option event.LinkId) (packet : image.PacketDescriptor)
    (packets packets' : TrimProof.Store) : trim.TrimOutcome → Prop
  | .Trimmed size => ∃ h r back, packet.kind = .RoceData h ∧ selective net packet = true ∧ packet_store.PacketStore.get_mut
      scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy packets packet.id =
        ok (some r, back) ∧ packets' = back (some (TrimProof.cut r h (lastHop net link packet) size))
  | _ => packets' = packets

theorem trim_lent {control : Option image.SwitchLinkControl} {port : trim.TrimQueueState} (which : trimOf control = some port) :
    ∃ back, image.SwitchLinkControl.trim_mut control = ok (some port, back) ∧ ∀ p, back (some p) = withPort control p := by
  rcases control with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> cases which <;>
    simp [image.SwitchLinkControl.trim_mut, withPort]

/-- `trim_state` reads the same part. -/
theorem trim_read (q : image.SwitchQueueState) : image.SwitchQueueState.trim_state q = ok (trimOf q.pfc) := by
  unfold image.SwitchQueueState.trim_state
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;>
    simp [trimOf, core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]

theorem flowAt_of {net : image.SimulationImage} {id : U64} {f : image.FlowDescriptor}
    (run : scalar.image_flow net id = ok (.Ok f)) : flowAt net id = some f := by
  simp only [flowAt, run, Result.match.ok]

/-- A join does not depend on where the high FIFO wraps. -/
theorem join_view {port port' : trim.TrimQueueState} {id : event.PayloadId} {n limit : U64} {b : Bool}
    (run : trim.join_high port id n limit = ok (b, port')) :
    ∃ p, trim.join_high (highView port) id n limit = ok (b, p) ∧ highView p = highView port' := by
  obtain ⟨p1, ran, spec⟩ := TrimProof.join_spec port id n limit
  obtain ⟨p2, ran', spec'⟩ := TrimProof.join_spec (highView port) id n limit
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (run.symm.trans ran))
  refine ⟨p2, ran', ?_⟩
  change (if port.high_bytes.val + n.val ≤ limit.val then _ else _) at spec'
  split at spec <;> rename_i fits
  · rw [ite_eq_left fits] at spec'
    obtain ⟨contents, bytes, count, config⟩ := spec
    obtain ⟨contents', bytes', count', config'⟩ := spec'
    have contents : p2.high.contents = port'.high.contents := contents'.trans contents.symm
    have bytes : p2.high_bytes = port'.high_bytes := UScalar.eq_of_val_eq (bytes'.trans bytes.symm)
    have count : p2.trimmed_packets = port'.trimmed_packets := count'.trans count.symm
    have config : p2.config = port'.config := config'.trans config.symm
    unfold highView
    rw [contents]
    cases p2; cases port'
    cases bytes; cases count; cases config; rfl
  · rw [ite_eq_right fits] at spec'
    rw [spec, spec']; rfl

/-- **The answer does not depend on where the high FIFO wraps.** -/
theorem arrive_view {port port' : trim.TrimQueueState} {id : event.PayloadId} {size : U64} {ask : trim.TrimArrival}
    {out : trim.TrimOutcome} (run : trim.arrive port id size ask = ok (out, port')) :
    ∃ p, trim.arrive (highView port) id size ask = ok (out, p) ∧ highView p = highView port' := by
  cases ask with
  | Data decision trimmable =>
    cases decision
    case Drop =>
      cases trimmable
      · cases same run; exact ⟨_, rfl, rfl⟩
      simp only [trim.arrive, ite_true] at run ⊢
      obtain ⟨n, less, run⟩ := bound run
      obtain ⟨⟨b, p1⟩, join, run⟩ := bound run
      obtain ⟨p2, join', view⟩ := join_view join
      rw [show (highView port).config = port.config from rfl]
      simp only [less, bind_ok, join']
      have count : p2.trimmed_packets = p1.trimmed_packets :=
        (congrArg trim.TrimQueueState.trimmed_packets view : (highView p2).trimmed_packets = (highView p1).trimmed_packets)
      cases b
      · cases same run; exact ⟨_, rfl, view⟩
      · simp only [ite_true, lift, bind_ok] at run ⊢
        cases same run
        refine ⟨_, rfl, ?_⟩
        rw [count]
        exact congrArg (fun p : trim.TrimQueueState => { p with trimmed_packets := core.num.U64.wrapping_add p1.trimmed_packets 1#u64 }) view
    all_goals cases trimmable <;> cases same run <;> exact ⟨_, rfl, rfl⟩
  | _ =>
    simp only [trim.arrive] at run ⊢
    obtain ⟨⟨b, p1⟩, join, run⟩ := bound run
    obtain ⟨p2, join', view⟩ := join_view join
    rw [show (highView port).config = port.config from rfl]
    simp only [join', bind_ok]
    cases b <;> cases same run <;> exact ⟨_, rfl, view⟩

/-- **What a call of `trim::arrive` does to the high FIFO.** A packet that joins is the last one there. -/
theorem arrive_joins {port port' : trim.TrimQueueState} {id : event.PayloadId} {size : U64} {ask : trim.TrimArrival}
    {out : trim.TrimOutcome} (run : trim.arrive port id size ask = ok (out, port')) : match out with
      | .High => port'.high.contents = port.high.contents ++ [id] ∧ port'.config = port.config
      | .Trimmed n => port'.high.contents = port.high.contents ++ [id] ∧ port'.config = port.config ∧
          n.val = min port.config.size_bytes.val size.val
      | _ => port' = port := by
  have joins : ∀ {n limit : U64} {b : Bool} {p : trim.TrimQueueState}, trim.join_high port id n limit = ok (b, p) →
      if b = true then p.high.contents = port.high.contents ++ [id] ∧ p.config = port.config else p = port := by
    intro n limit b p join
    obtain ⟨p', ran, spec⟩ := TrimProof.join_spec port id n limit
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same (join.symm.trans ran))
    split at spec <;> rename_i fits
    · simp only [fits, decide_true, ite_true]; exact ⟨spec.1, spec.2.2.2⟩
    · simp only [fits, decide_false, Bool.false_eq_true, ite_false]; exact spec
  cases ask with
  | Data decision trimmable =>
    cases decision
    case Drop =>
      cases trimmable
      · cases same run; rfl
      simp only [trim.arrive, ite_true] at run
      obtain ⟨n, less, run⟩ := bound run
      obtain ⟨⟨b, p⟩, join, run⟩ := bound run
      have spec := joins join
      cases b
      · cases same run; exact spec
      · simp only [ite_true, lift, bind_ok] at run spec
        cases same run
        refine ⟨spec.1, spec.2, ?_⟩
        split at less <;> rename_i small <;> cases same less <;> rw [UScalar.lt_equiv] at small <;> omega
    all_goals cases trimmable <;> cases same run <;> rfl
  | _ =>
    simp only [trim.arrive] at run
    obtain ⟨⟨b, p⟩, join, run⟩ := bound run
    have spec := joins join
    cases b <;> cases same run <;> exact spec

/-- Only the decision of the data queue lets a packet join there. -/
theorem asked_low {net : image.SimulationImage} {decision : Option QueueSpec.Action} {packet : image.PacketDescriptor}
    {port port' : trim.TrimQueueState} {id : event.PayloadId} {size : U64} {ask : trim.TrimArrival} {out : trim.TrimOutcome}
    (asks : asked net decision packet = some ask) (run : trim.arrive port id size ask = ok (out, port')) :
    (out = .Queued → decision = some .enqueue) ∧ (out = .Marked → decision = some .mark) := by
  have joins : ∀ {n limit : U64} {a : trim.TrimOutcome}, a ≠ .Queued → a ≠ .Marked → (do
      let (b, port1) ← trim.join_high port id n limit
      if b then ok (a, port1) else ok (.Dropped, port1)) = ok (out, port') → out ≠ .Queued ∧ out ≠ .Marked := by
    intro n limit a no no' run
    obtain ⟨⟨b, p⟩, _, run⟩ := bound run
    cases b <;> cases same run
    · exact ⟨nofun, nofun⟩
    · exact ⟨no, no'⟩
  unfold asked at asks
  split at asks
  · obtain ⟨act, rfl, rfl⟩ := Option.map_eq_some_iff.mp asks
    cases act
    · cases same run; exact ⟨fun _ => rfl, nofun⟩
    · cases same run; exact ⟨nofun, fun _ => rfl⟩
    · cases t : (decide (QueueSpec.Action.drop = .drop) && selective net packet) with
      | false => rw [t] at run; cases same run; exact ⟨nofun, nofun⟩
      | true =>
        rw [t] at run
        simp only [EcnProof.action, QueueProof.toAqm, trim.arrive, ite_true] at run
        obtain ⟨n, _, run⟩ := bound run
        obtain ⟨⟨b, p⟩, _, run⟩ := bound run
        cases b
        · cases same run; exact ⟨nofun, nofun⟩
        · simp only [ite_true, lift, bind_ok] at run; cases same run; exact ⟨nofun, nofun⟩
  · obtain rfl := Option.some.inj asks
    split at run <;> obtain ⟨no, no'⟩ := joins (a := .High) nofun nofun run <;> exact ⟨fun is => absurd is no, fun is => absurd is no'⟩

/-- **What one successful call of `queue::trim` did.** -/
theorem trim_run {net : image.SimulationImage} {q q' : image.SwitchQueueState} {parent : event.Event}
    {packet : image.PacketDescriptor} {bytes slot : U64} {packets packets' : TrimProof.Store}
    {action : scalar.QueueAdmissionAction} {port : trim.TrimQueueState} (which : trimOf q.pfc = some port)
    (adm : QueueRole.Admitted q.drop_mark)
    (whole : ∀ r back, packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident
      scalar.ResidentPacket.Insts.CoreMarkerCopy packets packet.id = ok (some r, back) → r.descriptor = packet)
    (run : scalar.queue.trim net q parent packet bytes slot packets = ok (.Ok action, q', packets')) :
    ∃ ask out port', (∀ n, alloc.collections.vec_deque.VecDeque.len q.queue = ok n →
        asked net (QueueRole.decision q.drop_mark q.queue_capacity_packets (UScalar.cast .U64 n) bytes packet net.seed parent slot) packet =
          some ask) ∧
      trim.arrive port packet.id packet.size_bytes ask = ok (out, port') ∧ action = TrimProof.choice out ∧
      q' = { q with pfc := withPort q.pfc port' } ∧ Cut net q.egress_link packet packets packets' out := by
  obtain ⟨put, lent, puts⟩ := trim_lent which
  unfold scalar.queue.trim at run
  obtain ⟨_, lend, run⟩ := bound run
  cases same (lent.symm.trans lend)
  dsimp only at run
  obtain ⟨r, found, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨flow, rfl, run⟩ | ⟨_, rfl, run⟩
  swap
  · failed run
  have found := flowAt_of found
  obtain ⟨b, data, run⟩ := bound run
  obtain rfl : EcnProof.data packet.kind = b := same ((EcnProof.packet_kind_refines packet.kind).2.symm.trans data)
  cases data' : EcnProof.data packet.kind with
  | true =>
    simp only [data', ite_true] at run
    obtain ⟨n, len, run⟩ := bound run
    obtain ⟨_, more, run⟩ := bound run
    cases same more
    obtain ⟨r, decide', run⟩ := bound run
    rw [QueueRole.decide_spec q.drop_mark adm] at decide'
    cases same decide'
    cases act : QueueRole.decision q.drop_mark q.queue_capacity_packets (UScalar.cast .U64 n) bytes packet net.seed parent slot with
    | none => rw [act] at run; simp only [QueueRole.verdict] at run; stopped run
    | some act' =>
    rw [act] at run
    simp only [QueueRole.verdict] at run
    kept run
    cases act' with
    | enqueue =>
      simp only [QueueProof.answer, trim.arrive, bind_ok] at run
      cases same run
      exact ⟨_, .Queued, port, fun _ len' => by
        cases same (len.symm.trans len'); simp only [act, asked, data', ite_true]; rfl, rfl, rfl, by rw [puts], rfl⟩
    | mark =>
      simp only [QueueProof.answer, trim.arrive, bind_ok] at run
      cases same run
      exact ⟨_, .Marked, port, fun _ len' => by
        cases same (len.symm.trans len'); simp only [act, asked, data', ite_true]; rfl, rfl, rfl, by rw [puts], rfl⟩
    | drop =>
      simp only [QueueProof.answer] at run
      obtain ⟨⟨pk, b⟩, copied, run⟩ := bound run
      have copy : pk = packet.kind ∧ (b = true ↔ ∃ h, packet.kind = .RoceData h) := by
        cases k : packet.kind <;> rw [k] at copied <;> cases same copied <;> simp [k]
      obtain ⟨rfl, roce⟩ := copy
      obtain ⟨⟨f, t⟩, look, run⟩ := bound run
      have sender : f = flow ∧ t = selective net packet := by
        cases b with
        | false =>
          cases same look
          refine ⟨rfl, ?_⟩
          unfold selective
          split
          · rename_i h k; exact absurd (roce.mpr ⟨h, k⟩) (by simp)
          · rfl
        | true =>
          obtain ⟨h, k⟩ := roce.mp rfl
          simp only [ite_true] at look
          obtain ⟨_, more, look⟩ := bound look
          cases same more
          obtain ⟨nd, source, look⟩ := bound look
          obtain ⟨_, more, look⟩ := bound look
          cases same more
          obtain ⟨host, state, look⟩ := bound look
          obtain ⟨o, search, look⟩ := bound look
          cases same look
          refine ⟨rfl, ?_⟩
          simp only [selective, k, found, Option.bind_some, source, state, search, bind_ok, ControlFrame.result_ok,
            Option.join_some, core.option.Option.is_some]
      obtain ⟨rfl, rfl⟩ := sender
      obtain ⟨⟨out, port'⟩, step, run⟩ := bound run
      have asks : asked net (some .drop) packet = some (.Data .Drop (selective net packet)) := by
        simp only [asked, data', ite_true, Option.map_some, decide_true, Bool.true_and]; rfl
      refine ⟨_, out, port', fun _ len' => by cases same (len.symm.trans len'); rw [act]; exact asks, step, ?_⟩
      cases out with
      | Trimmed size =>
        try dsimp only at run
        cases k : packet.kind <;> rw [k] at run <;> try (cases same run; done)
        rename_i h
        dsimp only at run
        cases link : q.egress_link with
        | none => rw [link] at run; cases same run
        | some l =>
        rw [link] at run
        dsimp only at run
        obtain ⟨_, more, run⟩ := bound run
        cases same more
        obtain ⟨ld, destination, run⟩ := bound run
        obtain ⟨last, test, run⟩ := bound run
        obtain ⟨⟨o, back⟩, lend, run⟩ := bound run
        cases o with
        | none => cases same run
        | some r =>
        have here := whole r back lend
        have picks : selective net packet = true := by
          by_contra no
          simp only [Bool.not_eq_true] at no
          rw [no] at step
          simp only [trim.arrive, Bool.false_eq_true, ite_false] at step
          cases same step
        try dsimp only at run
        obtain ⟨size', saved', run⟩ := bound run
        obtain ⟨header, made, run⟩ := bound run
        cases same made
        cases same run
        refine ⟨rfl, by rw [puts], h, r, back, k, picks, lend, ?_⟩
        have last' : lastHop net (some l) packet = last := by
          have at' : net.links.val[(UScalar.cast .Usize l).val]? = some ld := looked destination
          simp only [lastHop, found, Option.bind_some, at', Option.map_some, Option.getD_some]
          exact same test
        rw [last']
        have kept' : size' = if r.transmitters != 0#u64 then UScalar.cast .U32 r.descriptor.size_bytes else r.before_trim := by
          rw [here]
          split at saved' <;> rename_i on <;> cases same saved' <;> simp [on]
        rw [kept']; rfl
      | _ => cases same run; exact ⟨rfl, by rw [puts], rfl⟩
  | false =>
    simp only [data', Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨pk, b⟩, copied, run⟩ := bound run
    obtain ⟨ask, asks, run⟩ := bound run
    obtain ⟨⟨out, port'⟩, step, run⟩ := bound run
    have asks' : ∀ decision, asked net decision packet = some ask := by
      intro decision
      simp only [asked, data', Bool.false_eq_true, ite_false]
      cases k : packet.kind <;> rw [k] at copied <;> cases same copied <;> cases same asks <;> rfl
    have uncut : ∀ size, out ≠ .Trimmed size := by
      rintro size rfl
      have : ask = .Trimmed ∨ ask = .Control := by
        split at asks <;> cases same asks <;> simp
      rcases this with rfl | rfl <;> simp only [trim.arrive] at step <;>
        obtain ⟨⟨fits, _⟩, _, step⟩ := bound step <;> cases fits <;> cases same step
    refine ⟨_, out, port', fun _ _ => asks' _, step, ?_⟩
    cases out with
    | Trimmed size => exact (uncut size rfl).elim
    | _ => cases same run; exact ⟨rfl, by rw [puts], rfl⟩

end DispatchProof.SwitchArrive
