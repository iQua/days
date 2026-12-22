import Proof.Dispatch.Turn
import Proof.Dispatch.Posted
import Proof.Dispatch.TickOwner
import Proof.Dispatch.SourceHost
import Proof.Dispatch.SourceQuiet

/-! # The tick of a rate or DCQCN source, as a turn

The timer carries a data packet for later. `SourceTicks` is the plan: the shipped step of
the source that owns the flow, `source::rate` or `dcqcn::tick`. The packet joins the queue
if the source has the credit for it, and then the next timer carries a new packet.
Otherwise the packet waits for the next tick, or ends unsent. `source_turn` shows that the
shipped handlers are a `Turn` with this plan. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children Kept
open TcpTimeout (sends)
open Sizes (Holds)

variable {sentBits : SentBits}

/-- **The step of the source**, without a trace record. -/
def SourceSteps (net : image.SimulationImage) (a : Raw) (d : image.PacketDescriptor) (g : image.FlowGeneratorState)
    (next sourced : U64) (o : Option Decision) (g' : image.FlowGeneratorState) (seq total : U64) : scalar.TickSource → Prop
  | .Compute => False
  | .Dcqcn => ∃ count t, count.val = net.nodes.val.length ∧ scalar.dcqcn.tick a.target count net.stop_time_ns false a d g next sourced none =
      ok (.Ok t, g', seq, total, none) ∧ o = t.map dcqcnTick
  | .Rate => ∃ count t, count.val = net.nodes.val.length ∧ scalar.source.rate a.target count net.stop_time_ns a d g next sourced =
      ok (.Ok t, g', seq, total) ∧ o = t.map rateTick

theorem SourceSteps.once {net : image.SimulationImage} {a : Raw} {d : image.PacketDescriptor} {g g1 g2 : image.FlowGeneratorState}
    {next sourced seq1 seq2 total1 total2 : U64} {o1 o2 : Option Decision} {source : scalar.TickSource}
    (one : SourceSteps net a d g next sourced o1 g1 seq1 total1 source) (two : SourceSteps net a d g next sourced o2 g2 seq2 total2 source) :
    o1 = o2 ∧ g1 = g2 ∧ seq1 = seq2 ∧ total1 = total2 := by
  cases source with
  | Compute => exact one.elim
  | Dcqcn =>
    obtain ⟨count, t, size, run, rfl⟩ := one
    obtain ⟨count', t', size', run', rfl⟩ := two
    obtain rfl := UScalar.eq_of_val_eq (size.trans size'.symm)
    have := same (run.symm.trans run')
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    exact ⟨rfl, rfl, rfl, rfl⟩
  | Rate =>
    obtain ⟨count, t, size, run, rfl⟩ := one
    obtain ⟨count', t', size', run', rfl⟩ := two
    obtain rfl := UScalar.eq_of_val_eq (size.trans size'.symm)
    have := same (run.symm.trans run')
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem SourceSteps.stepped {net : image.SimulationImage} {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    {next sourced seq total : U64} {o : Option Decision} {source : scalar.TickSource}
    (steps : SourceSteps net a d g next sourced o g' seq total source) :
    ∃ count, count.val = net.nodes.val.length ∧ Stepped a.target count next seq sourced total d g g' o := by
  cases source with
  | Compute => exact steps.elim
  | Dcqcn =>
    obtain ⟨count, t, size, run, rfl⟩ := steps
    exact ⟨count, size, dcqcn_step _ run _ rfl⟩
  | Rate =>
    obtain ⟨count, t, size, run, rfl⟩ := steps
    exact ⟨count, size, rate_step _ run _ rfl⟩

theorem rate_whole {node : event.NodeId} {count stop next sourced : U64} {a : event.Event} {d : image.PacketDescriptor}
    {g : image.FlowGeneratorState} {r : image.RateGenerator} (kind : g.kind = .Rate r) :
    Holds (scalar.source.rate node count stop a d g next sourced) fun res => ∀ o, res.1 = .Ok (some o) →
      d.size_bytes.val = min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) := by
  unfold scalar.source.rate
  rw [kind]
  unwind
  all_goals intro o eq
  all_goals first
    | (simp at eq; done)
    | exact whole_next ‹scalar.source.next_packet _ _ _ _ = _› ‹_›

theorem dcqcn_whole {node : event.NodeId} {count stop next sourced : U64} {full : Bool} {a : event.Event}
    {d : image.PacketDescriptor} {g : image.FlowGeneratorState} {record : Option dcqcn.DcqcnTransitionRecord}
    {s : image.DcqcnGenerator} (kind : g.kind = .Dcqcn s) :
    Holds (scalar.dcqcn.tick node count stop full a d g next sourced record) fun res => ∀ o, res.1 = .Ok (some o) →
      d.size_bytes.val = min s.rate.packet_size_bytes.val (s.rate.total_bytes.val - g.bytes_emitted.val) := by
  unfold scalar.dcqcn.tick
  rw [kind]
  unwind
  all_goals intro o eq
  all_goals first
    | (simp at eq; done)
    | exact whole_next ‹scalar.source.next_packet _ _ _ _ = _› ‹_›

/-- **The new packet of a source's tick** is of a sender that is not done, and has the size of its place. -/
theorem SourceSteps.new {net : image.SimulationImage} {a : Raw} {d f : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    {next sourced seq total : U64} {o : Option Decision} {source : scalar.TickSource} {sel}
    (steps : SourceSteps net a d g next sourced o g' seq total source) (counted : Counted sel g)
    (fresh : (settled o).2.2.1 = some f) : ¬Idle g ∧ Edges.Made (fixedOf g).2 f := by
  obtain ⟨_, _, stepped⟩ := steps.stepped
  cases stepped with
  | stale => cases fresh
  | step _ _ live =>
  refine ⟨live, ?_⟩
  cases source with
  | Compute => exact steps.elim
  | Rate =>
    obtain ⟨count, t, _, run, is⟩ := steps
    cases t with
    | none => cases is
    | some t =>
    cases is
    refine Edges.rate_new run fresh fun r kind => ⟨?_, rate_whole kind _ run _ rfl⟩
    unfold Counted at counted
    rw [kind] at counted
    exact counted
  | Dcqcn =>
    obtain ⟨count, t, _, run, is⟩ := steps
    cases t with
    | none => cases is
    | some t =>
    cases is
    refine Edges.dcqcn_new run fresh fun s kind => ⟨?_, dcqcn_whole kind _ run _ rfl⟩
    unfold Counted at counted
    rw [kind] at counted
    exact counted

/-- **Each new packet is of a sender of the host `h` that is not done**, and has the size of its place. -/
def New (y : Rust) (h : image.HostState) (b : Born) : Prop :=
  ∀ p ∈ b.ids, ∀ e, packets y p = some e → ∃ (i : Nat) (g : image.FlowGeneratorState), h.generators.val[i]? = some g ∧ ¬Idle g ∧
    e.descriptor.flow = g.flow ∧ Edges.Made (fixedOf g).2 e.descriptor

/-- **What the tick of a source does to its host.** `d` is the packet of the timer, and
    `free` says that the transmitter is idle. -/
def SourceTicks (d : image.PacketDescriptor) (k : Kept) (free : Bool) (a : Raw) (own : Option image.PacketDescriptor)
    (b : Born) : Prop :=
  ∃ source position g o g' seq total,
    k.owned d.flow (some (source, position)) ∧ k.state.generators.val[position.val]? = some g ∧
    SourceSteps k.net a d g k.state.next_payload_seq k.state.sourced_packets o g' seq total source ∧
    own = (if (settled o).1 then some d else none) ∧
    b = ⟨{ k.state with
             generators := k.state.generators.set position g', next_payload_seq := seq, sourced_packets := total },
          k.segments, [], (settled o).2.2.1.toList.map (·.id.val),
          (next a.target (settled o).2.1).toList ++ readyOps a free own⟩

theorem SourceTicks.once {d : image.PacketDescriptor} {k : Kept} {free : Bool} {a : Raw} {own own' : Option image.PacketDescriptor}
    {b b' : Born} (one : SourceTicks d k free a own b) (two : SourceTicks d k free a own' b') : own = own' ∧ b = b' := by
  obtain ⟨_, _, _, _, _, _, _, owner, at', step, rfl, rfl⟩ := one
  obtain ⟨_, _, _, _, _, _, _, owner', at'', step', rfl, rfl⟩ := two
  have := Kept.owned_once owner owner'
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  obtain rfl := Option.some.inj (at'.symm.trans at'')
  obtain ⟨rfl, rfl, rfl, rfl⟩ := step.once step'
  exact ⟨rfl, rfl⟩

/-- A tick makes a new packet only if it sends the one that it has. -/
private theorem sends_first {node : event.NodeId} {count next seq sourced total : U64} {d f : image.PacketDescriptor}
    {g g' : image.FlowGeneratorState} {o : Option Decision} (stepped : Stepped node count next seq sourced total d g g' o)
    (fresh : (settled o).2.2.1 = some f) : (settled o).1 = true := by
  cases stepped with
  | stale => cases fresh
  | step follows =>
    cases follows with
    | sent is => subst is; rfl
    | waits => cases fresh
    | ends => cases fresh

/-- What a shipped handler leaves: the host part, then the packets. -/
def Handled (SPRAY : Bool) (x y : Rust) (t : scalar.HostTables) (node : image.NodeDescriptor) (a : Raw) (d : image.PacketDescriptor)
    (source : scalar.TickSource) (position : Usize) (look : Look) (before out : Children) : Prop :=
  ∃ z o, Hosted x z t node a d position look before out
      (fun _ h g g' seq total => SourceSteps x.image a d g h.next_payload_seq h.sourced_packets o g' seq total source) (settled o) ∧
    SourceTick.Kept SPRAY z y a d (settled o)

theorem dcqcn_left {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {d : image.PacketDescriptor} {position : Usize}
    {before out : Children} {t : scalar.HostTables} {look : Look}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (owner : node.id = a.target)
    (reads : SourceProof.Reads x.packets look) (inv : SourceTick.Inv x.packets)
    (run : scalar.host.TransitionState.host_dcqcn_pacing_timer SPRAY x node a d position before = ok (.Ok (), y, out)) :
    Handled SPRAY x y t node a d .Dcqcn position look before out := by
  have host : ∀ {z record tick}, scalar.host.TransitionState.dcqcn_tick x node a d position none before = ok (.Ok tick, z, record, out) →
      SourceTick.Inv z.packets ∧ Hosted x z t node a d position look before out
        (fun _ h g g' seq total => SourceSteps x.image a d g h.next_payload_seq h.sourced_packets (tick.map dcqcnTick) g' seq total .Dcqcn)
        (settled (tick.map dcqcnTick)) := by
    intro z record tick ran
    obtain ⟨h, h', g, g', count, seq, total, port, hostAt, at', size, ⟨full, ticked⟩, went, stored, moved⟩ :=
      dcqcn_hosted whole table owner reads ran
    refine ⟨?_, h, h', g, g', count, seq, total, port, hostAt, at', size, ⟨count, tick, size, ?_, rfl⟩, went, stored, moved⟩
    · obtain ⟨_, rfl, _⟩ := moved; exact inv
    · rw [← owner]; exact dcqcn_quiet _ ticked _ rfl
  obtain ⟨z, record, ran | ⟨tick, w, ran, noted, store⟩⟩ := dcqcn_handled run
  · obtain ⟨inv', hosted⟩ := host ran
    exact ⟨y, _, hosted, .stale inv'⟩
  · obtain ⟨inv', hosted⟩ := host ran
    have packets := noted.recorded.packets
    have first : ∀ f, tick.fresh = some f → tick.emitted = true := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := hosted
      obtain ⟨_, _, stepped⟩ := steps.stepped
      exact fun _ is => sends_first stepped is
    obtain ⟨⟨ps, sprayer, rest⟩, books, kept, settles, mid, token, enters⟩ := stored_tick (by rw [packets]; exact inv') first store
    refine ⟨z, _, hosted, ⟨ps, sprayer, ?_⟩, books.frame noted.ledger rfl, kept, ?_, mid, ?_, enters⟩
    · obtain ⟨_, rfl⟩ := noted; exact .trans ⟨_, _, _, _, rfl⟩ rest
    · obtain ⟨_, rfl⟩ := noted; exact Settles.before (emitted := tick.emitted) settles rfl rfl rfl
    · unfold SourceTick.entries at token; rw [packets] at token; exact token

theorem rate_left {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {d : image.PacketDescriptor} {position : Usize}
    {before out : Children} {t : scalar.HostTables} {look : Look}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (owner : node.id = a.target)
    (reads : SourceProof.Reads x.packets look) (inv : SourceTick.Inv x.packets)
    (run : scalar.host.TransitionState.host_rate_pacing_timer SPRAY x node a d position before = ok (.Ok (), y, out)) :
    Handled SPRAY x y t node a d .Rate position look before out := by
  unfold scalar.host.TransitionState.host_rate_pacing_timer at run
  obtain ⟨⟨r, z, all⟩, ran, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok tick =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨h, h', g, g', count, seq, total, port, hostAt, at', size, ticked, went, stored, moved⟩ :=
    rate_hosted whole table owner reads ran
  have inv' : SourceTick.Inv z.packets := by obtain ⟨_, rfl, _⟩ := moved; exact inv
  have hosted : Hosted x z t node a d position look before all
      (fun _ h g g' seq total => SourceSteps x.image a d g h.next_payload_seq h.sourced_packets (tick.map rateTick) g' seq total .Rate)
      (settled (tick.map rateTick)) :=
    ⟨h, h', g, g', count, seq, total, port, hostAt, at', size, ⟨count, tick, size, by rw [← owner]; exact ticked, rfl⟩, went, stored, moved⟩
  cases tick with
  | none => cases same run; exact ⟨y, _, hosted, .stale inv'⟩
  | some tick =>
    obtain ⟨full, _, run⟩ := bound run
    obtain ⟨⟨v, tick'⟩, noted, run⟩ := bound run
    have eq : tick' = tick := by
      cases full with
      | true => simp only [ite_true] at noted; obtain ⟨_, _, noted⟩ := bound noted; cases same noted; rfl
      | false => simp only [Bool.false_eq_true, ite_false] at noted; cases same noted; rfl
    rw [eq] at run
    have first : ∀ f, tick.fresh = some f → tick.emitted = true := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := hosted
      obtain ⟨_, _, stepped⟩ := steps.stepped
      exact fun _ is => sends_first stepped is
    obtain ⟨⟨r1, w⟩, store, run⟩ := bound run
    cases same run
    obtain ⟨⟨ps, sprayer, rest⟩, books, kept, settles, mid, token, enters⟩ := stored_tick (w := { z with mechanism_transitions := v }) (by exact inv') first store
    exact ⟨z, _, hosted, ⟨ps, sprayer, .trans ⟨_, _, _, _, rfl⟩ rest⟩, books.frame rfl rfl, kept, Settles.before (emitted := tick.emitted) settles rfl rfl rfl, mid, token, enters⟩

/-- What a drop leaves of the packet itself. -/
theorem drop_leaves {m m' : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)} {p : Nat} {wait : Bool}
    (run : StoreSpec.drop m p wait = .ok m') : ∃ e, m p = some e ∧ (∀ q, q ≠ p → m' q = m q) ∧
      ∀ e', m' p = some e' → e'.descriptor = e.descriptor ∧ e'.resident.transmitters = e.resident.transmitters ∧
        0 < e'.resident.transmitters ∧ e'.resident.terminal = true := by
  unfold StoreSpec.drop at run
  split at run
  · cases run
  · rename_i e found
    have eq := Except.ok.inj run
    subst eq
    refine ⟨e, found, fun q other => ?_, fun e' now => ?_⟩
    · unfold StoreSpec.settle
      split <;> simp [StoreSpec.Map.erase, StoreSpec.Map.put, other]
    · unfold StoreSpec.settle at now
      split at now
      · simp [StoreSpec.Map.erase] at now
      · rename_i kept
        simp only [StoreSpec.Map.put, ite_true, Option.some.injEq] at now
        subst now
        refine ⟨rfl, rfl, Nat.pos_of_ne_zero fun free => kept ?_, rfl⟩
        have free : e.resident.transmitters = 0 := free
        simp [QueueSpec.Resident.released, QueueSpec.Resident.drop, free]

/-- What the packets are after a tick: the packet of the tick is `p`. -/
private theorem changes {m mid m' : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)} {p : Nat} {time : U64}
    {emitted terminal : Bool} {fresh : Option image.PacketDescriptor} {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : m p = some e) (new : ∀ f, fresh = some f → emitted = true)
    (token : SourceTick.Token m mid p time emitted terminal) (enters : Enters mid m' fresh) :
    (∀ q, q ≠ p → (∀ f, fresh = some f → q ≠ f.id.val) → m' q = m q) ∧
    (∀ f, fresh = some f → m f.id.val = none ∧ f.id.val ≠ p ∧ m' f.id.val = some ⟨f, none, ⟨0, false⟩⟩) ∧
    (emitted = true → m' p = some { e with sourceTime := some time.val }) ∧
    (emitted = false → terminal = false → m' p = m p) ∧
    (emitted = false → terminal = true → ∀ e', m' p = some e' → e'.descriptor = e.descriptor ∧
      e'.resident.transmitters = e.resident.transmitters ∧ 0 < e'.resident.transmitters ∧
      e'.resident.terminal = true) := by
  cases emitted with
  | true =>
    simp only [SourceTick.Token, ite_true] at token
    obtain ⟨e', at', rfl⟩ := token
    obtain rfl := Option.some.inj (at'.symm.trans stored)
    cases fresh with
    | none =>
      simp only [Enters] at enters
      subst enters
      exact ⟨fun q other _ => by simp [StoreSpec.Map.put, other], nofun, fun _ => by simp [StoreSpec.Map.put],
        nofun, nofun⟩
    | some f =>
      obtain ⟨absent, rfl⟩ := enters
      have ne : f.id.val ≠ p := by rintro is; rw [is] at absent; simp [StoreSpec.Map.put] at absent
      refine ⟨fun q other away => ?_, fun f' is => ?_, fun _ => ?_, nofun, nofun⟩
      · simp [StoreSpec.Map.put, other, away f rfl]
      · cases is; exact ⟨by simpa [StoreSpec.Map.put, ne] using absent, ne, by simp [StoreSpec.Map.put]⟩
      · simp [StoreSpec.Map.put, Ne.symm ne]
  | false =>
    cases fresh with
    | some f => exact absurd (new f rfl) (by simp)
    | none =>
      simp only [Enters] at enters
      subst enters
      cases terminal with
      | false =>
        simp only [SourceTick.Token, Bool.false_eq_true, ite_false] at token
        subst token
        exact ⟨fun _ _ _ => rfl, nofun, nofun, fun _ _ => rfl, nofun⟩
      | true =>
        simp only [SourceTick.Token, Bool.false_eq_true, ite_false, ite_true] at token
        obtain ⟨e', at', rest, own⟩ := drop_leaves token
        obtain rfl := Option.some.inj (at'.symm.trans stored)
        exact ⟨fun q other _ => rest q other, nofun, nofun, nofun, fun _ _ => own⟩

/-- The three cases of a step, and the stale token. -/
private theorem decided {node : event.NodeId} {count next seq sourced total : U64} {d : image.PacketDescriptor}
    {g g' : image.FlowGeneratorState} {o : Option Decision} (stepped : Stepped node count next seq sourced total d g g' o) :
    (∀ f, (settled o).2.2.1 = some f → (settled o).1 = true ∧
      event.PayloadId.from_node_sequence node count next = ok (some f.id) ∧ seq.val = next.val + 1 ∧
      f.flow = d.flow ∧ f.kind = .Data ∧ f.ecn_marked = false) ∧
    ((settled o).2.2.1 = none → seq = next) ∧
    (∀ id time, (settled o).2.1 = some (id, time) → (∃ f, (settled o).2.2.1 = some f ∧ f.id = id) ∨
      (settled o).2.2.1 = none ∧ (settled o).1 = false ∧ (settled o).2.2.2 = false ∧ id = d.id) ∧
    (∀ f, (settled o).2.2.1 = some f → ∃ time, (settled o).2.1 = some (f.id, time)) ∧
    (o ≠ none → (settled o).1 = false → (settled o).2.2.2 = false → ∃ time, (settled o).2.1 = some (d.id, time)) := by
  cases stepped with
  | stale _ none' _ => exact ⟨nofun, fun _ => none', nofun, nofun, fun is => absurd rfl is⟩
  | step follows =>
    cases follows with
    | sent is named more flow data plain =>
      subst is
      refine ⟨fun f is => ?_, nofun, fun id time is => ?_, fun f is => ?_, nofun⟩
      · cases is; exact ⟨rfl, named, more, flow, data, plain⟩
      · cases is; exact .inl ⟨_, rfl, rfl⟩
      · cases is; exact ⟨_, rfl⟩
    | waits same =>
      refine ⟨nofun, fun _ => same, fun id time is => ?_, nofun, fun _ _ _ => ⟨_, rfl⟩⟩
      cases is; exact .inr ⟨rfl, rfl, rfl, rfl⟩
    | ends same => exact ⟨nofun, fun _ => same, nofun, nofun, fun _ off on => by
      change (!_) = false at on; change _ = false at off; subst off; cases on⟩

/-- **The shipped tick of a source is a turn.** -/
theorem source_turn {SPRAY : Bool} {source : scalar.TickSource} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {position : Usize}
    {t : scalar.HostTables} {before out : Children} {h : image.HostState} {e : StoreSpec.Entry image.PacketDescriptor}
    (real : Real (hostStorage sentBits) x) (table : tableOf x.hosts = some t) (owner : node.id = a.target)
    (low : a.target.val < x.image.nodes.val.length) (stateAt : t.states.val[node.state_slot.val]? = some h)
    (older : Older x a h) (apart : a.payload ∉ h.queue.contents) (stored : packets x a.payload.val = some e)
    (data : e.descriptor.kind = .Data)
    (owned : (rowOf sentBits x node.state_slot.val h).rest.owned e.descriptor.flow (some (source, position)))
    (finds : ∀ {g}, h.generators.val[position.val]? = some g → g.flow = e.descriptor.flow)
    (counted : ∀ g ∈ h.generators.val, Counted h.roce_selective g)
    (steers : Steers SPRAY x) (bare : ¬Noted x a.payload.val)
    (left : Handled SPRAY x y t node a e.descriptor source position (fun p => StoreProof.storeView x.packets p.val) before out) :
    ∃ h' own b, Turn SPRAY x y node.state_slot.val a h h' own b before out ∧
      SourceTicks e.descriptor (rowOf sentBits x node.state_slot.val h).rest (idle (hostOf sentBits x node.state_slot.val h)) a own b ∧
      New y h b := by
  obtain ⟨z, o, ⟨h0, hN, g, g', _, seq, total, port, state0, generatorAt, _, steps, went, ⟨⟨gens, eqN⟩, put⟩, states', rfl, set'⟩,
    ⟨ps, sprayer, summary, observed, departures, mechanism, rfl⟩, books, inv, settles, mid, token, enters⟩ := left
  obtain rfl := Option.some.inj (state0.symm.trans stateAt)
  obtain ⟨count, size, stepped⟩ := steps.stepped
  obtain ⟨new, old, timer, again, waits⟩ := decided stepped
  have fresh' : o ≠ none := sorry
  have id := stored_id real.store stored
  rw [id] at token
  obtain ⟨others, made, sent, stays, ended⟩ := changes stored (fun f is => (new f is).1) token enters
  generalize eqT : settled o = tick at *
  obtain ⟨emitted, after, fresh, terminal⟩ := tick
  replace waits := waits fresh'
  dsimp only at new old timer again waits others made sent stays ended went settles books
  let y : Rust := { x with
    hosts := retable x.hosts { t with states := states' }, packets := ps, summary := summary, observed_packets := observed
    departures := departures, mechanism_transitions := mechanism, spray := sprayer }
  let own : Option image.PacketDescriptor := if emitted then some e.descriptor else none
  have kept : ∀ p, p ≠ a.payload.val → (∀ f, fresh = some f → p ≠ f.id.val) → packets y p = packets x p := others
  have issued : ∀ f, fresh = some f → packets x f.id.val = none ∧ f.id.val ≠ a.payload.val ∧
      packets y f.id.val = some ⟨f, none, ⟨0, false⟩⟩ ∧
      f.id.val % x.image.nodes.val.length = a.target.val ∧ f.id.val / x.image.nodes.val.length = h0.next_payload_seq.val := by
    intro f is
    obtain ⟨l, r⟩ := cursor_refines _ _ _ _ (new f is).2.1 (by rw [size]; exact low)
    rw [size] at l r
    exact ⟨(made f is).1, (made f is).2.1, (made f is).2.2, l, r⟩
  obtain ⟨mids, some', first, second⟩ := went.events
  obtain ⟨rows1, batch1, wires1, _, count1, all1⟩ := offered first
  obtain ⟨rows2, batch2, wires2, _, count2, all2⟩ := offered second
  have wake : SourceTick.idle (SourceTick.view h0 g x.packets).port = idle (hostOf sentBits x node.state_slot.val h0) :=
    (idle_host sentBits x _ h0).symm
  have ready' : (if emitted && SourceTick.idle (SourceTick.view h0 g x.packets).port then
      some (ready a.target a e.descriptor) else none).toList = readyOps a (SourceTick.idle (SourceTick.view h0 g x.packets).port) own := by
    simp only [own, readyOps]
    cases emitted <;> cases SourceTick.idle (SourceTick.view h0 g x.packets).port <;> rfl
  rw [owner] at wires1 count1 all1
  simp only [ready'] at wires2 count2
  have gensEq : gens = h0.generators.set position g' := by
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq]
    rw [eqN] at put
    exact put
  let ops := (next a.target after).toList ++ readyOps a (SourceTick.idle (SourceTick.view h0 g x.packets).port) own
  have wires : (rows1 ++ rows2).map Recorded.wire = emits a h0.next_origin_seq.val ops := by
    rw [List.map_append, wires1, wires2, emits_append, count1]; rfl
  have named := rows_named wires
  have plain : ∀ r ∈ rows1 ++ rows2, r.marked = false := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_, _, _, _, _, plain⟩ := all1 r mem; exact plain
    · obtain ⟨_, _, _, _, _, plain⟩ := all2 r mem; exact plain
  -- Each event is the ready event or the next timer.
  have each : ∀ o ∈ ops, o.target = a.target ∧ (o.kind = .TxReady ∨ o.kind = .PacingTimer ∧
      ∃ time, after = some (o.payload, time)) := by
    intro o mem
    rcases List.mem_append.mp mem with mem | mem
    · simp only [next, Option.mem_toList, Option.map_eq_some_iff] at mem
      obtain ⟨⟨p, time⟩, is, rfl⟩ := mem
      exact ⟨rfl, .inr ⟨rfl, time, is⟩⟩
    · unfold readyOps at mem
      split at mem
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at mem
        obtain ⟨_, _, rfl⟩ := mem
        exact ⟨rfl, .inl rfl⟩
      · cases mem
  have kinds : (ops.map fun o => kind o.kind).count .pacingTimer ≤ 1 := by
    simp only [ops, readyOps, next]
    cases after <;> cases own <;> cases SourceTick.idle (SourceTick.view h0 g x.packets).port <;> simp [ready, kind]
  have drawn : emitted = true → Drawn SPRAY x y e.descriptor := fun on => by
    rw [on] at settles
    exact steers.drawn settles (id ▸ bare)
  have rests : emitted = false → KeepsPaths x y := fun off => by
    rw [off] at settles
    have keeps : KeepsPaths { x with hosts := retable x.hosts { t with states := states' } } y := settles.1
    exact keeps.around rfl rfl rfl rfl rfl
  have ownIs : ∀ d, own = some d → emitted = true ∧ d = e.descriptor := by
    intro d is
    simp only [own] at is
    cases emitted with
    | true => exact ⟨rfl, (Option.some.inj is).symm⟩
    | false => cases is
  refine ⟨hN, own, ⟨erase hN, (rowOf sentBits x node.state_slot.val h0).rest.segments, [], fresh.toList.map (·.id.val), ops⟩, ?_, ?_, ?_⟩
  rotate_left
  · refine ⟨source, position, g, o, g', seq, total, owned, generatorAt, steps, by rw [eqT], ?_⟩
    rw [eqT]
    simp only [ops, wake, eqN, gensEq]
    rfl
  · intro p inside e' now
    obtain ⟨f, is, rfl⟩ : ∃ f, fresh = some f ∧ f.id.val = p := by simpa [Born.ids] using inside
    obtain rfl := Option.some.inj ((issued f is).2.2.1.symm.trans now)
    obtain ⟨busy, made⟩ := steps.new (counted g (List.mem_of_getElem? generatorAt)) (by rw [eqT]; exact is)
    exact ⟨position.val, g, generatorAt, busy, (new f is).2.2.2.1.trans (finds generatorAt).symm, made⟩
  have looks : ∀ p : event.PayloadId, ((StoreProof.storeView x.packets p.val).map TcpTimeout.shows) = seesIn (packets x) p.val := by
    intro p
    unfold seesIn
    rw [← show (StoreProof.storeView x.packets p.val).map StoreProof.entryOf = packets x p.val from rfl, Option.map_map]
    rfl
  have stay : ∀ p : event.PayloadId, p ∈ h0.queue.contents → seesIn (packets y) p.val = seesIn (packets x) p.val := by
    intro p waits
    unfold seesIn
    rw [kept p.val (fun is => apart (UScalar.eq_of_val_eq is ▸ waits)) fun f is same => ?_]
    obtain ⟨_, _, _, l, r⟩ := issued f is
    have := older p waits (by rw [same]; exact l)
    rw [same, r] at this
    exact Nat.lt_irrefl _ this
  have ids : ∀ p, p ∈ ([] : List image.PacketDescriptor).map (·.id.val) ++ fresh.toList.map (·.id.val) → ∃ f, fresh = some f ∧ f.id.val = p := by
    intro p inside; simpa using inside
  refine
    { old := by rw [table_states table]; exact stateAt
      states := by rw [states_retable, table_states table]; exact set', index := layout_retable table, other := ⟨rfl, rfl, rfl, rfl⟩, tables := ⟨rfl, rfl⟩, calm := Calm.wrote ⟨rfl, rfl, tabled_retable table⟩ rfl
      erased := rfl, flows := ?flows, line := ?line, wake := ?wake, busy := by rw [eqN], departed := by rw [eqN], records := by rw [eqN]
      sends := ⟨rows1 ++ rows2, _, batch_append batch1 batch2, wires, ?cursor, ?brings, ?own, ?one, ?fate⟩
      due := fun o mem is => (List.mem_append.mp mem).elim (fun mem => by
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
        cases is) fun mem => readyOps_due o mem
      mine := ?mine
      inv := inv, distinct := ?distinct, absent := ?absent, enters := ?enters, kept := ?kept
      grows := ?grows, numbered := ?numbered, paths := ?paths, noted := ?noted, chosen := ?chosen
      booked := ?booked, fresh := nofun }
  case flows =>
    rw [put, List.map_set]
    have flow : g'.flow = g.flow := by
      have := congrArg Prod.fst (stepped.fixed)
      exact this
    dsimp only
    rw [flow]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    split
    · rename_i here; subst here
      obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp generatorAt
      simp [fits, at']
    · rfl
  case line =>
    have queue : hN.queue.contents = port.queue.contents := by rw [eqN]
    rw [queue, went.queue]
    change ((if emitted then _ else h0.queue.contents).map (·.val), ((if emitted then _ else h0.queue.contents).map (·.val)).map (seesIn (packets y))) = _
    cases emitted with
    | false =>
      simp only [own, joining, Bool.false_eq_true, ite_false, Option.toList_none, List.append_nil, line, List.foldl_nil]
      congr 1
      rw [List.map_map, List.map_map]
      exact List.map_congr_left stay
    | true =>
      refine entered_line rfl (fun p _ => looks p) stay ?_
      unfold seesIn
      rw [id, show packets y a.payload.val = _ from sent rfl]
      rfl
  case wake =>
    rw [eqN]
    refine went.pending.trans ?_
    rw [show ops = _ from rfl, List.any_append, waking_next, waking_ready]
    cases emitted <;> simp [own, SourceTick.view, SourceTick.idle]
  case cursor =>
    rw [eqN]
    change port.next_origin_seq.val = _
    rw [count2, count1, List.length_append, Nat.add_assoc]; rfl
  case brings =>
    intro j later
    let F : event.NodeId × event.EventKind × event.PayloadId → Option Nat := fun t => match t.2.1 with
      | .PacketArrival => some t.2.2.val
      | .PacingTimer => if t.2.2.val ∈ j.later then some t.2.2.val else none
      | _ => none
    have eq : (rows1 ++ rows2).filterMap j.brings = (ops.map fun o => (o.target, o.kind, o.payload)).filterMap F := by
      rw [← named, List.filterMap_map]; rfl
    refine eq.trans ?_
    rw [List.filterMap_map]
    change ops.filterMap (fun o => F (o.target, o.kind, o.payload)) = fresh.toList.map (·.id.val)
    have none' : (readyOps a (SourceTick.idle (SourceTick.view h0 g x.packets).port) own).filterMap
        (fun o => F (o.target, o.kind, o.payload)) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro o mem
      unfold readyOps at mem
      split at mem
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at mem
        obtain ⟨_, _, rfl⟩ := mem
        rfl
      · cases mem
    simp only [ops, List.filterMap_append, none', List.append_nil]
    cases f : fresh with
    | some f' =>
      obtain ⟨time, next'⟩ := again f' f
      simp [next', next, F, later, f]
    | none =>
      cases n : after with
      | none => rfl
      | some p => simp [next, F, later, f]
  case own =>
    intro r mem
    obtain ⟨o', inside, target, k, payload⟩ := row_of named mem
    refine .inl ⟨target.trans (each o' inside).1, plain r mem, ?_⟩
    rw [k, payload]
    rcases (each o' inside).2 with is | ⟨is, time, next'⟩
    · exact .inl is
    · refine .inr (.inr ⟨is, ?_⟩)
      rcases timer _ _ next' with ⟨f, new', same⟩ | ⟨_, off, _, same⟩
      · exact .inl (by simp [new', same])
      · exact .inr (.inl ⟨by simp [own, off], by rw [same]; exact id⟩)
  case one =>
    intro r mem r' mem' is is' _ _
    refine only_one (f := fun r : EventProof.Recorded => kind r.event.kind) (v := .pacingTimer) ?_ mem mem' (by rw [is]; rfl) (by rw [is']; rfl)
    have := congrArg (List.map fun t : event.NodeId × event.EventKind × event.PayloadId => kind t.2.1) named
    simp only [List.map_map] at this
    exact (congrArg (List.count _) this).trans_le kinds
  case fate =>
    cases emitted with
    | true => exact .queued stored (by rw [data]; rfl) (sent rfl)
    | false =>
      cases terminal with
      | false =>
        refine .same (stays rfl rfl) fun _ _ _ => ?_
        obtain ⟨time, is⟩ := waits rfl rfl
        have inside : (⟨a.target, .PacingTimer, e.descriptor.id, time⟩ : scalar.ChildEmission) ∈ ops :=
          List.mem_append_left _ (by simp [next, is])
        have listed := List.mem_map_of_mem (f := fun o : scalar.ChildEmission => (o.target, o.kind, o.payload)) inside
        rw [← named] at listed
        obtain ⟨r, mem, eq⟩ := List.mem_map.mp listed
        exact ⟨r, mem, .inr (congrArg (·.2.1) eq), (congrArg (·.2.2.val) eq).trans id⟩
      | true =>
        refine .ended stored (.inl (by rw [data]; rfl)) (ended rfl rfl) ?_
        rintro ⟨r, mem, k, same⟩
        obtain ⟨o', inside, _, k', payload⟩ := row_of named mem
        rcases (each o' inside).2 with is | ⟨is, time, next'⟩
        · rw [k', is] at k; simp at k
        · rcases timer _ _ next' with ⟨f, new', _⟩ | ⟨_, _, off, _⟩
          · have := (new f new').1; cases this
          · cases off
  case mine =>
    intro d is
    obtain ⟨_, rfl⟩ := ownIs d is
    unfold TcpTimeout.sends
    rw [List.any_eq_true]
    exact ⟨g, List.mem_of_getElem? generatorAt, by simpa using finds generatorAt⟩
  case distinct => cases fresh <;> simp [Born.ids]
  case absent =>
    intro p inside
    obtain ⟨f, is, rfl⟩ := ids p inside
    exact ⟨(issued f is).1, (issued f is).2.1⟩
  case enters =>
    intro p inside
    obtain ⟨f, is, rfl⟩ := ids p inside
    obtain ⟨_, _, _, flow, data', plain'⟩ := new f is
    refine ⟨f, none, (issued f is).2.2.1, ?_, .inl (by rw [data']; rfl), fun _ => by rw [data']; rfl, fun _ => .inl data', plain'⟩
    unfold TcpTimeout.sends
    rw [flow, List.any_eq_true]
    exact ⟨g, List.mem_of_getElem? generatorAt, by simpa using finds generatorAt⟩
  case kept =>
    intro p absent other
    refine kept p other fun f is same => absent ?_
    simp [Born.ids, is, same]
  case grows =>
    rw [show (erase hN).next_payload_seq = seq by rw [eqN]; rfl]
    cases f : fresh with
    | none => rw [old f]
    | some f' => have := (new f' f).2.2.1; omega
  case numbered =>
    intro p inside
    obtain ⟨f, is, rfl⟩ := ids p inside
    obtain ⟨_, _, _, l, r⟩ := issued f is
    refine ⟨l, r.ge, ?_⟩
    rw [show (erase hN).next_payload_seq = seq by rw [eqN]; rfl, r, (new f is).2.2.1]
    omega
  case booked =>
    cases emitted <;> exact books.frame rfl rfl
  case chosen =>
    intro p inside
    obtain ⟨d, is, rfl⟩ := List.mem_map.mp inside
    obtain ⟨on, rfl⟩ := ownIs d (by simpa [joining] using is)
    rw [id]
    exact (drawn on).chosen (e := { e with sourceTime := some a.key.time_ns.val }) rfl (sent on)
  case paths =>
    cases on : emitted with
    | true => exact (drawn on).adds
    | false => exact (rests on).adds
  case noted =>
    intro p now
    cases on : emitted with
    | true =>
      refine ((drawn on).noted p now).imp_right fun is => ?_
      simp [joining, own, on, is]
    | false => exact .inl (noted_same (rests on) steers.choosing now)

/-- The tick keeps what the run says of the host's senders. -/
theorem SourceTicks.renewed {d : image.PacketDescriptor} {k : Kept} {free : Bool} {a : Raw}
    {own : Option image.PacketDescriptor} {b : Born} (does : SourceTicks d k free a own b) : Renewed k { k with state := b.state, segments := b.segments } := by
  obtain ⟨source, position, g, o, g', seq, total, _, at', steps, _, rfl⟩ := does
  obtain ⟨_, _, stepped⟩ := steps.stepped
  have fixed := stepped.fixed
  have flow : g'.flow = g.flow := congrArg Prod.fst fixed
  have idle : Idle g → Idle g' := fun rests => by
    cases stepped with
    | stale same => rw [same]; exact rests
    | step _ _ live => exact absurd rests live
  have counted : ∀ sel, Counted sel g → Counted sel g' := fun sel c => by
    cases stepped with
    | stale same => rw [same]; exact c
    | step _ _ _ keeps => exact keeps sel c
  refine .sends (fun j g0 there rests => ?_) (fun all g0 mem => ?_) ?_ rfl rfl rfl (fun j g0 g1 there now tcp => ?_)
  · by_cases here : j = position.val
    · subst here
      obtain rfl := Option.some.inj (at'.symm.trans there)
      refine ⟨g', ?_, flow, idle rests⟩
      simp only [alloc.vec.Vec.set_val_eq]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1
    · refine ⟨g0, ?_, rfl, rests⟩
      simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm here)]
      exact there
  · simp only [alloc.vec.Vec.set_val_eq] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact all g0 old
    · exact counted _ (all g (List.mem_of_getElem? at'))
  · simp only [alloc.vec.Vec.set_val_eq]
    exact set_view at' _ fixed
  · simp only [alloc.vec.Vec.set_val_eq] at now
    by_cases here : j = position.val
    · subst here
      obtain rfl := Option.some.inj (at'.symm.trans there)
      obtain rfl := Option.some.inj ((List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1).symm.trans now)
      obtain ⟨t, is⟩ := tcp
      cases stepped with
      | stale same => rw [same]; exact .same
      | step _ _ _ _ untcp => exact absurd is (untcp t)
    · rw [List.getElem?_set_ne (Ne.symm here)] at now
      exact Option.some.inj (there.symm.trans now) ▸ .same

/-- **A timer whose flow has no sender here** leaves everything as it was. -/
theorem quiet_turn {SPRAY : Bool} {x : Rust} {slot : Nat} {a : Raw} {before : Children} {h : image.HostState}
    (real : Real (hostStorage sentBits) x) (stateAt : (states x.hosts)[slot]? = some h)
    (token : ∀ e, packets x a.payload.val = some e → ¬Deferred (kindOf e.descriptor.kind)) :
    Turn SPRAY x x slot a h h none ⟨erase h, (rowOf sentBits x slot h).rest.segments, [], [], []⟩ before before where
  old := stateAt
  states := by
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp stateAt
    rw [← eq, List.set_getElem_self]
  index := rfl
  other := ⟨rfl, rfl, rfl, rfl⟩
  tables := ⟨rfl, rfl⟩
  calm := Calm.wrote ⟨rfl, rfl, rfl⟩ rfl
  erased := rfl
  flows := rfl
  line := rfl
  wake := by simp
  busy := rfl
  departed := rfl
  records := rfl
  sends := ⟨[], _, .nil _ _, rfl, rfl, fun _ _ => rfl, nofun, nofun, .same rfl fun e at' deferred => absurd deferred (token e at')⟩
  due := nofun
  mine := nofun
  inv := real.store
  distinct := .nil
  absent := nofun
  enters := nofun
  kept _ _ _ := rfl
  grows := Nat.le_refl _
  numbered := nofun
  paths := .of rfl rfl
  noted _ now := .inl now
  chosen := nofun
  booked := .refl x
  fresh := nofun

end DispatchProof.HostArm
