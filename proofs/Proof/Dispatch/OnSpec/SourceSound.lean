import Proof.Dispatch.HostMoves
import Proof.Dispatch.OnSpec.Senders
import Proof.Source.Admit
import Proof.Source.Preserve

/-! # The state of a constant source in a run

`SourceSpec.Constant.Consistent` says that the source counted its packets and bytes, and that its next emission is the
one of the specification. The checks of the validator say so at the start (`Constants`). Each packet that the source makes
keeps it so, and no other call writes a constant source (`Steady.moved`). So it holds in the whole run (`emitters_steady`).

The step of the source does not check the size of the packet that arrives. So the invariant needs that size
(`Constants.size`): the source made the packet, or it is a packet of the image. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Start

/-- **The sender `g` that started as `g₀` keeps to its specification**, if `g₀` is a constant source. The configuration
    never changes. -/
def Steady (stop : U64) (g₀ g : image.FlowGeneratorState) : Prop := ∀ c, g₀.kind = .Constant c → g.kind = .Constant c ∧
  (SourceProof.spec c).Consistent stop.val g.packets_emitted.val g.bytes_emitted.val (SourceProof.next g.next_emission)

/-- **The checks of the validator for constant sources**, on each host without stages. `whole` is about the data packets of the
    image. The validator checks it only for the packet that a source sends next. The compiler makes no other packet of such a source. -/
structure Constants (im : image.SimulationImage) : Prop where
  checked : ∀ s ∈ im.host_states.val, ¬Staged s.stages.val → ∀ g ∈ s.generators.val, ∀ c, g.kind = .Constant c →
    validate.source.constant_shape c = ok (.Ok ()) ∧ ∃ left, validate.source.constant_remaining g c = ok (.Ok left) ∧
      ∃ (P T : Type) (read : core.ops.function.Fn P event.PayloadId (Option image.PacketDescriptor))
        (count : core.ops.function.Fn T (event.PayloadId × U64) Usize) (packets : P) (arrivals : T) (active : Bool),
        validate.source.constant_emission read count g c left im.stop_time_ns packets arrivals = ok (.Ok active)
  whole : ∀ q ∈ im.initial_packets.val, kindOf q.kind = .data → ∀ s ∈ im.host_states.val, ¬Staged s.stages.val → ∀ g ∈ s.generators.val, ∀ c,
    g.kind = .Constant c → g.flow = q.flow → q.size_bytes = c.packet_size_bytes

variable {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept}

/-- **A packet that arrives at a constant source has the size of the source.** -/
theorem Constants.size (check : Constants net) (flat : Unstaged net) (one : OneSender net) (now : OccursAt net slot k) {i : Nat}
    {g : image.FlowGeneratorState} {c : image.ConstantGenerator} (at' : k.state.generators.val[i]? = some g) (kind : g.kind = .Constant c)
    {packet : image.PacketDescriptor} (told : Given net (factsOf packet) ∨ Edges.Fits net (factsOf packet))
    (data : kindOf packet.kind = .data) (flow : g.flow = packet.flow) : packet.size_bytes = c.packet_size_bytes := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  rw [state] at at'
  obtain ⟨s₀, inS, g₀, inG, eq, _⟩ := Edges.source still (slot := slot) (l := s.generators.val) (by simp [senders, host]) at'
  have own : g₀.flow = packet.flow := (congrArg Prod.fst eq).trans flow
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
  rename_i c₀
  have same : c₀.packet_size_bytes = c.packet_size_bytes := by simp only [Transport.constant.injEq] at eq; exact eq.1
  rw [← same]
  rcases told with ⟨⟨q, inQ, facts⟩, _⟩ | fits
  · have size : q.size_bytes = packet.size_bytes := congrArg Facts.size facts
    rw [← size]
    exact check.whole q inQ ((congrArg Facts.kind facts).trans data) s₀ inS (flat s₀ inS) g₀ inG c₀ old (own.trans (congrArg Facts.flow facts).symm)
  · have sends := fits.2
    simp only [factsOf, data] at sends
    obtain ⟨s₁, inS₁, g₁, inG₁, flow₁, _, _, whole⟩ := sends
    obtain rfl := one.single s₁ inS₁ g₁ inG₁ s₀ inS g₀ inG (flow₁.trans own.symm)
    exact whole c₀.packet_size_bytes c₀.first_departure_ns (by simp [fixedOf, old])
      (SourceProof.shape_ok c₀ (check.checked s₀ inS (flat s₀ inS) g₁ inG c₀ old).1).2.1

/-- The checks of the validator are about each constant source of the image. -/
theorem Constants.start (check : Constants net) (flat : Unstaged net) :
    ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, Steady net.stop_time_ns g g := by
  intro s inS g inG c kind
  obtain ⟨shape, left, remains, _, _, _, _, _, _, _, emission⟩ := check.checked s inS (flat s inS) g inG c kind
  exact ⟨kind, (SourceProof.constant_admitted _ _ _ _ g c left net.stop_time_ns _ shape remains emission).1⟩

section
variable {g g' : image.FlowGeneratorState} {c : image.ConstantGenerator}

/-- **A step of the source that returns was due.** -/
theorem constant_due {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' : U64} {out}
    (step : scalar.source.constant node nodes stop a packet g seq = ok (.Ok out, g', seq')) : ∃ c, g.kind = .Constant c ∧
      g.next_emission.status = .Scheduled ∧ g.next_emission.departure_time_ns = a.key.time_ns ∧ g.next_emission.payload = a.payload := by
  obtain ⟨_, c, kind, _⟩ | ⟨c, kind⟩ : (∃ _ : Unit, ∃ c, g.kind = .Constant c ∧ True) ∨ ∃ c, g.kind = .Constant c := by
    have all : Sizes.Holds (scalar.source.constant node nodes stop a packet g seq) fun res => ∀ t, res.1 = .Ok t → ∃ c, g.kind = .Constant c := by
      unfold scalar.source.constant
      unwind
      all_goals intro t eq
      all_goals first
        | (simp at eq; done)
        | exact ⟨_, ‹g.kind = .Constant _›⟩
    exact .inr (all _ step _ rfl)
  all_goals
    refine ⟨c, kind, ?_⟩
    unfold scalar.source.constant at step
    simp only [SourceProof.ne_status, SourceProof.ne_payload, bind_ok] at step
    by_cases status : g.next_emission.status = .Scheduled
    case neg => cases is : g.next_emission.status <;> simp_all [SourceProof.status]
    by_cases time : g.next_emission.departure_time_ns = a.key.time_ns
    case neg => simp [status, time] at step
    by_cases token : g.next_emission.payload = a.payload
    case neg => simp [status, time, token] at step
    exact ⟨status, time, token⟩

/-- **The step of a constant source is the one of the specification**, and it keeps the source consistent. -/
theorem constant_emits {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' : U64} {out}
    (step : scalar.source.constant node nodes stop a packet g seq = ok (.Ok out, g', seq')) (kind : g.kind = .Constant c)
    (size : packet.size_bytes = c.packet_size_bytes)
    (good : (SourceProof.spec c).Consistent stop.val g.packets_emitted.val g.bytes_emitted.val (SourceProof.next g.next_emission)) :
    SourceProof.Emitted c stop node nodes seq packet g g' out seq' ∧ g'.kind = .Constant c ∧
      (SourceProof.spec c).Consistent stop.val g'.packets_emitted.val g'.bytes_emitted.val (SourceProof.next g'.next_emission) := by
  obtain ⟨_, _, due⟩ := constant_due step
  obtain ⟨_, _, _, run, spec⟩ := SourceProof.constant_refines node nodes stop a packet g c seq kind due size good
  have eq := Completion.same (step.symm.trans run)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have spec : SourceProof.Emitted c stop node nodes seq packet g g' out seq' := spec
  have ⟨counted, sent, next, _, _, _, kind', _⟩ := spec
  refine ⟨spec, kind'.trans kind, ?_⟩
  rw [counted, sent, next]
  exact SourceSpec.Constant.emit_consistent _ _ _

/-! ## The other calls refuse a constant source -/

/-- The restart after a pause serves only queue pairs. -/
theorem constant_unrestarted {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
    {a : Raw} {stop : U64} {pairs records o records'} (kind : g.kind = .Constant c)
    (step : scalar.pfc.resume.restart_one read a stop g pairs ctx records = ok (.Ok o, g', records')) : False := by
  have all : Sizes.Holds (scalar.pfc.resume.restart_one read a stop g pairs ctx records)
      fun res => ∀ t, res.1 = .Ok t → False := by
    unfold scalar.pfc.resume.restart_one scalar.selective.resume_one
    simp only [kind]
    unwind
    all_goals intro t eq; simp at eq
  exact all _ step _ rfl

/-- No pair ticks for a constant source. -/
theorem constant_unticked {HPCC some : Bool} {x next sourced pfc sel rows t seq total pfc' sel' rows'} (kind : g.kind = .Constant c)
    (step : scalar.host.pair.tick (transportOf g.kind some) HPCC x g next sourced pfc sel rows =
      ok (.Ok t, g', seq, total, pfc', sel', rows')) : False := by
  rw [kind] at step
  cases some with
  | false =>
    have all : Sizes.Holds (scalar.host.pair.go_back_n HPCC x g next sourced pfc rows) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.host.pair.go_back_n
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    change scalar.host.pair.tick scalar.host.pair.GO_BACK_N _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_left rfl] at step
    obtain ⟨⟨_, _, _, _, _, _⟩, step, done⟩ := Completion.bound step
    cases Completion.same done
    exact all _ step _ rfl
  | true =>
    have all : Sizes.Holds (scalar.host.pair.selective_repeat x g next sourced pfc sel rows) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.host.pair.selective_repeat
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    change scalar.host.pair.tick scalar.host.pair.SELECTIVE _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_right (by simp [scalar.host.pair.GO_BACK_N, scalar.host.pair.SELECTIVE]), ite_eq_left rfl] at step
    exact all _ step _ rfl

/-- No rate source and no DCQCN source ticks for it. -/
theorem constant_untimed {a : Raw} {d next sourced seq total o source} (kind : g.kind = .Constant c)
    (step : SourceSteps net a d g next sourced o g' seq total source) : False := by
  cases source with
  | Compute => exact step.elim
  | Dcqcn =>
    obtain ⟨_, _, _, run, _⟩ := step
    obtain ⟨_, is⟩ := due run
    cases kind.symm.trans is.1
  | Rate =>
    obtain ⟨nodes, _, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.source.rate a.target nodes net.stop_time_ns a d g next sourced) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.source.rate
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    exact all _ step _ rfl

/-- **No other listed call writes a constant source**, on a host without stages. The feedback counter is no part of its state. The
    two exceptions are the arrival of its own packet and a pacing timer, which may be for a stage message. -/
theorem Steady.moved {HPCC : Bool} {a : Raw} {stop : U64} {g₀ : image.FlowGeneratorState} (move : Moved HPCC k a g g')
    (alone : ¬Staged k.state.stages.val) (other : a.kind ≠ .PacketArrival) (still : a.kind ≠ .PacingTimer) (old : Steady stop g₀ g) :
    Steady stop g₀ g' := by
  intro c is
  obtain ⟨kind, good⟩ := old c is
  cases move with
  | start staged _ => exact absurd staged alone
  | tallied one => exact ⟨kind, good⟩
  | roceAck what step => obtain ⟨_, _, _, _, _, kind', _⟩ := step; cases kind.symm.trans kind'
  | restart step => exact (constant_unrestarted kind step).elim
  | pairTimeout own step =>
    rcases step with ⟨_, _, kind', _⟩ | ⟨_, _, _, kind', _⟩ | ⟨_, kind', _⟩ | ⟨_, kind', _⟩ <;> cases kind.symm.trans kind'
  | pairTick here own which size step => exact (constant_unticked kind step).elim
  | selectiveAck own step =>
    obtain ⟨_, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
  | hpccAck on step =>
    obtain ⟨_, _, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
  | tcpAck route step => unfold scalar.tcp.feedback at step; simp [kind] at step
  | tcpSend step => unfold scalar.tcp.prepare at step; simp [kind] at step
  | tcpFirst step => unfold scalar.tcp.initial at step; simp [kind] at step
  | tcpExpire step => unfold scalar.tcp.timeout at step; simp [kind] at step
  | constant => exact absurd ‹a.kind = .PacketArrival› other
  | source step => exact (constant_untimed kind step).elim
  | cnp step => obtain ⟨_, is⟩ := noticed step; cases kind.symm.trans is
  | ends => exact absurd ‹a.kind = .PacingTimer› still

end

/-! ## The whole run -/

/-- The image has no stage message if it has no stages. The validator accepts such a packet only for a stage. -/
def Silent (im : image.SimulationImage) : Prop := ∀ q ∈ im.initial_packets.val, q.kind = .StageNotify → Edges.Noticed im q.flow

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- Two descriptors with the same facts are both stage messages, or neither is. -/
theorem notice_kind {k : image.PacketKind} : kindOf k = .stageNotify ↔ k = .StageNotify := by
  cases k <;> simp [kindOf]

/-- **What the run says of the packet of a pacing timer.** -/
theorem told_timed (fits : r.fits = Edges.Fits r.net) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw}
    {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacingTimer)
    (carries : Deferred (r.image.packetIdentity a.payload.val).kind) {u : Content} (known : r.values.timed a.payload.val = some u) :
    Given r.net (factsOf u.2) ∨ Edges.Fits r.net (factsOf u.2) := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have during : r.During x s := inv.2.2.2.2.2.2.2
  obtain ⟨c, here, there, _⟩ := during.carries _ pending ⟨congrArg EventProof.kind kind, carries⟩
  cases Option.some.inj (there.symm.trans known)
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp here
  split at is
  · cases is
  · obtain rfl := Option.some.inj is
    have := during.fits _ (factsOf e.descriptor) (by change (SwitchArm.packets x _).map _ = _; rw [stored]; rfl)
    have this : Given r.net _ ∨ r.fits _ := this.imp (·.2) id
    rwa [fits] at this

/-- **No pacing timer of a run without stages is for a stage message.** -/
theorem unnoticed (fits : r.fits = Edges.Fits r.net) (silent : Silent r.net) (flat : Unstaged r.net) {x : Rust} {s : MachineState Rows}
    (sync : Synced r.image r.shape x s) {a : Raw} {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacingTimer)
    (carries : Deferred (r.image.packetIdentity a.payload.val).kind) {u : Content} (known : r.values.timed a.payload.val = some u) :
    u.2.kind ≠ .StageNotify := by
  intro is
  obtain ⟨h, inS, _, _, w, _, _, stage, _⟩ : Edges.Noticed r.net u.2.flow := by
    rcases told_timed fits sync pending kind carries known with ⟨⟨q, inQ, facts⟩, _⟩ | fits
    · rw [← show q.flow = u.2.flow from congrArg Facts.flow facts]
      exact silent q inQ (notice_kind.mp ((congrArg Facts.kind facts).trans (notice_kind.mpr is)))
    · exact fits.noticed (notice_kind.mpr is)
  exact flat h inS ⟨w, List.mem_of_getElem? stage⟩

/-- **A packet that arrives at its source is data.** -/
theorem brought_data (listed : Listed r.image r.values.identity) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {a : Raw}
    {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacketArrival) {packet : image.PacketDescriptor}
    (brings : Brings r.values.content a packet) : kindOf packet.kind = .data := by
  obtain ⟨_, _, _, _, inv⟩ := sync
  have during : r.During x s := inv.2.2.2.2.2.2.2
  obtain ⟨_, brought⟩ := brings
  obtain ⟨c, here, there, _⟩ := during.comes _ pending (.inr (congrArg EventProof.kind kind))
  cases Option.some.inj (there.symm.trans brought)
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp here
  split at is
  · cases is
  · obtain rfl : e.descriptor = packet := congrArg Prod.snd (Option.some.inj is)
    have data : (r.image.packetIdentity a.payload.val).kind = .data := ((during.begins _ pending).source (congrArg EventProof.kind kind)).1
    have held : r.facts.identity x a.payload.val = some (factsOf e.descriptor) := by
      change (SwitchArm.packets x a.payload.val).map _ = _; rw [show SwitchArm.packets x a.payload.val = some e from stored]; rfl
    rwa [listed.packet (identified_iff.mpr ⟨during.known _ _ held, (during.fits _ _ held).imp (·.1) id⟩)] at data

/-- **Each constant source of the LP keeps to its specification.** A switch has none. -/
def Emitters (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, slot⟩, st => ∀ s₀, net.host_states.val[slot]? = some s₀ →
      List.Forall₂ (Steady net.stop_time_ns) s₀.generators.val st.privateState.rest.state.generators.val
  | ⟨_, .switch, _⟩, _ => True

/-- A path of steps that each keep `P`. -/
theorem kept_senders {T : Type} {R P : T → T → Prop} (step : ∀ {x y z}, P x y → R y z → P x z) {l m n : List T}
    (old : List.Forall₂ P l m) (path : List.Forall₂ (Relation.ReflTransGen R) m n) : List.Forall₂ P l n := by
  induction old generalizing n with
  | nil => cases path; exact .nil
  | cons h _ ih =>
    cases path with
    | cons first rest =>
      refine .cons ?_ (ih rest)
      induction first with
      | refl => exact h
      | tail _ last more => exact step more last

/-- A change of one sender keeps the others. -/
theorem replaced_sender {T : Type} {P : T → T → Prop} {l m : List T} {i : Nat} {g g' : T} (old : List.Forall₂ P l m) (at' : m[i]? = some g)
    (one : ∀ g₀, l[i]? = some g₀ → P g₀ g → P g₀ g') : List.Forall₂ P l (m.set i g') := by
  induction old generalizing i with
  | nil => cases at'
  | @cons g₀ _ _ _ h _ ih =>
    cases i with
    | zero => cases Option.some.inj at'; exact .cons (one g₀ rfl h) ‹_›
    | succ i => exact .cons h (ih at' one)

/-- **Each step of a host keeps its constant sources to their specification.** -/
theorem Emitters.step {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host} {h : model.TransitionHandler}
    (check : Constants r.net) (one : OneSender r.net) (flat : Unstaged r.net) (now : OccursAt r.net slot input.privateState.rest)
    (sized : a.kind = .PacketArrival → ∀ packet, Brings r.values.content a packet →
      kindOf packet.kind = .data ∧ (Given r.net (factsOf packet) ∨ Edges.Fits r.net (factsOf packet)))
    (silent : a.kind = .PacingTimer → Deferred (r.image.packetIdentity a.payload.val).kind → ∀ u, r.values.timed a.payload.val = some u →
      u.2.kind ≠ .StageNotify)
    (branch : handler h = (.host, EventProof.kind a.kind))
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Emitters r.net ⟨id, .host, slot⟩ input) : Emitters r.net ⟨id, .host, slot⟩ res.nextState := by
  intro s₀ first
  have old := old s₀ first
  have same := now.occurs.image
  have alone := now.unstaged flat
  by_cases arrives : a.kind = .PacketArrival
  · cases h <;> simp only [handler, arrives, EventProof.kind] at branch <;> try cases branch
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨t, d, b, came, source, rfl⟩ := call.does
    change List.Forall₂ _ _ b.state.generators.val
    cases source with
    | preloaded => exact old
    | @constant position g g' _ _ _ _ next found plain at' size step _ stored =>
      simp only [stored]
      refine replaced_sender old at' fun g₀ _ steady c is => ?_
      obtain ⟨kind, good⟩ := steady c is
      obtain ⟨time, packet, brought, rfl⟩ : ∃ time packet, r.values.content a.payload.val a.target.val = some (time, packet) ∧ d = unmarked packet := by
        obtain ⟨u, is, eq⟩ := Option.map_eq_some_iff.mp came
        cases eq; exact ⟨_, _, is, rfl⟩
      obtain ⟨data, told⟩ := sized arrives packet ⟨time, brought⟩
      have length := check.size flat one now at' kind told data (now.occurs.named found.choose_spec.1 found.choose_spec.2 at')
      rw [same] at step
      exact (constant_emits step kind length good).2
    | tcp _ _ at' step _ _ _ _ stored =>
      simp only [stored]
      refine replaced_sender old at' fun g₀ _ steady c is => ?_
      have kind := (steady c is).1
      unfold scalar.tcp.initial at step; simp [kind] at step
  by_cases timer : a.kind = .PacingTimer
  · cases h <;> simp only [handler, timer, EventProof.kind] at branch <;> try cases branch
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨own, b, marked, does, rfl⟩ := call.does
    change List.Forall₂ _ _ b.state.generators.val
    cases does with
    | pair _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, finds, at', which, size, step, rfl⟩ := does
      rw [show ∀ (l : alloc.vec.Vec image.FlowGeneratorState) i g, (l.set i g).val = l.val.set i.val g from fun _ _ _ => by simp]
      exact replaced_sender old at' fun g₀ _ steady c is => (constant_unticked (steady c is).1 step).elim
    | source _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
      rw [show ∀ (l : alloc.vec.Vec image.FlowGeneratorState) i g, (l.set i g).val = l.val.set i.val g from fun _ _ _ => by simp]
      exact replaced_sender old at' fun g₀ _ steady c is => (constant_untimed (steady c is).1 step).elim
    | compute _ _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, at', ends, _⟩ := does
      obtain ⟨s, _, is, _⟩ := ends.computes
      exact absurd ⟨s, joined_mem is⟩ alone
    | message carries known notice => exact absurd notice (silent timer carries _ known)
  · exact kept_senders (R := Moved r.HPCC input.privateState.rest a) (P := Steady r.net.stop_time_ns) (fun old move => Steady.moved move alone arrives timer old) old
      (host_moves (fun finds at' => now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at') call)

/-- **The checks of the validator put each constant source where its specification says.** -/
theorem Emitters.start {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y} (check : Constants r.net) (flat : Unstaged r.net)
    {B : model.TransitionHandler → Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts r.net mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ n ∈ r.image.nodes, Emitters r.net n (before.localState n) := by
  rintro ⟨id, role, slot⟩ mem
  cases role with
  | switch => trivial
  | host =>
    intro s₀ first
    obtain ⟨h, host, state, _⟩ := host_at run.began mem
    have copy := (List.forall₂_iff_get.mp start.hosts).2 slot
      (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
    have same : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators = s₀.generators := by
      rw [state, copy.1]; rfl
    rw [same]
    exact List.forall₂_same.mpr (check.start flat s₀ (List.mem_of_getElem? first))

/-- **In each state of a run without stages, each constant source is where its specification says.** -/
theorem emitters_steady {im : image.SimulationImage} {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    (check : Constants im) (silent : Silent im) (one : OneSender im) (flat : Unstaged im) (own : r.net = im)
    (listed : Listed r.image r.values.identity) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Emitters im f.node f.input := by
  subst own
  refine (run.loop.always (Emitters r.net) ?_ ?_).1
  · exact Emitters.start check flat start run
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called⟩ := run.loop.called f mem
    obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent branch called pending eq
    subst parent eq
    cases role with
    | switch => trivial
    | host =>
      exact Emitters.step check one flat (occurs sync member)
        (fun kind packet brings => ⟨brought_data listed sync pending kind brings, told fits sync pending (.inr (congrArg EventProof.kind kind)) packet brings⟩)
        (fun kind carries u known => unnoticed fits silent flat sync pending kind carries known) branch called.1 old

/-- What `Emitters` says of one constant source of the host. -/
theorem Emitters.at {id : Nat} {input : RoleState Rows .host} (all : Emitters net ⟨id, .host, slot⟩ input)
    (now : OccursAt net slot input.privateState.rest) {i : Nat} {g : image.FlowGeneratorState} {c : image.ConstantGenerator}
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (kind : g.kind = .Constant c) :
    (SourceProof.spec c).Consistent net.stop_time_ns.val g.packets_emitted.val g.bytes_emitted.val (SourceProof.next g.next_emission) := by
  obtain ⟨s₀, g₀, first, at₀, eq⟩ : ∃ s₀ g₀, net.host_states.val[slot]? = some s₀ ∧ s₀.generators.val[i]? = some g₀ ∧ fixedOf g₀ = fixedOf g := by
    obtain ⟨x, s, still, host, state, _⟩ := now
    have same := congrArg (·[slot]?) still.fixed
    simp only [senders, List.getElem?_map, host, Option.map_some] at same
    obtain ⟨s₀, first, eq⟩ := Option.map_eq_some_iff.mp same.symm
    have here : s.generators.val[i]? = some g := by rw [state] at at'; exact at'
    have same := congrArg (·[i]?) eq
    simp only [List.getElem?_map, here, Option.map_some] at same
    obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp same
    exact ⟨s₀, g₀, first, at₀, eq⟩
  have two := (List.forall₂_iff_get.mp (all s₀ first)).2 i (List.getElem?_eq_some_iff.mp at₀).1 (List.getElem?_eq_some_iff.mp at').1
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at₀).2, (List.getElem?_eq_some_iff.mp at').2] at two
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
  obtain ⟨kind', good⟩ := two _ old
  cases kind.symm.trans kind'
  exact good

end DispatchProof.OnSpec
