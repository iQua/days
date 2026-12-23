import Proof.Dispatch.OnSpec.SourceSound
import Proof.Dispatch.OnSpec.DcqcnSender
import Proof.Source.RateAdmitted
import Proof.Source.Bucket

/-! # A source with a fixed rate

Such a source has a bucket of credit. Each tick adds the credit of one interval, and the next packet leaves if the bucket pays
for it (`SourceSpec.Rate.tick`). The compiler makes no such source, but the validator accepts one and the engine runs it.
`SourceSpec.Rate.Consistent` holds in the whole run (`meters_steady`), so each tick is a step of the specification. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Start

/-- What the validator checks of the numbers of a rate source: the rate is a fraction, one tick pays at most one full packet, and the
    credit below a full packet has room for one more tick. -/
def Payable (r : image.RateGenerator) : Prop := 0 < r.rate_denominator.val ∧
  r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ≤ r.packet_size_bytes.val * 8 * (r.rate_denominator.val * 1000000000) ∧
  r.packet_size_bytes.val * 8 * (r.rate_denominator.val * 1000000000) - 1 +
    r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ≤ U128.max

/-- **The sender `g` that started as `g₀` keeps to its specification**, if `g₀` is a rate source. Only its credit changes. -/
def RateSound (stop : U64) (g₀ g : image.FlowGeneratorState) : Prop := ∀ r₀, g₀.kind = .Rate r₀ → ∃ r, g.kind = .Rate r ∧
  r₀ = { r with credit_quanta := r₀.credit_quanta } ∧ Payable r ∧
  (SourceProof.rspec r).Consistent stop.val (SourceProof.sender g r) (SourceProof.next g.next_emission)

/-- **The checks of the validator for rate sources**, on each host without stages. -/
def Rates (im : image.SimulationImage) : Prop := ∀ s ∈ im.host_states.val, ¬Staged s.stages.val → ∀ g ∈ s.generators.val, ∀ r, g.kind = .Rate r →
  ∃ left, validate.source.rate_remaining g r = ok (.Ok left) ∧
    ∃ (P T : Type) (read : core.ops.function.Fn P event.PayloadId (Option image.PacketDescriptor))
      (count : core.ops.function.Fn T (event.PayloadId × U64) Usize) (packets : P) (ticks : T) (active : Bool),
      validate.source.rate read count g r im.stop_time_ns packets ticks = ok (.Ok active)

/-- The checks of the validator are about each rate source of the image. -/
theorem Rates.start {net : image.SimulationImage} (check : Rates net) (flat : Unstaged net) :
    ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, RateSound net.stop_time_ns g g := by
  intro s inS g inG r kind
  obtain ⟨left, remains, _, _, read, count, packets, ticks, active, admits⟩ := check s inS (flat s inS) g inG r kind
  have ⟨den, good, _⟩ := SourceProof.rate_admitted read count packets ticks g r net.stop_time_ns active left admits remains
  refine ⟨r, kind, rfl, ⟨den, ?_⟩, good⟩
  unfold validate.source.rate at admits
  obtain ⟨shape, checked, admits⟩ := Completion.bound admits
  cases shape with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at admits
  | Ok credit =>
    obtain ⟨_, _, _, _, _, _, scale, tick, cheap, space⟩ := SourceProof.rate_shape_ok r g.bytes_emitted credit checked
    rw [scale, tick] at cheap space
    exact ⟨cheap, space⟩

section
variable {net : image.SimulationImage} {k : HostArm.Kept} {g g' : image.FlowGeneratorState} {r : image.RateGenerator}

/-- **A tick that returns was due.** -/
theorem rate_due {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' sourced sourced' : U64} {t}
    (step : scalar.source.rate node nodes stop a packet g seq sourced = ok (.Ok t, g', seq', sourced')) : ∃ r, SourceProof.Due g r a := by
  have all : Sizes.Holds (scalar.source.rate node nodes stop a packet g seq sourced) fun res => ∀ t, res.1 = .Ok t → ∃ r, g.kind = .Rate r := by
    unfold scalar.source.rate
    unwind
    all_goals intro t eq
    all_goals first
      | (simp at eq; done)
      | exact ⟨_, ‹g.kind = .Rate _›⟩
  obtain ⟨r, kind⟩ := all _ step _ rfl
  refine ⟨r, kind, ?_⟩
  unfold scalar.source.rate at step
  simp only [kind, SourceProof.ne_status, SourceProof.ne_payload, bind_ok] at step
  cases status : g.next_emission.status with
  | Finished => simp [status, SourceProof.status] at step
  | Stopped => simp [status, SourceProof.status] at step
  | _ =>
    by_cases token : g.next_emission.payload = a.payload
    case neg => simp [status, SourceProof.status, token] at step
    by_cases time : g.next_emission.departure_time_ns = a.key.time_ns
    case neg => simp [status, SourceProof.status, token, time] at step
    exact ⟨by simp, token, time⟩

/-- **The tick is the one of the specification**, and it keeps the source consistent. -/
theorem rate_ticks {node : event.NodeId} {nodes stop : U64} {a : Raw} {packet : image.PacketDescriptor} {seq seq' sourced sourced' : U64} {t}
    (step : scalar.source.rate node nodes stop a packet g seq sourced = ok (.Ok t, g', seq', sourced')) (kind : g.kind = .Rate r)
    (pays : Payable r) (good : (SourceProof.rspec r).Consistent stop.val (SourceProof.sender g r) (SourceProof.next g.next_emission)) :
    SourceProof.Refines node nodes stop a packet g r seq sourced t g' seq' sourced' ∧ ∃ r', g'.kind = .Rate r' ∧
      r' = { r with credit_quanta := r'.credit_quanta } ∧
      (SourceProof.rspec r').Consistent stop.val (SourceProof.sender g' r') (SourceProof.next g'.next_emission) := by
  obtain ⟨r1, due⟩ := rate_due step
  cases kind.symm.trans due.1
  obtain ⟨_, _, _, _, run, spec⟩ := SourceProof.rate_refines node nodes stop a packet g r seq sourced due pays.1 pays.2.1 pays.2.2
  have eq := Completion.same (step.symm.trans run)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  have spec : SourceProof.Refines node nodes stop a packet g r seq sourced t g' seq' sourced' := spec
  have ⟨r', kind', keeps, _, now, next, _⟩ := spec
  refine ⟨spec, r', kind', keeps, ?_⟩
  have alike : SourceProof.rspec r' = SourceProof.rspec r := by rw [keeps]; rfl
  rw [now, next, alike]
  refine SourceSpec.Rate.tick_consistent _ _ _ _ _ good ?_ (congrArg UScalar.val due.2.2.2) ?_
  · rcases due.2.1 with is | is <;> simp [SourceProof.next, is, SourceProof.status]
  · rw [SourceProof.gain_eq r pays.1]; unfold SourceProof.quanta; positivity

/-! ## The other calls refuse a rate source -/

private theorem restartless {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
    {a : Raw} {stop : U64} {pairs records o records'} (kind : g.kind = .Rate r)
    (step : scalar.pfc.resume.restart_one read a stop g pairs ctx records = ok (.Ok o, g', records')) : False := by
  have all : Sizes.Holds (scalar.pfc.resume.restart_one read a stop g pairs ctx records)
      fun res => ∀ t, res.1 = .Ok t → False := by
    unfold scalar.pfc.resume.restart_one scalar.selective.resume_one
    simp only [kind]
    unwind
    all_goals intro t eq; simp at eq
  exact all _ step _ rfl

private theorem pairless_tick {HPCC some : Bool} {x next sourced pfc sel rows t seq total pfc' sel' rows'} (kind : g.kind = .Rate r)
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

/-- **A tick keeps the source to its specification.** -/
theorem RateSound.ticked {a : Raw} {d next sourced seq total o source} {g₀ : image.FlowGeneratorState}
    (step : SourceSteps net a d g next sourced o g' seq total source) (old : RateSound net.stop_time_ns g₀ g) : RateSound net.stop_time_ns g₀ g' := by
  intro r₀ is
  obtain ⟨r, kind, keeps, pays, good⟩ := old r₀ is
  cases source with
  | Compute => exact step.elim
  | Dcqcn =>
    obtain ⟨_, _, _, run, _⟩ := step
    obtain ⟨_, is⟩ := due run
    cases kind.symm.trans is.1
  | Rate =>
    obtain ⟨nodes, t, _, step, _⟩ := step
    obtain ⟨_, r', kind', same', good'⟩ := rate_ticks step kind pays good
    exact ⟨r', kind', by rw [keeps, same'], by rw [same']; exact pays, good'⟩

/-- **No other listed call writes a rate source**, on a host without stages. -/
theorem RateSound.moved {HPCC : Bool} {a : Raw} {g₀ : image.FlowGeneratorState} (move : Moved HPCC k a g g')
    (alone : ¬Staged k.state.stages.val) (still : a.kind ≠ .PacingTimer) (old : RateSound k.net.stop_time_ns g₀ g) :
    RateSound k.net.stop_time_ns g₀ g' := by
  by_cases any : ∃ r₀, g₀.kind = .Rate r₀
  swap
  · exact fun r₀ is => absurd ⟨r₀, is⟩ any
  obtain ⟨r₀, is⟩ := any
  obtain ⟨r, kind, keeps, pays, good⟩ := old r₀ is
  cases move with
  | start staged _ => exact absurd staged alone
  | tallied one => exact fun r₁ is' => by cases is.symm.trans is'; exact ⟨r, kind, keeps, pays, good⟩
  | roceAck what step => obtain ⟨_, _, _, _, _, kind', _⟩ := step; cases kind.symm.trans kind'
  | restart step => exact (restartless kind step).elim
  | pairTimeout own step =>
    rcases step with ⟨_, _, kind', _⟩ | ⟨_, _, _, kind', _⟩ | ⟨_, kind', _⟩ | ⟨_, kind', _⟩ <;> cases kind.symm.trans kind'
  | pairTick here own which size step => exact (pairless_tick kind step).elim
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
  | constant _ step => obtain ⟨_, kind', _⟩ := constant_due step; cases kind.symm.trans kind'
  | source step => exact old.ticked step
  | cnp step => obtain ⟨_, is⟩ := noticed step; cases kind.symm.trans is
  | ends => exact absurd ‹a.kind = .PacingTimer› still

end

/-! ## The whole run -/

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {net : image.SimulationImage} {slot : Nat}

/-- **Each rate source of the LP keeps to its specification.** A switch has none. -/
def Meters (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, slot⟩, st => ∀ s₀, net.host_states.val[slot]? = some s₀ →
      List.Forall₂ (RateSound net.stop_time_ns) s₀.generators.val st.privateState.rest.state.generators.val
  | ⟨_, .switch, _⟩, _ => True

/-- **Each step of a host keeps its rate sources to their specification.** -/
theorem Meters.step {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {seq : U64} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host} {h : model.TransitionHandler}
    (flat : Unstaged r.net) (now : OccursAt r.net slot input.privateState.rest)
    (silent : a.kind = .PacingTimer → Deferred (r.image.packetIdentity a.payload.val).kind → ∀ u, r.values.timed a.payload.val = some u →
      u.2.kind ≠ .StageNotify)
    (branch : handler h = (.host, EventProof.kind a.kind))
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Meters r.net ⟨id, .host, slot⟩ input) : Meters r.net ⟨id, .host, slot⟩ res.nextState := by
  intro s₀ first
  have old := old s₀ first
  have same := now.occurs.image
  have alone := now.unstaged flat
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
      exact replaced_sender old at' fun g₀ _ steady r₀ is => by
        obtain ⟨_, kind, _⟩ := steady r₀ is
        exact (pairless_tick kind step).elim
    | source _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
      rw [show ∀ (l : alloc.vec.Vec image.FlowGeneratorState) i g, (l.set i g).val = l.val.set i.val g from fun _ _ _ => by simp]
      rw [same] at step
      exact replaced_sender old at' fun g₀ _ steady => steady.ticked step
    | compute _ _ _ _ does =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, at', ends, _⟩ := does
      obtain ⟨s, _, is, _⟩ := ends.computes
      exact absurd ⟨s, joined_mem is⟩ alone
    | message carries known notice => exact absurd notice (silent timer carries _ known)
  · rw [← same] at old ⊢
    exact kept_senders (R := Moved r.HPCC input.privateState.rest a) (P := RateSound input.privateState.rest.net.stop_time_ns)
      (fun old move => RateSound.moved move alone timer old) old
      (host_moves (fun finds at' => now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at') call)

/-- **The checks of the validator put each rate source where its specification says.** -/
theorem Meters.start {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y} (check : Rates r.net) (flat : Unstaged r.net)
    {B : model.TransitionHandler → Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts r.net mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ n ∈ r.image.nodes, Meters r.net n (before.localState n) := by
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

/-- **In each state of a run without stages, each rate source is where its specification says.** -/
theorem meters_steady {im : image.SimulationImage} {mode : scalar.ObservationMode} {c : Containers HeapT M A} {d : Driver A Rust Y}
    (check : Rates im) (silent : Silent im) (flat : Unstaged im) (own : r.net = im) (fits : r.fits = Edges.Fits r.net)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Meters im f.node f.input := by
  subst own
  refine (run.loop.always (Meters r.net) ?_ ?_).1
  · exact Meters.start check flat start run
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called⟩ := run.loop.called f mem
    obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent branch called pending eq
    subst parent eq
    cases role with
    | switch => trivial
    | host =>
      exact Meters.step flat (occurs sync member) (fun kind carries u known => unnoticed fits silent flat sync pending kind carries known)
        branch called.1 old

/-- What `Meters` says of one rate source of the host. -/
theorem Meters.at {id : Nat} {input : RoleState Rows .host} (all : Meters net ⟨id, .host, slot⟩ input)
    (now : OccursAt net slot input.privateState.rest) {i : Nat} {g : image.FlowGeneratorState} {s : image.RateGenerator}
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (kind : g.kind = .Rate s) :
    Payable s ∧ (SourceProof.rspec s).Consistent net.stop_time_ns.val (SourceProof.sender g s) (SourceProof.next g.next_emission) := by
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
  obtain ⟨r', kind', _, good⟩ := two _ old
  cases kind.symm.trans kind'
  exact good

/-! ## The row -/

/-- **A tick of a rate source.** `Refines` is the tick `SourceSpec.Rate.tick` of the specification: the bucket gets the credit of one
    interval, and the packet `d` of the timer leaves if the bucket pays for it. The new state names the next tick. -/
def RateTick (net : image.SimulationImage) (a : Raw) (seq : Nat) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (d : image.PacketDescriptor) (position : Usize) (g g' : image.FlowGeneratorState) (s : image.RateGenerator) (count next sourced : U64)
    (t : scalar.source.Tick) (own : Option image.PacketDescriptor) (b : Born),
    k.state.generators.val[position.val]? = some g ∧ g.kind = .Rate s ∧ SourceProof.Due g s a ∧ count.val = net.nodes.val.length ∧
    SourceProof.Refines a.target count net.stop_time_ns a d g s k.state.next_payload_seq k.state.sourced_packets t g' next sourced ∧
    own = (if t.emitted then some d else none) ∧
    b = ⟨{ k.state with generators := k.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced },
      k.segments, [], t.fresh.toList.map (·.id.val), (SourceTick.next a.target t.next).toList ++ readyOps a (idle input) own⟩ ∧
    Follows a seq (takes input a own b) res

/-- **Each tick of a rate source is a step of the specification.** -/
theorem rate_tick {a : Raw} {seq : Nat} {id : Nat} {input : RoleState Rows .host}
    {res : TransitionResult Rows .host} {d : image.PacketDescriptor} {position : Usize} {g g' : image.FlowGeneratorState}
    {o : SourceTick.Decision} {next sourced : U64} (now : OccursAt net slot input.privateState.rest) (all : Meters net ⟨id, .host, slot⟩ input)
    (at' : input.privateState.rest.state.generators.val[position.val]? = some g)
    (step : SourceSteps input.privateState.rest.net a d g input.privateState.rest.state.next_payload_seq
      input.privateState.rest.state.sourced_packets o g' next sourced .Rate)
    (follows : Follows a seq (takes input a (if o.1 then some d else none)
      ⟨{ input.privateState.rest.state with
          generators := input.privateState.rest.state.generators.set position g', next_payload_seq := next, sourced_packets := sourced },
        input.privateState.rest.segments, [], o.2.2.1.toList.map (·.id.val),
        (SourceTick.next a.target o.2.1).toList ++ readyOps a (idle input) (if o.1 then some d else none)⟩) res) :
    RateTick net a seq input res := by
  obtain ⟨count, t, size, run, rfl⟩ := step
  rw [now.occurs.image] at size run
  obtain ⟨s, is⟩ := rate_due run
  obtain ⟨pays, good⟩ := all.at now at' is.1
  exact ⟨d, position, g, g', s, count, next, sourced, t, _, _, at', is.1, is, size, (rate_ticks run is.1 pays good).1, rfl, rfl, follows⟩

end DispatchProof.OnSpec
