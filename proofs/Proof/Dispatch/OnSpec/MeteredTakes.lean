import Proof.Dispatch.OnSpec.MeteredPort
import Proof.Dispatch.OnSpec.Service

/-! # Arrivals at a switch in a run with HPCC, and the PFC state of its switches

No handler of an arrival at a switch reads the flag of HPCC, so the rows are those of a run without it. The packet arrives
with the record that the LP before it handed over. The stamp changes no pause state, so the monitors of a run with HPCC are
sound in each state, as they are without it. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive Assembly
open HostArm (Paths flowOf Carried)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {h : model.TransitionHandler}

/-- A packet that joins the queue has the record that the LP before this one handed over. -/
theorem brings_record (port : OnSpec.Port a.key.time_ns.val input)
    (call : Lands r.image (landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried) h
      (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) (joins : a.payload.val ∈ res.nextState.serviceQueue) :
    res.nextState.privateState.rest.records a.payload.val = r.values.carried a.payload.val a.target.val := by
  obtain ⟨⟨q0, one⟩, _, _, _⟩ := port
  obtain ⟨p, q, busy, marks, l, call⟩ := call
  have mem := call.mem (u := a.payload.val)
  have absent := call.absent
  have does := call.does
  rw [call.result] at joins ⊢
  obtain rfl := call.read
  have place : l.place.isSome = true := by
    rcases mem.mp joins with ⟨some', _⟩ | old
    · exact some'
    · exact absurd (List.mem_append_left _ old) absent
  have one : p.rest.queues = [q0] := one
  change l.rest.records a.payload.val = _
  change (match (r.values.content a.payload.val a.target.val).map fun c => c.2.kind with
    | some (RustTime.image.PacketKind.Pfc _) => pauses r.values.content .switch _ a seq
    | some (RustTime.image.PacketKind.CreditReturn _) => repays r.values.content .switch _ a seq
    | _ => (queueing _ p.rest p.wake busy.toList.isEmpty p.waiting (r.values.content a.payload.val a.target.val) a seq).map
          (·.bring a.payload.val (r.values.carried a.payload.val a.target.val))) = some l at does
  split at does
  · -- A pause frame joins no queue.
    unfold pauses at does
    dsimp only at does
    split at does <;> try cases does
    split at does <;> try cases does
    split at does <;> try cases does
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp does
    cases place
  · unfold repays at does
    dsimp only at does
    split at does <;> try cases does
    split at does <;> try cases does
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp does
    cases place
  · obtain ⟨l0, _, rfl⟩ := Option.map_eq_some_iff.mp does
    unfold Landing.bring at place ⊢
    cases where' : l0.place with
    | none => simp [where'] at place
    | some i => simp [brought]

/-- **Each arrival at a switch of a run with HPCC is a step of the queue, the PFC or the credit specification.** -/
theorem recorded_takes (port : OnSpec.Port a.key.time_ns.val input) (phase : a.key.phase.val = 0)
    (classes : Classed input.privateState.rest.net)
    (good : ∀ q p, input.privateState.rest.queues = [q] → pfcOf q.pfc = some p → PauseSound p)
    (call : Lands r.image (landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried) h
      (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    RecordedTakes (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried a mark input res := by
  refine ⟨?_, brings_record port call⟩
  have call : Lands (quiet r).image (landings (HostArm.pathsOf (quiet r).values.chosen) (quiet r).values.content (quiet r).values.carried) h
      (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res := call
  by_cases frame : ∃ time packet header, r.values.content a.payload.val a.target.val = some (time, packet) ∧ packet.kind = .Pfc header
  · obtain ⟨time, packet, header, came, kind⟩ := frame
    exact .inr (.inr (.inr (.inl (commanded port phase good came kind call))))
  by_cases credit : ∃ time packet header, r.values.content a.payload.val a.target.val = some (time, packet) ∧
      packet.kind = .CreditReturn header
  · obtain ⟨time, packet, header, came, kind⟩ := credit
    exact .inr (.inr (.inr (.inr (refunded port came kind call))))
  rcases kinds (r := quiet r) rfl input.privateState.rest with plain | plain | plain
  · exact .inl (switch_takes (r := quiet r) port plain call)
  · exact .inr (.inl (metered_takes (r := quiet r) port plain classes good (fun time packet came header kind => frame ⟨time, packet, header, came, kind⟩) call))
  · exact .inr (.inr (.inl (credit_takes (r := quiet r) port plain (fun time packet came header kind => credit ⟨time, packet, header, came, kind⟩) call)))

/-- **Each step of a switch in a run with HPCC keeps its PFC state sound.** -/
theorem Monitored.metered {net : image.SimulationImage} (on : r.HPCC = true) (port : OnSpec.Port a.key.time_ns.val input)
    (phase : a.key.phase.val = eventPhase (kind a.kind)) (classes : Classed net)
    (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Monitored net ⟨id, .switch, slot⟩ input) : Monitored net ⟨id, .switch, slot⟩ res.nextState := by
  -- A ready event: the stamp leaves the monitors alone.
  have serve : ∀ {h : model.TransitionHandler}, (∀ {base}, Serves r.image (quiet r).port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req base →
        bodies (quiet r) h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req base) →
      Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Monitored net ⟨id, .switch, slot⟩ res.nextState := fun up call => by
    obtain ⟨base, calm, ⟨_, same⟩ | ⟨_, q, rest, one, rfl, adds⟩⟩ := without_telemetry port call on
    · exact old.rests same
    have old' := Monitored.step (r := quiet r) rfl port phase classes (up calm) old
    cases has : intOf q.pfc with
    | none => simp only [has] at adds; subst adds; exact old'
    | some int =>
      simp only [has] at adds
      obtain ⟨_, _, _, _, after, _, _, _, _, _, _, _, _, rfl⟩ := adds
      refine ⟨old'.1, fun q' p' one' which => ?_⟩
      obtain ⟨q0, one0, rfl⟩ := metering_queue one'
      exact old'.2 q0 p' one0 ((pfcOf_int _ _).symm.trans which)
  cases h with
  | HostTxReady => exact serve (h := .HostTxReady) (fun calm => calm) call
  | SwitchTxReady => exact serve (h := .SwitchTxReady) (fun calm => calm) call
  | HostTxComplete | SwitchTxComplete =>
    rcases switch_ends port call with ⟨q, _, _, _, _, one, _, _, eq, _⟩ | ⟨_, same⟩
    · refine old.same (by rw [eq]) fun q' one' => ⟨q, one, fun p' is => ⟨p', ?_, fun good => good⟩⟩
      rw [eq] at one'
      obtain rfl := List.singleton_inj.mp one'
      exact is
    · exact old.rests same
  | HostPacketArrival => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    · exact absurd call.host (by simp)
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact absurd call.host (by simp)
  | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | SwitchRemoteArrival => exact Monitored.step (r := quiet r) (h := .SwitchRemoteArrival) rfl port phase classes call old

/-- **Each call at a switch of a run with HPCC** is a step of a specification, or it changes nothing. -/
theorem metered_step (on : r.HPCC = true) (port : OnSpec.Port a.key.time_ns.val input) (phase : a.key.phase.val = eventPhase (kind a.kind))
    (classes : Classed r.net) (good : Monitored r.net ⟨id, .switch, slot⟩ input)
    (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    a.kind = .TxReady ∧ StampedSends (HostArm.pathsOf r.values.chosen) r.values.carried a input res ∨
      a.kind = .RemoteArrival ∧ RecordedTakes (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried a mark input res ∨
      a.kind = .TxComplete ∧ SwitchEnds a input res ∨
      SwitchRests a input ∧ res.nextState.privateState.rest = input.privateState.rest := by
  have classes : Classed input.privateState.rest.net := good.1 ▸ classes
  have serve {h : model.TransitionHandler} (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :=
    (stamped_sends on port classes good.2 call).imp_left (And.intro (serves_ready call))
  have complete {h : model.TransitionHandler}
      (call : Completes r.image (ports (HostArm.finishing r.HPCC)) h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :=
    (switch_ends port call).imp_left (And.intro (by obtain ⟨_, _, _, _, _, _, _, kind, _⟩ := call; exact kind))
  cases h with
  | HostTxReady => exact (serve call).imp_right fun rests => .inr (.inr rests)
  | SwitchTxReady => exact (serve call).imp_right fun rests => .inr (.inr rests)
  | HostTxComplete => exact .inr (.inr (complete call))
  | SwitchTxComplete => exact .inr (.inr (complete call))
  | HostPacketArrival => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    · exact absurd call.host (by simp)
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact absurd call.host (by simp)
  | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | SwitchRemoteArrival =>
    have remote : a.kind = .RemoteArrival := by obtain ⟨_, _, _, _, _, call⟩ := call; exact call.remote
    exact .inr (.inl ⟨remote, recorded_takes port (by rw [phase, remote]; rfl) classes good.2 call⟩)

/-- **The PFC state of each switch is sound in every state of a run with HPCC.** -/
theorem monitored_metered {im : image.SimulationImage} {via : Wiring.Choices} {mode : scalar.ObservationMode} {c : Containers HeapT M A}
    {d : Driver A Rust Y} (p : Start.Passed im via) (checked : Start.Bound im) (on : r.HPCC = true) (own : r.net = im)
    {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust}
    {y : Y} {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Monitored im f.node f.input := by
  subst own
  refine (run.loop.always (Monitored r.net) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | host => trivial
    | switch =>
      obtain ⟨w, here, queues, net⟩ := switch_at run.began mem
      refine ⟨net.trans start.image, fun q p one which => ?_⟩
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp here
      have inside' : slot < r.net.switch_states.val.length := by rw [(List.forall₂_iff_get.mp start.switches).1]; exact inside
      have copy := (List.forall₂_iff_get.mp start.switches).2 slot inside' inside
      simp only [List.get_eq_getElem, eq] at copy
      obtain ⟨_, all⟩ := copy
      rw [queues] at one
      obtain ⟨q1, single, rfl⟩ := List.map_eq_singleton_iff.mp one
      rw [single] at all
      obtain ⟨q0, _, same, none', first⟩ := List.forall₂_cons_right_iff.mp all
      cases none'
      refine checked.paused _ (List.getElem_mem inside') q0 (by rw [first]; exact List.mem_singleton_self _) p ?_
      rw [← which, same.1]
      exact (pfcOf_unrecorded _).symm
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
    obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent called pending eq
    subst parent eq
    cases role with
    | host => trivial
    | switch => exact Monitored.metered on (port sync member pending) (phased sync pending) p.routed.classed called old

end DispatchProof.OnSpec
