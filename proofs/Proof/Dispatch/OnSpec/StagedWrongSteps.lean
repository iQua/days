import Proof.Dispatch.OnSpec
import Proof.Dispatch.OnSpec.SwiftTimers

/-! # A wrong step of a run with stages that has no row

The receiver takes a segment and moves its frontier, but the host does not count the new bytes at a stage that waits for them. No row of `OnSpec`
accepts this step: the rows without stages need a run without stages (`Unstaged`), and `Feeds` of the row with stages counts the bytes. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- A start changes no counter of a stage. -/
theorem Launched.counters {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {t t' : Tables} {ms : List Begun}
    (all : Launched net node now sel t ms t') {p : Nat} {s : image.CollectiveStage} (at' : t.stages[p]? = some (some s)) :
    ∃ s', t'.stages[p]? = some (some s') ∧ s'.dependencies = s.dependencies := by
  induction all generalizing s with
  | done => exact ⟨s, at', rfl⟩
  | @more t _ _ _ p₁ _ s₁ _ _ _ stage _ _ ih =>
    by_cases eq : p₁ = p
    · subst eq
      cases Option.some.inj (Option.some.inj (stage.symm.trans at'))
      obtain ⟨s', there, same'⟩ := ih (s := HostArm.started s₁) (List.getElem?_set_self (List.getElem?_eq_some_iff.mp stage).1)
      exact ⟨s', there, same'⟩
    · exact ih (by change (t.stages.set p₁ _)[p]? = _; rw [List.getElem?_set_ne eq]; exact at')

/-- **A stage that waits for the flow counts its progress**, in each step that `Feeds` allows. -/
theorem Feeds.counts {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {side} {flow : event.FlowId} {step : StageSpec.Progress}
    {t t' : Tables} {ms : List Begun} (feeds : Feeds net node now sel side flow step t ms t') {p : Nat} {s : image.CollectiveStage}
    (at' : t.stages[p]? = some (some s)) (inside : p < t.senders.length) (lists : flow ∈ parents net.stage_joins.deref (side s.dependencies))
    (waits : StageSpec.waiting (StageProof.required s.dependencies) (StageProof.current s.dependencies) step = true) :
    ∃ s', t'.stages[p]? = some (some s') ∧
      StageProof.current s'.dependencies = StageSpec.advance (StageProof.current s.dependencies) step := by
  obtain ⟨stages, counted, starts⟩ := feeds
  obtain ⟨s₁, here, _, _, value⟩ := counted.counts p s at'
  rw [ite_eq_left ⟨⟨inside, lists⟩, waits⟩] at value
  rcases starts with ⟨_, _, rfl⟩ | starts
  · exact ⟨s₁, here, value⟩
  · obtain ⟨s', there, same'⟩ := starts.counters here
    exact ⟨s', there, by rw [same', value]⟩

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {mark : Bool} {seq : U64} {id slot : Nat} {input : RoleState Rows .host}
  {res : TransitionResult Rows .host}

/-- **A segment that the host takes and does not count.** The receiver `position` moves its frontier. The stage `p` lists the flow of the segment
    and waits for bytes, and its record after the step has the old counters. -/
theorem segment_not_counted (on : a.kind = .RemoteArrival) {packet : image.PacketDescriptor} {header : image.TcpDataHeader}
    (brought : Brings r.values.content a packet) (data : packet.kind = .TcpData header) {position : Nat} {t t' : image.TcpReceiverState}
    (before : input.privateState.rest.state.tcp_receivers.val[position]? = some t)
    (after : res.nextState.privateState.rest.state.tcp_receivers.val[position]? = some t')
    (moves : t.next_expected_sequence.val < t'.next_expected_sequence.val) {p : Nat} {s s' : image.CollectiveStage}
    (stage : input.privateState.rest.state.stages.val[p]? = some (some s)) (inside : p < input.privateState.rest.state.generators.val.length)
    (staged : ¬Unstaged r.net) (lists : packet.flow ∈ parents r.net.stage_joins.deref s.dependencies.inbound)
    (waits : (StageProof.current s.dependencies).received < (StageProof.required s.dependencies).received)
    (stage' : res.nextState.privateState.rest.state.stages.val[p]? = some (some s')) (kept : s'.dependencies = s.dependencies) :
    ¬OnSpec r seq ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩ := by
  intro row
  /- A row for another kind of packet. -/
  have other : ∀ {q : image.PacketDescriptor}, Brings r.values.content a q → (∀ h, q.kind ≠ .TcpData h) → False := fun came no =>
    no header (by rw [came.once brought]; exact data)
  generalize is : wire a mark = e at row
  cases row <;> (obtain rfl := wire_same is; obtain rfl := congrArg Event.ecnMarked is)
  case stagedSegment on _ row =>
    obtain ⟨q, _, flow, place, u, u', number, n, advance, total, next, sourced, i, c, ms, came, _, _, there, _, _, reception, _, _, _, _, _, _, feeds, follows⟩ := row
    cases came.once brought
    have grown : u'.next_expected_sequence.val = u.next_expected_sequence.val + advance := reception.2.2.2.2
    rw [follows.rest] at after stage'
    have after : (input.privateState.rest.state.tcp_receivers.set place u').val[position]? = some t' := after
    rw [Slice.set_val_eq] at after
    have eq : place.val = position := by
      by_contra ne
      rw [List.getElem?_set_ne ne, before] at after
      cases after; omega
    subst eq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1] at after
    cases after
    cases there.symm.trans before
    obtain ⟨s₂, there', value⟩ := feeds.counts (p := p) (s := s) stage inside lists (by simpa [StageSpec.waiting] using waits)
    have stage' : c.stages.val[p]? = some (some s') := stage'
    cases stage'.symm.trans there'
    rw [kept] at value
    have := congrArg StageSpec.Counts.received value
    simp only [StageSpec.advance] at this
    omega
  case tcpSegment flat _ _ => exact staged flat
  case roceData flat _ _ => exact staged flat
  case roceAck flat _ _ => exact staged flat
  case selectiveReply flat _ _ => exact staged flat
  case selectiveData flat _ _ => exact staged flat
  case tcpAck _ row => obtain ⟨_, _, _, _, _, _, ⟨came, is, _⟩, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case stagedAck _ row => obtain ⟨_, _, _, _, _, _, _, _, _, ⟨came, is, _⟩, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case dcqcnData _ row => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case dcqcnCnp _ row => obtain ⟨_, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case stagedRoce _ _ row => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case stagedRoceAck _ _ row => obtain ⟨_, _, _, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by rw [eq] at is; unfold Says at is; split at is <;> cases is
  case stagedSelectiveData _ _ row => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case stagedSelectiveReply _ _ row => obtain ⟨_, said, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by cases said <;> cases is.symm.trans eq
  case hpccData _ _ row => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case hpccAck _ _ row => obtain ⟨_, _, _, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by rw [eq] at is; unfold HpccSays at is; split at is <;> cases is
  case stageNotice _ row => obtain ⟨_, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case tally _ row => obtain ⟨_, _, came, is, _⟩ := row; exact other came fun h eq => by rw [eq] at is; exact is
  case hostCommand _ row => obtain ⟨_, _, _, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case hostRefund _ row => obtain ⟨_, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row; exact other came fun h eq => by cases is.symm.trans eq
  case hostIdle why =>
    cases why with
    | delivered _ _ _ came plain => exact other came fun h eq => by rw [eq] at plain; exact plain
    | wake kind | sent kind | stale kind | preloaded kind => cases on.symm.trans kind
  /- The rows of the other kinds of events. -/
  all_goals first
    | cases on.symm.trans ‹a.kind = .PacketArrival›
    | cases on.symm.trans ‹a.kind = .RetransmissionTimeout›
    | cases on.symm.trans ‹a.kind = .PacingTimer›
    | cases on.symm.trans ‹a.kind = .TxReady›

end DispatchProof.OnSpec
