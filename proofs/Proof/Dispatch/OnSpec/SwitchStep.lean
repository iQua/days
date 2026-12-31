import Proof.Dispatch.OnSpec.Service
import Proof.Dispatch.Open

/-! # The whole step of a switch

A row of a switch says what the specification of the discipline, of the queue policy, of PFC or of the credits makes of the step. `SwitchStep`
fixes everything else: it is the step as the handler takes it, with the whole state of the port and all events. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open scoped HostArm

variable {HeapT M A Y : Type}

/-- A port marking on departure reads the remaining bytes and draws with the selected packet id.
    A header in a trimming port bypasses the data policy. -/
def departureMark (net : image.SimulationImage) (node : event.NodeId) (q : image.SwitchQueueState)
    (packet : image.PacketDescriptor) (left : Option U64) : Bool :=
  match atDeparture q.drop_mark, left with
  | some policy, some behind =>
    ((trimOf q.pfc).isNone || EcnProof.data packet.kind) &&
      decide (DepartureProof.chosen net node 0#u64 behind packet policy = .mark)
  | _, _ => false

/-- The completion and the remote arrival carry the same CE bit, including any mark acquired at service. -/
def MarksOnWire (a : Raw) (input : RoleState Rows .switch) (i : Nat) (res : TransitionResult Rows .switch) : Prop :=
  let kept := input.privateState.rest
  let left := res.nextState.privateState.rest.bytes.bind (·.val[0]?)
  ∃ stamp packet, input.privateState.waiting[i]? = some (some (stamp, packet)) ∧
    ∃ done ∈ res.children, ∃ child ∈ res.children, done.kind = .txComplete ∧ child.kind = .remoteArrival ∧
      input.serviceQueue[i]? = some child.payload ∧ res.nextState.committedService = [child.payload] ∧
      done.payload = child.payload ∧ done.ecnMarked = child.ecnMarked ∧
      ∀ q, kept.queues = [q] → QueueRole.Admitted q.drop_mark →
        child.ecnMarked = (input.marked.contains child.payload || departureMark kept.net a.target q packet left)

open SwitchReady in
private theorem marks_at (net : image.SimulationImage) (node : event.NodeId) (behind : U64)
    (packet : image.PacketDescriptor) (p : model.EcnRampPolicy) (valid : QueueRole.Admitted (.EcnRampAtDeparture p)) :
    marksAt net node behind packet p = decide (DepartureProof.chosen net node 0#u64 behind packet p = .mark) := by
  obtain ⟨u, draw, value⟩ := EcnProof.callback_refines net.seed node 0#u64 packet.id
  have call := (DepartureProof.leaving_refines
    scalar.switch.TransitionState.mark_leaving.closure.Insts.CoreOpsFunctionFnOnceTupleU64
    p ((QueueProof.policy_spec p).mp valid) behind (EcnProof.data packet.kind)
    (net, node, 0#u64, packet.id) u (fun _ => draw)).1
  rw [QueueProof.sample_eq] at value
  rw [value] at call
  unfold marksAt
  rw [call, ControlFrame.result_ok]
  unfold DepartureProof.chosen
  cases (QueueProof.ramp (EcnProof.cfg p)).leaving (EcnProof.data packet.kind) behind.val
    (QueueSpec.variate net.seed.val node.val (0#u64).val packet.id.val) <;> rfl

open SwitchReady in
private theorem leaves_mark {kept : SwitchArm.Kept} {waiting : List Seen} {i : Nat} {a : Raw}
    {stamp : Option Nat} {packet : image.PacketDescriptor} {q : image.SwitchQueueState}
    (policy : Policy) (one : kept.queues = [q]) (valid : QueueRole.Admitted q.drop_mark)
    (seen : waiting[i]? = some (some (stamp, packet))) :
    marksLeaving policy kept waiting i a = departureMark kept.net a.target q packet
      ((policy.start kept waiting i a).bytes.bind (·.val[0]?)) := by
  simp only [marksLeaving, leavesBy, one, seen, Option.join_some, departureMark]
  cases can : ((trimOf q.pfc).isNone || EcnProof.data packet.kind) with
  | false =>
    cases atDeparture q.drop_mark <;> cases (policy.start kept waiting i a).bytes.bind (·.val[0]?) <;> rfl
  | true =>
    cases rule : q.drop_mark with
    | EcnRampAtDeparture p =>
      rw [rule] at valid
      cases (policy.start kept waiting i a).bytes.bind (·.val[0]?) with
      | none => rfl
      | some behind => exact marks_at kept.net a.target behind packet p valid
    | _ => rfl

/-- A switch service preserves the old mark and applies the queue specification on the departing packet. -/
theorem marked_service {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {i : Nat}
    {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
    (departs : Departs r.image r.port a seq input i (r.port.start .switch input.privateState.rest input.privateState.waiting i a) res) :
    MarksOnWire a input i res := by
  obtain ⟨s, d, arr, next, leaves, state, sent, _⟩ := departs
  obtain ⟨stamp, packet, waits, _, _⟩ := leaves.packet
  refine ⟨stamp, packet, waits, ({ s.done d with marked := s.marked } : Recorded).wire, ?_, (s.arrival arr next).wire,
    ?_, rfl, rfl, leaves.at', by rw [state]; rfl, rfl, rfl, fun q one valid => ?_⟩
  · rw [sent]; simp [servicePair]
  · rw [sent]; simp [servicePair]
  let policy := SwitchReady.disciplined (HostArm.pathsOf r.values.chosen)
  have bytes : res.nextState.privateState.rest.bytes =
      (policy.start input.privateState.rest input.privateState.waiting i a).bytes := by
    rw [state]
    change ((SwitchReady.counting r.HPCC policy).start _ _ _ _).bytes = _
    simp only [SwitchReady.counting]
    split <;> rfl
  rw [bytes, ← leaves_mark policy one valid waits]
  exact leaves.marked.symm

/-- The port invariant of a synchronized run supplies the policy check in `MarksOnWire`. -/
theorem switch_admitted {r : Setting HeapT M A Y} (config : Switching r) {x : Rust} {s : MachineState Rows}
    (sync : Synced r.image r.shape x s) {id slot : Nat} (mem : (⟨id, .switch, slot⟩ : NodeDescriptor) ∈ r.image.nodes)
    (q : image.SwitchQueueState) (one : (s.localState ⟨id, .switch, slot⟩).privateState.rest.queues = [q]) :
    QueueRole.Admitted q.drop_mark := by
  obtain ⟨arena, _, _, _, _, good, _⟩ := sync
  have at' := arena _ mem
  change (((hostStorage r.values.sent).rows x .switch).map _)[slot]? = _ at at'
  obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  have ok : r.good R.rest := good R (List.mem_of_getElem? row)
  rw [config.ported] at ok
  rw [← eq] at one
  exact (ok.2.1 _ one).1

/-- **The whole step of a switch**, for each of its three events. -/
inductive SwitchStep (r : Setting HeapT M A Y) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) : Prop
  /-- A wake-up starts the service of the packet that the port picks. -/
  | serves (on : a.kind = .TxReady) (i : Nat)
      (picks : r.port.pick .switch input.privateState.rest a input.serviceQueue input.privateState.waiting = some i)
      (departs : Departs r.image r.port a seq input i (r.port.start .switch input.privateState.rest input.privateState.waiting i a) res)
      (marks : MarksOnWire a input i res)
  /-- A wake-up finds no packet that may leave. -/
  | dozes (on : a.kind = .TxReady) (none' : r.port.pick .switch input.privateState.rest a input.serviceQueue input.privateState.waiting = none)
      (dozes : Dozes input res)
  /-- The last bit of a packet has left. Only the clock of WFQ moves (`stepped`), and the port wakes for the packet that it may serve next. -/
  | sent (on : a.kind = .TxComplete) (ends : ServiceEnds a seq input
      (SwitchArm.wakes input.privateState.rest input.serviceQueue input.privateState.waiting) (stepped input.privateState.rest input.privateState.serving a) res)
  /-- A packet arrives. The landing `l` has the new state of the port, the place of the packet, its mark and the events. -/
  | arrives (on : a.kind = .RemoteArrival) (l : Landing SwitchArm.Kept)
      (does : SwitchArrive.landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried .switch input a seq = some l)
      (state : res.nextState = ⟨{ input.privateState with rest := l.rest, wake := l.wake, waiting := l.waiting input.privateState.waiting, cursor := seq.val + l.rows.length },
        l.queue a input.serviceQueue, input.committedService, l.marks a mark input.serviceQueue input.committedService.head? input.marked⟩)
      (sends : res.children = l.rows.map Recorded.wire) (cancels : res.supersededTimer = none)

variable {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}
  {h : model.TransitionHandler}

/-- A step that starts the service of a packet, ends one, or takes a packet from a link. -/
abbrev AtSwitch (r : Setting HeapT M A Y) (h : model.TransitionHandler) (n : NodeDescriptor) (a : Raw) (mark : Bool) (input : RoleState Rows n.kind)
    (seq : U64) (rows : List Recorded) (req : Option scalar.SupersededTimer) (res : TransitionResult Rows n.kind) : Prop :=
  Serves r.image r.port h n a mark input seq rows req res ∨ Completes r.image (ports HostArm.finishing) h n a mark input seq rows req res ∨
    Lands r.image (SwitchArrive.landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried) h n a mark input seq rows req res

/-- **Each call at a switch is one of the three.** -/
theorem at_switch {n : NodeDescriptor} (switch : n.kind = .switch) {input : RoleState Rows n.kind} {res : TransitionResult Rows n.kind}
    (call : bodies r h h n a mark input seq rows req res) : AtSwitch r h n a mark input seq rows req res := by
  have wakes : HostArm.Wakes r.image (fun _ d => d) (HostArm.pathsOf r.values.chosen) r.port h n a mark input seq rows req res →
      Serves r.image r.port h n a mark input seq rows req res := by
    rintro (⟨_, call⟩ | ⟨_, call⟩)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, call⟩ := call; cases switch.symm.trans call.host
    · exact call
  cases h with
  | HostTxReady | SwitchTxReady => exact .inl (wakes call)
  | HostTxComplete | SwitchTxComplete => exact .inr (.inl call)
  | SwitchRemoteArrival => exact .inr (.inr call)
  | HostPacketArrival => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; cases switch.symm.trans call.host
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; cases switch.symm.trans call.host
  | HostPacingTimer =>
    rcases call with ⟨_, _, _, ⟨_, _, _, _, _, _, _, call⟩, _⟩ | ⟨_, ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩⟩
    · cases switch.symm.trans call.host
    · cases switch.symm.trans call.2.2.2.2.1
    · cases switch.symm.trans call.host
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · cases switch.symm.trans call.2.2.2.2.1
    · cases switch.symm.trans call.host

/-- **Each call at a switch is a whole step.** -/
theorem switch_whole (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) : SwitchStep r a mark seq input res := by
  rcases at_switch rfl call with call | call | call
  · have ready := serves_ready call
    rcases departs_or_dozes call with ⟨none', dozes⟩ | ⟨i, picks, departs⟩
    exacts [.dozes ready none' dozes, .serves ready i picks departs (marked_service (r := r) departs)]
  · exact .sent (by obtain ⟨_, _, _, _, _, _, _, kind, _⟩ := call; exact kind) (ends_of call)
  · obtain ⟨p, q, busy, marks, l, call⟩ := call
    have read := call.read
    have does := call.does
    have remote := call.remote
    have result := call.result
    subst read result
    exact .arrives remote l does (by cases busy <;> rfl) rfl rfl

end DispatchProof.OnSpec
