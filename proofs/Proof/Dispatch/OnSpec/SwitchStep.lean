import Proof.Dispatch.OnSpec.Service
import Proof.Dispatch.OnSpec.PortMarks
import Proof.Dispatch.Open
import Proof.Dispatch.OnSpec.PortArrival
import Proof.Dispatch.OnSpec.PortReady
import Proof.Dispatch.OnSpec.PortEnds
import Proof.Dispatch.OnSpec.PortRoute

/-! # The whole step of a switch

A row of a switch says what the specification of the discipline, of the queue policy, of PFC or of the credits makes of the step. `SwitchStep`
fixes everything else: it is the step as the handler takes it, with the whole state of the port and all events. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open scoped HostArm

variable {HeapT M A Y : Type}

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
  rw [bytes, departureMark, ← leaves_mark 0#u64 policy one valid waits]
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
  have configured := good R (List.mem_of_getElem? row)
  rw [← eq] at one
  have one : R.rest.queues = [q] := one
  have size : R.rest.queues.length = R.ports.length := by
    change (x.switch_states.val.mapIdx (SwitchArm.row r.values.sent x.switch_queue_bytes x.switch_pfc_orders x.image))[slot]? =
      some R at row
    rw [List.getElem?_mapIdx] at row
    obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp row
    simp [SwitchArm.row]
  have single := (Row.layout_length R).mpr (by rw [← size, one]; rfl)
  have ok := (Configured.one single).mp configured
  rw [config.ported] at ok
  exact (ok.2.1 _ one).1

abbrev AtPorts (r : Setting HeapT M A Y) (h : model.TransitionHandler) (n : NodeDescriptor) (a : Raw) (mark : Bool) (input : RoleState Rows n.kind)
    (seq : U64) (rows : List Recorded) (req : Option scalar.SupersededTimer) (res : TransitionResult Rows n.kind) : Prop :=
  Serves r.image r.port h n a mark input seq rows req res ∨ Completes r.image (ports HostArm.finishing) h n a mark input seq rows req res ∨
    Lands r.image (SwitchArrive.landingsAt (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried r.values.slot) h n a mark input seq rows req res

/-- The three specifications at a switch with a queue per output.
    The link chosen on arrival identifies the queue whose policy runs.
    At a wake-up only that port competes for service. A completion
    belongs to the port holding the packet. -/
def ByPort (r : Setting HeapT M A Y) (a : Raw) (mark : Bool) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) (ps : List PortRow) : Prop :=
  (a.kind = .TxReady ∧ PortReady a input res ps (r.values.slot a) ∧
    Neighbours input res.nextState ps (r.values.slot a)) ∨
  (a.kind = .TxComplete ∧ PortEnds a input res ps (Private.slot ps a.payload.val) ∧
    Neighbours input res.nextState ps (Private.slot ps a.payload.val)) ∨
  (a.kind = .RemoteArrival ∧ Adaptive.RoutedAt r a mark input (r.values.slot a) ∧
    PortReceives r a mark input res ps (receiver r a input) ∧ Neighbours input res.nextState ps (receiver r a input))

/-- The exact transition accompanies the specification at the selected
    port and the frame condition at all other ports. -/
structure Grouped (r : Setting HeapT M A Y) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) : Prop where
  adaptive : Routing.adaptive r.net = true
  specified : ∃ ps, input.privateState.layout = some ps ∧ ByPort r a mark input res ps
  whole : ∃ id slot h rows req, AtPorts r h ⟨id, .switch, slot⟩ a mark input seq rows req res

/-- **The whole step of a switch**, for each of its three events. -/
inductive SwitchStep (r : Setting HeapT M A Y) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) : Prop
  /-- A wake-up starts the service of the packet that the port picks. -/
  | serves (on : a.kind = .TxReady) (i : Nat)
      (picks : r.port.pick .switch input.privateState.rest a input.serviceQueue input.privateState.waiting = some i)
      (departs : Departs r.image r.port a seq input i (r.port.start .switch input.privateState.rest input.privateState.waiting i a) res)
      (marks : MarksOnWire a input i res)
      (single : input.privateState.rest.queues.length = 1)
  /-- A wake-up finds no packet that may leave. -/
  | dozes (on : a.kind = .TxReady) (none' : r.port.pick .switch input.privateState.rest a input.serviceQueue input.privateState.waiting = none)
      (dozes : Dozes input res)
      (single : input.privateState.rest.queues.length = 1)
  /-- The last bit of a packet has left. Only the clock of WFQ moves (`stepped`), and the port wakes for the packet that it may serve next. -/
  | sent (on : a.kind = .TxComplete) (ends : ServiceEnds a seq input
      (SwitchArm.wakes input.privateState.rest input.serviceQueue input.privateState.waiting) (stepped input.privateState.rest input.privateState.serving a) res)
      (single : input.privateState.rest.queues.length = 1)
  /-- A packet arrives. The landing `l` has the new state of the port, the place of the packet, its mark and the events. -/
  | arrives (on : a.kind = .RemoteArrival) (l : Landing SwitchArm.Kept)
      (does : SwitchArrive.landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried .switch input a seq = some l)
      (state : res.nextState = ⟨{ input.privateState with rest := l.rest, wake := l.wake, waiting := l.waiting input.privateState.waiting, cursor := seq.val + l.rows.length },
        l.queue a input.serviceQueue, input.committedService, l.marks a mark input.serviceQueue input.committedService input.marked⟩)
      (sends : res.children = l.rows.map Recorded.wire) (cancels : res.supersededTimer = none)
      (single : input.privateState.rest.queues.length = 1)

  /-- The port-specific rules apply only away from a singleton. -/
  | ports (many : input.privateState.rest.queues.length ≠ 1) (row : Grouped r a mark seq input res)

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
    (call : bodies r h h n a mark input seq rows req res) : AtPorts r h n a mark input seq rows req res := by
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

/-- On a single port the controlled arrival rule is unchanged. -/
theorem at_switch_one (one : input.privateState.layout = none)
    (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    AtSwitch r h ⟨id, .switch, slot⟩ a mark input seq rows req res := by
  rcases at_switch rfl call with call | call | ⟨p, q, busy, marks, l, call⟩
  · exact .inl call
  · exact .inr (.inl call)
  · have does := call.does
    change SwitchArrive.landingsAt _ _ _ _ .switch input a seq = some l at does
    rw [SwitchArrive.landingsAt_one _ _ _ _ _ _ one] at does
    exact .inr (.inr ⟨p, q, busy, marks, l, { call with does }⟩)

/-- **Each call at a switch is a whole step.** -/
theorem switch_whole (one : input.privateState.layout = none) (single : input.privateState.rest.queues.length = 1)
    (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) : SwitchStep r a mark seq input res := by
  rcases at_switch_one one call with call | call | call
  · have ready := serves_ready call
    rcases departs_or_dozes one call with ⟨none', dozes⟩ | ⟨i, picks, departs⟩
    exacts [.dozes ready none' dozes single, .serves ready i picks departs (marked_service (r := r) departs) single]
  · refine .sent (by obtain ⟨_, _, _, _, _, _, _, kind, _⟩ := call; exact kind) ?_ single
    simpa only [Discipline.tokenAt, Discipline.finishAt, one] using! ends_of call
  · obtain ⟨p, q, busy, marks, l, call⟩ := call
    have read := call.read
    have does := call.does
    have remote := call.remote
    have result := call.result
    subst read result
    change p.layout = none at one
    exact .arrives remote l does (by simp only [landed, Landing.firstWake, one, Option.map_none, Option.isNone_none, Bool.true_or, ite_true]; rfl) rfl rfl single

end DispatchProof.OnSpec
