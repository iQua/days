import Proof.Dispatch.OnSpec.Service
import Proof.Dispatch.Open

/-! # The whole step of a switch

A row of a switch says what the specification of the discipline, of the queue policy, of PFC or of the credits makes of the step. `SwitchStep`
fixes everything else: it is the step as the handler takes it, with the whole state of the port and all events. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {HeapT M A Y : Type}

/-- **The whole step of a switch**, for each of its three events. -/
inductive SwitchStep (r : Setting HeapT M A Y) (a : Raw) (mark : Bool) (seq : U64) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) : Prop
  /-- A wake-up starts the service of the packet that the port picks. -/
  | serves (on : a.kind = .TxReady) (i : Nat)
      (picks : r.port.pick .switch input.privateState.rest a input.serviceQueue input.privateState.waiting = some i)
      (departs : Departs r.image r.port a seq input i (r.port.start .switch input.privateState.rest input.privateState.waiting i a) res)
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

/-- **Each call at a switch is a whole step.** -/
theorem switch_whole (call : bodies r h h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) : SwitchStep r a mark seq input res := by
  have serve {h} (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) : SwitchStep r a mark seq input res := by
    have ready := serves_ready call
    rcases departs_or_dozes call with ⟨none', dozes⟩ | ⟨i, picks, departs⟩
    exacts [.dozes ready none' dozes, .serves ready i picks departs]
  have complete {h} (call : Completes r.image (ports (HostArm.finishing r.HPCC)) h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
      SwitchStep r a mark seq input res :=
    .sent (by obtain ⟨_, _, _, _, _, _, _, kind, _⟩ := call; exact kind) (ends_of call)
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, call⟩ | ⟨_, _, _, _, _, _, _, _, call⟩
    · exact absurd call.2.2.2.2.1 (by simp)
    · exact absurd call.host (by simp)
  | HostRemoteArrival => obtain ⟨⟨_, _, _, _, _, _, _, _, call⟩, _⟩ := call; exact absurd call.host (by simp)
  | HostPacingTimer => obtain ⟨_, _, _, _, _, _, _, call⟩ := call; exact absurd call.host (by simp)
  | SwitchRemoteArrival =>
    obtain ⟨p, q, busy, marks, l, call⟩ := call
    have read := call.read
    have does := call.does
    have remote := call.remote
    have result := call.result
    subst read result
    exact .arrives remote l does (by cases busy <;> rfl) rfl rfl

end DispatchProof.OnSpec
