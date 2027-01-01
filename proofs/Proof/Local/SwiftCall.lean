import Proof.Local.SwiftStart
import Proof.Local.FalconOff
import Proof.Dispatch.SwiftRoutes
import Proof.Dispatch.SwiftDrain
import Proof.Dispatch.Senders
import Proof.Card.Expected

/-! # The dispatcher of a run with Swift

In a run with Swift the serial engine calls `dispatch_swift_selected` for each event. A worker calls it only if its LP is a host with a
sender or a receiver of Swift or Falcon (`swifted`), and the common dispatcher otherwise. The theorems here are about a host, for both forms of its worker,
and for the four events that this dispatcher treats in its own way: an arrival, a start, a pacing timer and a timeout. All other
calls go to the common dispatcher in both engines (`Handles.common`). -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)
open DispatchProof.HostArm (states)
open DispatchProof.Into (Enters swiftly shipped Foreign Unclocked Carries Common enters_swift)
open StoreProof (StoreInv payloadOf)

variable {S D D' : Bool} {n : Node} {A : Owned} {o : State × State} {g l x y g' l' : State} {parent : event.Event} {blank children c c' : alloc.vec.Vec event.Event} {p : Packet}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## A host without Swift

The serial engine looks for the state of Swift at this host, finds none, and returns an error. -/

/-- Host `n` has no sender and no receiver of Swift or Falcon. Its table of receivers may be there and empty. -/
def Without (n : Node) (g : State) : Prop :=
  (∀ s, (states g.hosts)[n.state_slot.val]? = some s → (HostArm.receiversOf s).swift = [] ∧ ∀ x ∈ s.generators.val, ∀ q, x.kind ≠ .Swift q) ∧
  NoFalcon n g

theorem no_data {header} (whole : g.local_node = none) (inv : StoreInv payloadOf g.packets) (W : Without n g) :
    scalar.host.TransitionState.host_swift_data_arrival S g n parent p header children ≠ ok (.Ok (), y, c) := by
  intro run
  obtain ⟨s, rs, _, _, _, _, _, _, _, _, _, _, _, _, _, has, _, at', _, _, _, _, T, _⟩ := HostArm.swift_data_does whole inv run
  have empty := (W.1 s T.host).1
  simp only [HostArm.receiversOf, has, Option.map_some, Option.getD_some] at empty
  rw [empty] at at'; cases at'

theorem no_drain (whole : g.local_node = none) (W : Without n g) : scalar.host.TransitionState.host_swift_drain_timer g n parent p children ≠ ok (.Ok (), y, c) := by
  intro run
  obtain ⟨s, rs, _, _, _, _, _, _, _, here, has, _, at', _⟩ := HostArm.drain_does whole run
  have empty := (W.1 s here).1
  simp only [HostArm.receiversOf, has, Option.map_some, Option.getD_some] at empty
  rw [empty] at at'; cases at'

theorem no_sender {flow at' v back} (whole : g.local_node = none) (W : Without n g) (run : scalar.TransitionState.flow_source_mut g n flow = ok (.Ok (some (at', v)), back)) (q) :
    v.generator.kind ≠ .Swift q := by
  obtain ⟨s, i, w, L, rfl⟩ := HostArm.lent whole run
  exact (W.1 s L.state).2 _ (List.mem_of_getElem? L.generator) q

/-- The packet of a timer of Swift is the token of no other pair: the validator compares the kind of a token with the kind of its sender. -/
def Typed (g : State) (p : event.PayloadId) : Prop :=
  ∀ x, packets g p.val = some x → (x.descriptor.kind = .SwiftPacingTimer ∨ x.descriptor.kind = .FalconPacingTimer) →
    ∀ s ∈ states g.hosts, ∀ v ∈ s.generators.val, Start.tokenOf v = some p →
      (∃ q, v.kind = .Swift q) ∨ ∃ h, v.kind = .Falcon h

theorem no_tick {flow} {e : Entry} (whole : g.local_node = none) (W : Without n g) (typed : Typed g parent.payload) (here : packets g parent.payload.val = some e)
    (is : e.descriptor.kind = .SwiftPacingTimer ∨ e.descriptor.kind = .FalconPacingTimer) : scalar.host.pair.TransitionState.host_pair_tick g n parent flow children ≠ ok (.Ok (), y, c) := by
  intro run
  unfold scalar.host.pair.TransitionState.host_pair_tick at run
  obtain ⟨r, made, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok k =>
  have parent' : k.parent = parent := by
    unfold scalar.host.pair.TransitionState.pair_context at made
    obtain ⟨_, _, made⟩ := bound made
    obtain ⟨_, _, made⟩ := bound made
    obtain ⟨_, _, made⟩ := bound made
    obtain ⟨r1, _, made⟩ := bound made
    cases r1 with
    | Err => simp at made
    | Ok _ => simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at made; cases same made; rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r, back⟩, lend, run⟩ := bound run
  rcases r with (_ | ⟨at', v⟩) | e
  · obtain ⟨_, _, run⟩ := bound run; cases same run
  swap
  · cases same run
  obtain ⟨⟨r, _, ⟨_, _⟩, _⟩, tick, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok _ =>
  clear run
  obtain ⟨s, i, w, L, rfl⟩ := HostArm.lent whole lend
  have mem := List.mem_of_getElem? L.generator
  suffices Start.tokenOf w = some parent.payload by
    rcases typed e here is s (List.mem_of_getElem? L.state) _ mem this with ⟨q, kind⟩ | ⟨h, kind⟩
    · exact (W.1 s L.state).2 _ mem q kind
    · exact (W.2 s L.state).2 _ mem h kind
  unfold scalar.host.pair.tick at tick
  dsimp only [SourceTick.view] at tick
  unfold Start.tokenOf
  cases kind : w.kind <;> simp only [kind] at tick ⊢ <;> obtain ⟨r, due, tick⟩ := bound tick <;> try cases same tick
  all_goals
    cases r with
    | Err => simp at tick
    | Ok _ => rw [← parent', (CardProof.expected_spec due).token]

theorem no_timeout (whole : g.local_node = none) (W : Without n g) : scalar.host.timeout.TransitionState.host_swift_timeout g n parent children ≠ ok (.Ok (), y, c) := by
  intro run
  unfold scalar.host.timeout.TransitionState.host_swift_timeout at run
  obtain ⟨⟨r, _, _, _⟩, expire, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok _ =>
  clear run
  unfold scalar.host.timeout.TransitionState.swift_expire at expire
  obtain ⟨r, _, expire⟩ := bound expire
  cases r with
  | Err => simp at expire
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at expire
  obtain ⟨_, _, expire⟩ := bound expire
  obtain ⟨r, _, expire⟩ := bound expire
  cases r with
  | Err => simp at expire
  | Ok _ =>
  simp only [bind_ok] at expire
  obtain ⟨⟨r, back⟩, lend, expire⟩ := bound expire
  rcases r with (_ | ⟨at', v⟩) | e
  · cases same expire
  · cases kind : v.generator.kind <;> simp only [uncurry, kind] at expire <;> try cases same expire
    exact no_sender whole W lend _ kind
  · cases same expire

theorem no_feedback {said header} (whole : g.local_node = none) (inv : StoreInv payloadOf g.packets) (W : Without n g) :
    scalar.host.TransitionState.host_swift_feedback_arrival S g n parent p said header children ≠ ok (.Ok (), y, c) := by
  intro run
  unfold scalar.host.TransitionState.host_swift_feedback_arrival at run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨r, z'⟩, ends, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩, -⟩ := HostReply.delivered (.inr rfl) inv ends
  obtain ⟨⟨_ | e, back⟩, lend, run⟩ := bound run
  swap
  · cases same run
  rename_i v
  obtain ⟨v, index⟩ := v
  obtain ⟨s, i, here, _, rfl, gens, _⟩ := HostArm.stages_lent (by exact whole) lend
  simp only [uncurry] at run
  obtain ⟨⟨_ | at', _⟩, _, run⟩ := bound run
  · cases same run
  obtain ⟨w, get, run⟩ := bound run
  have mem : w ∈ s.generators.val := by
    rw [gens] at get
    unfold stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index Slice.index_usize at get
    split at get
    · simp at get
    · rename_i eq; cases same get; exact List.mem_of_getElem? eq
  cases kind : w.kind <;> rw [kind] at run <;> try cases same run
  exact (W.1 s here).2 w mem _ kind

/-! ## The calls of the two dispatchers -/

/-- The engine calls handler `h` for LP `n`, through the dispatcher of Swift if `F`, and the call returns the state `y` and the events `c`. `S` and `D` are
    the flags of the run for spraying and for ports that trim or mark at departure. -/
def Handles (F S D : Bool) (x : State) (n : Node) (h : model.TransitionHandler) (parent : event.Event) (y : State) (c : alloc.vec.Vec event.Event) : Prop :=
  if F then scalar.TransitionState.dispatch_swift_selected S D x n h parent (alloc.vec.Vec.new _) = ok (.Ok (), y, c)
  else scalar.TransitionState.dispatch_selected false S D x n h parent (alloc.vec.Vec.new _) none = ok (.Ok (), y, c, none)

/-- A driver of a run with Swift, to use what the serial proofs say about its dispatcher. -/
def drives (S D : Bool) : DispatchProof.Driver Unit State Unit where
  hot := false
  copy := ⟨⟨fun _ => ok (), fun _ _ => ok ()⟩⟩
  ops := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false S true D
  callback := ⟨⟨fun _ _ => ok ()⟩, fun _ _ => ok ((), ())⟩
  nodes := Slice.new _
  stop := 0#u64
  horizon := none

theorem enters : Enters (drives S D) (swiftly S D) := enters_swift rfl

theorem Handles.driven {h : model.TransitionHandler} (run : Handles true S D x n h parent y c) : (drives S D).ops.dispatch_into x n h parent (alloc.vec.Vec.new _) = ok (.Ok (), y, c) :=
  (enters x n h parent (alloc.vec.Vec.new _)).trans run

open DispatchProof.Sizes (Holds)

theorem deliver_out {hop d r} : Holds (scalar.TransitionState.deliver_hpcc_int x hop d r none) fun v => v.2.2 = none := by
  unfold scalar.TransitionState.deliver_hpcc_int; dsimp only; unwind <;> rfl

theorem dequeue_out {at' port hop d now} : Holds (scalar.switch.TransitionState.switch_hpcc_dequeue x at' port hop d now none) fun v => v.2.2 = none := by
  unfold scalar.switch.TransitionState.switch_hpcc_dequeue; dsimp only; unwind <;> first | rfl | (have out := deliver_out _ ‹scalar.TransitionState.deliver_hpcc_int _ _ _ _ none = ok _›; exact out)

attribute [local irreducible] scalar.switch.TransitionState.switch_hpcc_dequeue in
theorem launch_out {port p target} : Holds (scalar.switch.TransitionState.launch S x n parent port p target none) fun v => v.2.2 = none := by
  unfold scalar.switch.TransitionState.launch; dsimp only; unwind <;> first | rfl | (have out := dequeue_out _ ‹scalar.switch.TransitionState.switch_hpcc_dequeue _ _ _ _ _ _ none = ok _›; exact out)

theorem credit_out {port} : Holds (scalar.switch.TransitionState.switch_credit_tx_ready false S x n parent port children none) fun v => v.2.2.2 = none := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  dsimp only
  unwind <;> first | rfl | (have out := launch_out _ ‹scalar.switch.TransitionState.launch _ _ _ _ _ _ _ none = ok _›; exact out)

attribute [local irreducible] scalar.switch.TransitionState.switch_credit_tx_ready scalar.switch.TransitionState.launch in
theorem switch_out : Holds (scalar.switch.TransitionState.switch_tx_ready_with false S D x n parent children none) fun v => v.2.2.2 = none := by
  unfold scalar.switch.TransitionState.switch_tx_ready_with
  dsimp only
  iterate 8 (all_goals unwind; all_goals try refine DispatchProof.Sizes.Holds.either (fun _ => ?_) fun _ => ?_)
  all_goals first
    | rfl
    | (have out := credit_out _ ‹scalar.switch.TransitionState.switch_credit_tx_ready _ _ _ _ _ _ _ none = ok _›; exact out)
    | (have out := launch_out _ ‹scalar.switch.TransitionState.launch _ _ _ _ _ _ _ none = ok _›; exact out)

/-- **The dispatcher of Swift leaves these calls to the common one.** At a host with Swift these are the first packet of a source, the end of a transmission, and the
    arrivals and timers that do not belong to Swift. At a switch it is each call. -/
theorem Handles.common {F h} (is : Common x n parent) (other : h ≠ .HostTxReady) (run : Handles F S D x n h parent y c) :
    scalar.TransitionState.dispatch_selected false S D x n h parent (alloc.vec.Vec.new _) none = ok (.Ok (), y, c, none) := by
  cases F with
  | false => exact run
  | true =>
    have run := Into.common is run
    unfold shipped at run
    obtain ⟨⟨_, _, _, out⟩, run, eq⟩ := bound run
    cases same eq
    suffices out = none from this ▸ run
    cases h
    case SwitchRemoteArrival =>
      rw [Routing.selected] at run
      obtain ⟨⟨_, _, _⟩, _, run⟩ := bound run
      cases same run; rfl
    all_goals simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok, ne_eq, not_true_eq_false] at run other
    case SwitchTxReady =>
      obtain ⟨⟨r, _, _, _⟩, call, run⟩ := bound run
      have none := switch_out _ call
      cases r <;> simp only [uncurry, bind_assoc_eq, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
      · cases same run; exact none
      · simp at run
    all_goals (obtain ⟨⟨_, _, _⟩, _, run⟩ := bound run; cases same run; rfl)

theorem arrival_run {out} (run : scalar.TransitionState.dispatch_selected false S D x n .HostRemoteArrival parent blank none = ok (.Ok (), y, c, out)) :
    scalar.host.TransitionState.host_remote_arrival false S D x n parent blank = ok (.Ok (), y, c) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  obtain ⟨⟨_, _, _⟩, call, run⟩ := bound run
  cases same run; exact call

theorem pacing_run {out} (run : scalar.TransitionState.dispatch_selected false S D x n .HostPacingTimer parent blank none = ok (.Ok (), y, c, out)) :
    scalar.host.TransitionState.dispatch_host_pacing_timer S x n parent blank = ok (.Ok (), y, c) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  obtain ⟨⟨_, _, _⟩, call, run⟩ := bound run
  cases same run; exact call

theorem timeout_run {out} (run : scalar.TransitionState.dispatch_selected false S D x n .HostRetransmissionTimeout parent blank none = ok (.Ok (), y, c, out)) :
    scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false S x n parent blank = ok (.Ok (), y, c) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  obtain ⟨⟨_, _, _⟩, call, run⟩ := bound run
  cases same run; exact call

theorem ready_run {out} (run : scalar.TransitionState.dispatch_selected false S D x n .HostTxReady parent blank none = ok (.Ok (), y, c, out)) :
    HostArm.step false S D x n parent blank = ok (.Ok (), y, c) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  unfold HostArm.step
  change scalar.host.TransitionState.host_tx_ready false S D x n parent blank none = _ at run
  rw [run, bind_ok]; rfl

/-- A call for an arrival or a pacing timer in a run with Swift reads the packet of its event first. -/
theorem Handles.reads {F h} (inv : StoreInv payloadOf x.packets) (host : n.kind = .Host) (due : parent.kind = .RemoteArrival ∧ h = .HostRemoteArrival ∨ parent.kind = .PacingTimer ∧ h = .HostPacingTimer)
    (run : Handles F S D x n h parent y c) : ∃ e, packets x parent.payload.val = some e := by
  have ok' : ∀ {r}, scalar.TransitionState.packet x parent.payload = ok r → (∃ e, r = .Err e) ∨ ∃ e, packets x parent.payload.val = some e := fun {r} read => by
    cases r with
    | Err e => exact .inl ⟨e, rfl⟩
    | Ok d => obtain ⟨e, here, _⟩ := HostArm.packet_read inv read; exact .inr ⟨e, here⟩
  cases F with
  | false =>
    rcases due with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have run := arrival_run run
      rw [arrival_eq] at run
      obtain ⟨r, read, run⟩ := bound run
      rcases ok' read with ⟨_, rfl⟩ | h
      · cases same run
      · exact h
    · have run := pacing_run run
      rw [pacing_eq] at run
      obtain ⟨r, read, run⟩ := bound run
      rcases ok' read with ⟨_, rfl⟩ | h
      · cases same run
      · exact h
  | true =>
    have run : scalar.TransitionState.dispatch_swift_selected S D x n h parent (alloc.vec.Vec.new _) = ok (.Ok (), y, c) := run
    unfold scalar.TransitionState.dispatch_swift_selected at run
    rw [show model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq n.kind .Host = ok true by rw [host]; simp [model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq, model.NodeKind.read_discriminant]] at run
    simp only [bind_ok, ite_true] at run
    rcases due with ⟨due, -⟩ | ⟨due, -⟩ <;> simp only [due] at run <;>
    · obtain ⟨r, read, run⟩ := bound run
      rcases ok' read with ⟨_, rfl⟩ | h
      · simp at run
      · exact h

/-! ## The four events -/

variable {F : Bool}

/-- What the arrivals below share: both tables have the packet, with the same header, and no path choice is open. -/
structure Arrived (S : Bool) (n : Node) (g l : State) (parent : event.Event) (e f : Entry) : Prop where
  twin : Twin n (arrival parent.payload) (g, l) g l
  store : StoreInv payloadOf g.packets
  lstore : StoreInv payloadOf l.packets
  whole : g.local_node = none
  host : n.kind = .Host
  due : parent.kind = .RemoteArrival
  on : S = g.spray.isSome
  serial : packets g parent.payload.val = some e
  local' : packets l parent.payload.val = some f
  alike : e.descriptor = f.descriptor
  key : f.descriptor.id.val = parent.payload.val
  out : parent.payload.val ∉ waiting l

variable {e f : Entry}

theorem Arrived.bare (H : Arrived S n g l parent e f) : arrival parent.payload f.descriptor.id.val ∧ packets l f.descriptor.id.val ≠ none ∧ f.descriptor.id.val ∉ waiting l :=
  ⟨by rw [H.key]; rfl, by rw [H.key, H.local']; nofun, by rw [H.key]; exact H.out⟩

/-- Data of Swift: the receiver takes it and sends an acknowledgment. -/
theorem Arrived.data {header} (H : Arrived S n g l parent e f) (is : f.descriptor.kind = .SwiftData header) (idle : F = false → Without n g)
    (serial : Handles true S D g n .HostRemoteArrival parent g' c) (local' : Handles F S D' l n .HostRemoteArrival parent l' c') : c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  have one := Into.swift_data enters H.host H.due H.store H.serial (H.alike ▸ is) serial.driven
  rw [H.alike] at one
  cases F with
  | false => exact absurd one (no_data H.whole H.store (idle rfl))
  | true => exact (swift_data_agree H.twin H.on H.host H.bare.1 H.bare.2.1 H.bare.2.2 _ _ one (Into.swift_data enters H.host H.due H.lstore H.local' is local'.driven) _ _ rfl rfl).symm

/-- An acknowledgment of Swift: the sender takes it. -/
theorem Arrived.says {said header} (H : Arrived S n g l parent e f) (is : Into.SwiftSays f.descriptor.kind said header) (idle : F = false → Without n g)
    (serial : Handles true S D g n .HostRemoteArrival parent g' c) (local' : Handles F S D' l n .HostRemoteArrival parent l' c') : c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  have one := Into.swift_feedback enters H.host H.due H.store H.serial (H.alike ▸ is) serial.driven
  rw [H.alike] at one
  cases F with
  | false => exact absurd one (no_feedback H.whole H.store (idle rfl))
  | true => exact (swift_feedback_agree H.twin H.on H.host H.bare.1 H.bare.2.1 H.bare.2.2 _ _ one (Into.swift_feedback enters H.host H.due H.lstore H.local' is local'.driven) _ _ rfl rfl).symm

/-- Data of Falcon: the receiver takes it and sends an acknowledgment. -/
theorem Arrived.falconData {header} (H : Arrived S n g l parent e f) (is : f.descriptor.kind = .FalconData header) (idle : F = false → Without n g)
    (serial : Handles true S D g n .HostRemoteArrival parent g' c) (local' : Handles F S D' l n .HostRemoteArrival parent l' c') : c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  have one := Into.falcon_data enters H.host H.due H.store H.serial (H.alike ▸ is) serial.driven
  rw [H.alike] at one
  cases F with
  | false => exact absurd one (no_falcon_data H.whole H.store (idle rfl).2)
  | true => exact (falcon_data_agree H.twin H.on H.host H.bare.1 H.bare.2.1 H.bare.2.2 _ _ one (Into.falcon_data enters H.host H.due H.lstore H.local' is local'.driven) _ _ rfl rfl).symm

/-- An acknowledgment of Falcon: the sender takes it. -/
theorem Arrived.falconReply {said header} (H : Arrived S n g l parent e f) (is : Into.FalconSays f.descriptor.kind said header) (idle : F = false → Without n g)
    (serial : Handles true S D g n .HostRemoteArrival parent g' c) (local' : Handles F S D' l n .HostRemoteArrival parent l' c') : c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  have one := Into.falcon_feedback enters H.host H.due H.store H.serial (H.alike ▸ is) serial.driven
  rw [H.alike] at one
  cases F with
  | false => exact absurd one (no_falcon_reply H.host H.whole H.store (idle rfl).2)
  | true => exact (falcon_reply_agree H.twin H.on H.host H.bare.1 H.bare.2.1 H.bare.2.2 _ _ one (Into.falcon_feedback enters H.host H.due H.lstore H.local' is local'.driven) _ _ rfl rfl).symm

/-- **A packet arrives at a host in a run with Swift.** `F` is what the worker passes. `idle`: a host whose worker has no store for Swift has no
    sender and no receiver of it. -/
theorem swift_arrival_same (P : Part n g l) (host : n.kind = .Host) (due : parent.kind = .RemoteArrival) (on : S = g.spray.isSome) (plain : Plain g l parent.payload)
    (hears : S = true → ∀ y, packets l parent.payload.val = some y → Hears n g y.descriptor) (idle : F = false → Without n g) (which : Chosen n g) (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0)
    (out : parent.payload.val ∉ waiting l) (serial : Handles true S D g n .HostRemoteArrival parent g' c) (local' : Handles F S D l n .HostRemoteArrival parent l' c') :
    c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  have T := P.twin (arrival parent.payload) fun _ h => h ▸ fresh
  obtain ⟨y, here⟩ := Handles.reads P.lstore host (.inl ⟨due, rfl⟩) local'
  obtain ⟨⟨x, hereG, alike⟩, key⟩ := T.arrived rfl here
  have H : Arrived S n g l parent x y := ⟨T, P.store, P.lstore, P.whole, host, due, on, hereG, here, alike, congrArg (·.val) key, out⟩
  have usual := @remote_arrival_agree n _ (g, l) g l S D parent (alloc.vec.Vec.new _) T host rfl out which on plain hears
  by_cases foreign : Foreign y.descriptor.kind
  · have one := Handles.common (h := .HostRemoteArrival) (.arrival due ⟨P.store, x, hereG, alike ▸ foreign⟩) nofun serial
    have two := Handles.common (h := .HostRemoteArrival) (.arrival due ⟨P.lstore, y, here, foreign⟩) nofun local'
    exact (usual _ _ (arrival_run one) (arrival_run two) _ _ rfl rfl).symm
  cases kind : y.descriptor.kind <;> rw [kind] at foreign <;> first
    | exact absurd trivial foreign
    | exact H.data kind idle serial local'
    | exact H.says (said := .Ack) (by rw [kind]; exact rfl) idle serial local'
    | exact H.says (said := .Nack) (by rw [kind]; exact rfl) idle serial local'
    | exact H.says (said := .ResourceNack) (by rw [kind]; exact rfl) idle serial local'
    | exact H.falconData kind idle serial local'
    | exact H.falconReply (said := .Ack) (by rw [kind]; exact rfl) idle serial local'
    | exact H.falconReply (said := .Nack) (by rw [kind]; exact rfl) idle serial local'
    | exact H.falconReply (said := .ExtendedAck) (by rw [kind]; exact rfl) idle serial local'

/-- The packet of a timer of Swift or Falcon. It stays with its host. -/
def timed : image.PacketKind → Bool
  | .SwiftPacingTimer | .SwiftDrainTimer | .FalconPacingTimer | .FalconAckTimer => true
  | _ => false

theorem unclocked_iff {k : image.PacketKind} : Unclocked k ↔ timed k = false := by cases k <;> simp [Unclocked, timed]

/-- The packet of a pacing timer, if it is not a token of a queue pair or of Swift. -/
def Brings (g : State) (id : event.PayloadId) (p : Nat) : Prop := Carried g id p ∧ ∀ x, packets g p = some x → timed x.descriptor.kind = false

/-- **A pacing timer expires at a host in a run with Swift.** -/
theorem swift_pacing_same (P : Part n g l) (host : n.kind = .Host) (due : parent.kind = .PacingTimer) (on : S = g.spray.isSome) (idle : F = false → Without n g)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting l)
    (bare : Brings g parent.payload parent.payload.val → picked g.spray parent.payload.val = none) (typed : F = false → Typed g parent.payload)
    (serial : Handles true S D g n .HostPacingTimer parent g' c) (local' : Handles F S D' l n .HostPacingTimer parent l' c') :
    c = c' ∧ Twin n (starting (Brings g parent.payload)) (g, l) g' l' := by
  have T := P.twin (starting (Brings g parent.payload)) fun _ h => h.1.1 ▸ fresh
  obtain ⟨y, here⟩ := Handles.reads P.lstore host (.inr ⟨due, rfl⟩) local'
  obtain ⟨x, hereG, C⟩ := (P.held parent.payload.val).copy y here
  have alike := (C.exact (fresh y here)).1
  cases kind : timed y.descriptor.kind with
  | false =>
    have kindG : timed x.descriptor.kind = false := alike ▸ kind
    have one := Handles.common (h := .HostPacingTimer) (.timer due ⟨P.store, x, hereG, unclocked_iff.mpr kindG⟩) nofun serial
    have two := Handles.common (h := .HostPacingTimer) (.timer due ⟨P.lstore, y, here, unclocked_iff.mpr kind⟩) nofun local'
    refine (pacing_agree T host out on (fun x' h plain => ?_) _ _ (pacing_run one) (pacing_run two) _ _ rfl rfl).symm
    have own : Brings g parent.payload parent.payload.val := ⟨⟨rfl, x', h, plain⟩, fun x' h => by cases h.symm.trans hereG; exact kindG⟩
    exact ⟨own, own, bare own⟩
  | true =>
  cases is : y.descriptor.kind <;> rw [is] at kind <;> cases kind
  · have one := Into.swift_pacing enters host due P.store hereG (alike ▸ is) serial.driven
    rw [alike] at one
    cases F with
    | false => exact absurd one (no_tick P.whole (idle rfl) (typed rfl) hereG (.inl (alike ▸ is)))
    | true => exact (pair_tick_agree T host _ _ one (Into.swift_pacing enters host due P.lstore here is local'.driven) _ _ rfl rfl).symm
  · have one := Into.swift_drain enters host due P.store hereG (alike ▸ is) serial.driven
    rw [alike] at one
    cases F with
    | false => exact absurd one (no_drain P.whole (idle rfl))
    | true => exact (drain_timer_agree T _ _ one (Into.swift_drain enters host due P.lstore here is local'.driven) _ _ rfl rfl).symm
  · have one := Into.falcon_pacing enters host due P.store hereG (alike ▸ is) serial.driven
    rw [alike] at one
    cases F with
    | false => exact absurd one (no_tick P.whole (idle rfl) (typed rfl) hereG (.inr (alike ▸ is)))
    | true => exact (pair_tick_agree T host _ _ one (Into.falcon_pacing enters host due P.lstore here is local'.driven) _ _ rfl rfl).symm
  · have one := Into.falcon_ack_due enters host due P.store hereG (alike ▸ is) serial.driven
    rw [alike] at one
    cases F with
    | false => exact absurd one (no_falcon_ack P.whole (idle rfl).2)
    | true => exact (falcon_ack_agree T host _ _ one (Into.falcon_ack_due enters host due P.lstore here is local'.driven) _ _ rfl rfl).symm

/-- **A retransmission timer expires at a host in a run with Swift.** `known`: the worker has the token of a queue pair, also of Swift, if the serial
    engine has it. -/
theorem swift_timeout_same (P : Part n g l) (host : n.kind = .Host) (due : parent.kind = .RetransmissionTimeout) (idle : F = false → Without n g) (which : Chosen n g)
    (known : Tokened parent.payload g l) (known' : ∀ x, packets g parent.payload.val = some x → (x.descriptor.kind = .SwiftPacingTimer ∨ x.descriptor.kind = .FalconPacingTimer) → packets l parent.payload.val ≠ none)
    (serial : Handles true S D g n .HostRetransmissionTimeout parent g' c) (local' : Handles F S D' l n .HostRetransmissionTimeout parent l' c') :
    c = c' ∧ Twin n nothing (g, l) g' l' := by
  have T := P.twin nothing fun _ h => h.elim
  have same' : ∀ y, packets l parent.payload.val = some y → ∃ x, packets g parent.payload.val = some x ∧ Copy (SwitchArm.saved g.packets parent.payload.val) x y := fun y here => by
    obtain ⟨x, h, C⟩ := (P.held parent.payload.val).copy y here
    exact ⟨x, h, C⟩
  let swift : image.PacketKind → Bool := fun | .SwiftPacingTimer => true | _ => false
  have swifts : ∀ {k}, k = .SwiftPacingTimer ↔ swift k = true := fun {k} => by cases k <;> simp [swift]
  have kinds : ∀ {s x y}, Copy s x y → (y.descriptor.kind = .SwiftPacingTimer ↔ x.descriptor.kind = .SwiftPacingTimer) := fun C => by
    rw [swifts, swifts, C.kind (f := swift) fun _ _ => rfl]
  by_cases token : ∃ x, packets g parent.payload.val = some x ∧ x.descriptor.kind = .SwiftPacingTimer
  · obtain ⟨x, hereG, is⟩ := token
    obtain ⟨y, here⟩ := Option.ne_none_iff_exists'.mp (known' x hereG (.inl is))
    obtain ⟨_, h, C⟩ := same' y here
    cases hereG.symm.trans h
    have one := Into.swift_timeout enters host due P.store hereG is serial.driven
    cases F with
    | false => exact absurd one (no_timeout P.whole (idle rfl))
    | true => exact (swift_timeout_agree T (fun x h _ cut => by cases h.symm.trans hereG; rw [is] at cut; cases cut) _ _ one (Into.swift_timeout enters host due P.lstore here ((kinds C).mpr is) local'.driven) _ _ rfl rfl).symm
  let falcon : image.PacketKind → Bool := fun | .FalconPacingTimer => true | _ => false
  have falcons : ∀ {k}, k = .FalconPacingTimer ↔ falcon k = true := fun {k} => by cases k <;> simp [falcon]
  have kindsF : ∀ {s x y}, Copy s x y → (y.descriptor.kind = .FalconPacingTimer ↔ x.descriptor.kind = .FalconPacingTimer) := fun C => by
    rw [falcons, falcons, C.kind (f := falcon) fun _ _ => rfl]
  by_cases tokenF : ∃ x, packets g parent.payload.val = some x ∧ x.descriptor.kind = .FalconPacingTimer
  · obtain ⟨x, hereG, is⟩ := tokenF
    obtain ⟨y, here⟩ := Option.ne_none_iff_exists'.mp (known' x hereG (.inr is))
    obtain ⟨_, h, C⟩ := same' y here
    cases hereG.symm.trans h
    have one := Into.falcon_timeout enters host due P.store hereG is serial.driven
    cases F with
    | false => exact absurd one (no_falcon_timeout P.whole (idle rfl).2)
    | true => exact (falcon_timeout_agree T (fun x h _ cut => by cases h.symm.trans hereG; rw [is] at cut; cases cut) _ _ one (Into.falcon_timeout enters host due P.lstore here ((kindsF C).mpr is) local'.driven) _ _ rfl rfl).symm
  · have one := Handles.common (h := .HostRetransmissionTimeout) (.timeout due P.store fun x h => ⟨fun is => token ⟨x, h, is⟩, fun is => tokenF ⟨x, h, is⟩⟩) nofun serial
    have two := Handles.common (h := .HostRetransmissionTimeout) (.timeout due P.lstore fun y h =>
      have ⟨x, h', C⟩ := same' y h
      ⟨fun is => token ⟨x, h', (kinds C).mp is⟩, fun is => tokenF ⟨x, h', (kindsF C).mp is⟩⟩) nofun local'
    exact host_timeout_same P host which known (timeout_run one) (timeout_run two)

theorem Handles.starts (host : n.kind = .Host) (due : parent.kind = .TxReady) (run : Handles true S D x n .HostTxReady parent y c) : Started S D x n parent y c :=
  Into.swift_ready enters host due run.driven

/-- **The transmitter of a host is due in a run with Swift.** If the worker uses the dispatcher of Swift, then both engines write the departure time into the
    packet that leaves. It waited at the host when the call began, or the host has built it. Both tables have it with the same header. If the worker uses the
    common dispatcher, then `plain` says that the packet is not one of Swift. -/
theorem swift_ready_same (P : Part n g l) (host : n.kind = .Host) (due : parent.kind = .TxReady) (once : (waiting l).Nodup) (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l))
    (dry : ∀ p, SwitchArm.saved g.packets p = 0#u32) (steered : S = true → DispatchProof.Completion.Steered g)
    (plain : F = false → ∀ s p, (HostArm.states g'.hosts)[(home n).val]? = some s → s.in_service = some p → ∀ x, packets g' p.val = some x → departureStamp x.descriptor.kind = false)
    (flags : SameFlag n g l g')
    (serial : Handles true S D g n .HostTxReady parent g' c) (local' : Handles F S D l n .HostTxReady parent l' c') :
    c = c' ∧ ∃ z, HostHanding D n parent (alloc.vec.Vec.new _) c z g' ∧ Twin n (.sends l') (g, l) z l' ∧ ∀ q, Serving l' q → (q ∈ waiting l ∨ packets g q = none ∧ packets l q = none) ∧ ∃ x y, packets z q = some x ∧ packets l' q = some y ∧ y.descriptor = x.descriptor := by
  cases F with
  | true => exact swift_start_same P host once roots ready dry steered flags (serial.starts host due) (local'.starts host due)
  | false =>
    obtain ⟨eq, z, over, T, leaves⟩ := plain_start_same P host once roots ready dry steered (plain rfl) flags (serial.starts host due) (ready_run local')
    exact ⟨eq, z, over, T, leaves⟩

/-! ## The other workers -/

variable {m : Node} {k k' : State}

/-- **An arrival at another host keeps the part of `n`** in a run with Swift. -/
theorem swift_arrival_elsewhere (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters ≠ 0) (host : m.kind = .Host) (due : parent.kind = .RemoteArrival) (on : S = g.spray.isSome) (plain : Plain g k parent.payload)
    (hears : S = true → ∀ y, packets k parent.payload.val = some y → Hears m g y.descriptor) (single : ∀ p, SwitchArm.saved g.packets p ≠ 0#u32 → sent (packets g p) = 1)
    (idle : F = false → Without m g) (which : Chosen m g) (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0)
    (out : parent.payload.val ∉ waiting k) (serial : Handles true S D g m .HostRemoteArrival parent g' c) (local' : Handles F S D k m .HostRemoteArrival parent k' c') : Part n g' l :=
  (swift_arrival_same Q host due on plain hears idle which fresh out serial local').2.keeps P apart share (fun _ h => h ▸ away) (fun _ h => h.elim) single

/-- **A pacing timer at another host keeps the part of `n`** in a run with Swift. -/
theorem swift_pacing_elsewhere (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (absent : Brings g parent.payload parent.payload.val → packets l parent.payload.val = none) (host : m.kind = .Host) (due : parent.kind = .PacingTimer) (on : S = g.spray.isSome)
    (single : ∀ p, SwitchArm.saved g.packets p ≠ 0#u32 → sent (packets g p) = 1) (bare : Brings g parent.payload parent.payload.val → picked g.spray parent.payload.val = none)
    (idle : F = false → Without m g) (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting k) (typed : F = false → Typed g parent.payload)
    (serial : Handles true S D g m .HostPacingTimer parent g' c) (local' : Handles F S D' k m .HostPacingTimer parent k' c') : Part n g' l := by
  have gone : ∀ p, Brings g parent.payload p → packets l p = none := fun p h => by have eq := h.1.1; subst eq; exact absent h
  exact (swift_pacing_same Q host due on idle fresh out bare typed serial local').2.keeps P apart share (fun p h y at' => nomatch (gone p h).symm.trans at') gone single

/-- **A timeout at another host keeps the part of `n`** in a run with Swift. -/
theorem swift_timeout_elsewhere (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (host : m.kind = .Host) (single : ∀ p, SwitchArm.saved g.packets p ≠ 0#u32 → sent (packets g p) = 1) (due : parent.kind = .RetransmissionTimeout) (idle : F = false → Without m g) (which : Chosen m g) (known : Tokened parent.payload g k)
    (known' : ∀ x, packets g parent.payload.val = some x → (x.descriptor.kind = .SwiftPacingTimer ∨ x.descriptor.kind = .FalconPacingTimer) → packets k parent.payload.val ≠ none)
    (serial : Handles true S D g m .HostRetransmissionTimeout parent g' c) (local' : Handles F S D' k m .HostRetransmissionTimeout parent k' c') : Part n g' l :=
  (swift_timeout_same Q host due idle which known known' serial local').2.keeps P apart share (fun _ h => h.elim) (fun _ h => h.elim) single

/-- **A start at another host keeps the part of `n`** in a run with Swift, up to the SACK blocks that go to the next LP. `alone`: only the worker of its host
    has the packet that leaves. -/
theorem swift_ready_elsewhere (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (alone : ∀ q, Serving k' q → packets l q = none) (host : m.kind = .Host) (due : parent.kind = .TxReady) (once : (waiting k).Nodup) (roots : Roots g.image m k.hosts) (ready : Ready m nothing (g, k))
    (dry : ∀ p, SwitchArm.saved g.packets p = 0#u32) (steered : S = true → DispatchProof.Completion.Steered g)
    (plain : F = false → ∀ s p, (HostArm.states g'.hosts)[(home m).val]? = some s → s.in_service = some p → ∀ x, packets g' p.val = some x → departureStamp x.descriptor.kind = false)
    (flags : SameFlag m g k g')
    (serial : Handles true S D g m .HostTxReady parent g' c) (local' : Handles F S D k m .HostTxReady parent k' c') : ∃ z, HostHanding D m parent (alloc.vec.Vec.new _) c z g' ∧ Part n z l := by
  obtain ⟨-, z, over, T, -⟩ := swift_ready_same Q host due once roots ready dry steered plain flags serial local'
  exact ⟨z, over, T.keeps P apart share (fun _ h => h.elim) (fun _ h => h.elim) (fun p cut => absurd (dry p) cut) fun q serves y here => nomatch (alone q serves).symm.trans here⟩

end LocalProof
