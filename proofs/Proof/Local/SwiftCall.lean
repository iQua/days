import Proof.Local.SwiftStart
import Proof.Dispatch.SwiftRoutes
import Proof.Dispatch.SwiftTick
import Proof.Dispatch.SwiftDrain
import Proof.Dispatch.SwiftReopen

/-! # The dispatcher of a run with Swift

In a run with Swift the serial engine calls `dispatch_swift_selected` for each event. A worker calls it only if its LP is a host with a
sender or a receiver of Swift (`swifted`), and the common dispatcher otherwise. The theorems here are about a host, for both forms of its worker,
and for the four events that this dispatcher treats in its own way: an arrival, a start, a pacing timer and a timeout. All other
calls go to the common dispatcher in both engines (`Handles.common`). -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)
open DispatchProof.HostArm (states)
open DispatchProof.Into (Enters swiftly shipped Foreign Unclocked Carries Common enters_swift)
open StoreProof (StoreInv payloadOf)

variable {n : Node} {A : Owned} {o : State × State} {g l x y g' l' : State} {parent : event.Event} {blank children c c' : alloc.vec.Vec event.Event} {p : Packet}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## A host without Swift

The serial engine looks for the state of Swift at this host, finds none, and returns an error. -/

/-- Host `n` has no sender and no receiver of Swift. Its table of receivers may be there and empty. -/
def Without (n : Node) (g : State) : Prop :=
  ∀ s, (states g.hosts)[n.state_slot.val]? = some s → (HostArm.receiversOf s).swift = [] ∧ ∀ x ∈ s.generators.val, ∀ q, x.kind ≠ .Swift q

theorem no_data {header} (whole : g.local_node = none) (inv : StoreInv payloadOf g.packets) (W : Without n g) :
    scalar.host.TransitionState.host_swift_data_arrival g n parent p header children ≠ ok (.Ok (), y, c) := by
  intro run
  obtain ⟨s, rs, _, _, _, _, _, _, _, _, _, _, _, _, _, has, _, at', _, _, _, _, T, _⟩ := HostArm.swift_data_does whole inv run
  have empty := (W s T.host).1
  simp only [HostArm.receiversOf, has, Option.map_some, Option.getD_some] at empty
  rw [empty] at at'; cases at'

theorem no_drain (whole : g.local_node = none) (W : Without n g) : scalar.host.TransitionState.host_swift_drain_timer g n parent p children ≠ ok (.Ok (), y, c) := by
  intro run
  obtain ⟨s, rs, _, _, _, _, _, _, _, here, has, _, at', _⟩ := HostArm.drain_does whole run
  have empty := (W s here).1
  simp only [HostArm.receiversOf, has, Option.map_some, Option.getD_some] at empty
  rw [empty] at at'; cases at'

theorem no_sender {flow at' v back} (whole : g.local_node = none) (W : Without n g) (run : scalar.TransitionState.flow_source_mut g n flow = ok (.Ok (some (at', v)), back)) (q) :
    v.generator.kind ≠ .Swift q := by
  obtain ⟨s, i, w, L, rfl⟩ := HostArm.lent whole run
  exact (W s L.state).2 _ (List.mem_of_getElem? L.generator) q

theorem no_tick (whole : g.local_node = none) (W : Without n g) : scalar.host.TransitionState.host_swift_pacing_timer g n parent p children ≠ ok (.Ok (), y, c) := by
  intro run
  unfold scalar.host.TransitionState.host_swift_pacing_timer scalar.host.pair.TransitionState.host_pair_timer at run
  obtain ⟨⟨r, _, _, _⟩, tick, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok _ =>
  clear run
  unfold scalar.host.pair.TransitionState.pair_tick at tick
  obtain ⟨_, _, tick⟩ := bound tick
  obtain ⟨⟨r, back⟩, lend, tick⟩ := bound tick
  rcases r with (_ | ⟨at', v⟩) | e
  · cases same tick
  · obtain ⟨_, _, tick⟩ := bound tick
    obtain ⟨_, _, tick⟩ := bound tick
    obtain ⟨⟨r, _, _, _, _, _, _⟩, step, tick⟩ := bound tick
    cases r with
    | Err => simp at tick
    | Ok _ =>
    unfold scalar.host.pair.tick at step
    rw [ite_eq_right (by simp [scalar.host.pair.GO_BACK_N]), ite_eq_right (by simp [scalar.host.pair.SELECTIVE]), ite_eq_left (by simp [scalar.host.pair.SWIFT])] at step
    obtain ⟨⟨r, _, _, _, _, _⟩, step, eq⟩ := bound step
    cases same eq
    obtain ⟨q, _, _, _, kind, _⟩ := PairTick.swift_ticked step
    exact no_sender whole W lend q kind
  · cases same tick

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
  obtain ⟨⟨r, back⟩, lend, expire⟩ := bound expire
  rcases r with (_ | ⟨at', v⟩) | e
  · cases same expire
  · cases kind : v.generator.kind <;> simp only [uncurry, kind] at expire <;> try cases same expire
    exact no_sender whole W lend _ kind
  · cases same expire

theorem no_feedback {said header} (whole : g.local_node = none) (inv : StoreInv payloadOf g.packets) (W : Without n g) :
    scalar.host.TransitionState.host_swift_feedback_arrival g n parent p said header children ≠ ok (.Ok (), y, c) := by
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
  obtain ⟨⟨r, z⟩, log, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨⟨r, z'⟩, mark, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  have ends : scalar.host.TransitionState.deliver false g n.id parent p .Feedback = ok (.Ok (), z') := by
    simp only [scalar.host.TransitionState.deliver, log, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      scalar.TransitionState.mark_terminal_mode, mark, Bool.false_eq_true, ite_false]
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
  exact (W s here).2 w mem _ kind

/-- A store without Swift has no places of Swift pairs. -/
theorem Twin.unpaired (T : Twin n A o g l) (host : n.kind = .Host) (off : swifted o.2 = false) : (swifts g.hosts (home n).val).2 = [] := by
  have none' : HostArm.swiftTables l.hosts = none := by
    have := T.same_form.trans off
    rw [swifted_tables] at this
    simpa using this
  rw [T.scales host]; simp [swifts, none']

/-- No pair is parked at a host without Swift. -/
theorem resume_none {C : Type} {F : core.ops.function.Fn C (event.FlowId × image.SwiftGenerator) (core.result.Result Bool scalar.ExecutionError)} {released : C}
    (whole : g.local_node = none) (off : (swifts g.hosts (home n).val).2 = [])
    (run : scalar.host.TransitionState.swift_resume F g n parent released children = ok (.Ok (), y, c)) : y = g ∧ c = children := by
  unfold scalar.host.TransitionState.swift_resume at run
  obtain ⟨r, places, run⟩ := bound run
  cases r with
  | Err => simp at run
  | Ok v =>
  have empty : v.val = [] := by
    unfold scalar.TransitionState.swift_generator_positions at places
    obtain ⟨r, slot, places⟩ := bound places
    simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
    cases same slot
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at places
    obtain ⟨s, read, places⟩ := bound places
    obtain ⟨v', copy, places⟩ := bound places
    cases same places
    have spec := alloc.slice.Slice.to_vec_spec core.clone.CloneUsize s (fun x _ => rfl)
    rw [copy] at spec
    have spec := congrArg (·.val) (Std.WP.spec_ok _ |>.mp spec).symm
    exact spec.trans ((positions_read read).trans off)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨b, test, run⟩ := bound run
  obtain rfl : b = true := by simpa [alloc.vec.Vec.is_empty, empty, eq_comm] using test
  cases same run
  exact ⟨rfl, rfl⟩

theorem pfc_none {priority} (whole : g.local_node = none) (off : (swifts g.hosts (home n).val).2 = [])
    (run : scalar.host.TransitionState.host_swift_resume_pfc g n parent priority children = ok (.Ok (), y, c)) : y = g ∧ c = children := by
  unfold scalar.host.TransitionState.host_swift_resume_pfc at run
  exact resume_none whole off run

theorem credit_none (whole : g.local_node = none) (off : (swifts g.hosts (home n).val).2 = [])
    (run : scalar.host.TransitionState.host_swift_resume_credit g n parent children = ok (.Ok (), y, c)) : y = g ∧ c = children := by
  unfold scalar.host.TransitionState.host_swift_resume_credit at run
  obtain ⟨⟨r, back⟩, lend, run⟩ := bound run
  cases r with
  | Err => cases same run
  | Ok v =>
  obtain ⟨v, index⟩ := v
  have back' : back (.Ok (v, index)) = g := HostArm.lent_back lend
  simp only [uncurry, back'] at run
  split at run
  · cases same run; exact ⟨rfl, rfl⟩
  · obtain ⟨o, _, run⟩ := bound run
    cases o with
    | none => cases same run; exact ⟨rfl, rfl⟩
    | some _ => exact resume_none whole off run

/-! ## The calls of the two dispatchers -/

/-- The engine calls handler `h` for LP `n`, through the dispatcher of Swift if `F`, and the call returns the state `y` and the events `c`. -/
def Handles (F : Bool) (x : State) (n : Node) (h : model.TransitionHandler) (parent : event.Event) (y : State) (c : alloc.vec.Vec event.Event) : Prop :=
  if F then scalar.TransitionState.dispatch_swift_selected x n h parent (alloc.vec.Vec.new _) = ok (.Ok (), y, c)
  else scalar.TransitionState.dispatch_selected false false x n h parent (alloc.vec.Vec.new _) none = ok (.Ok (), y, c, none)

/-- A driver of a run with Swift, to use what the serial proofs say about its dispatcher. -/
def drives : DispatchProof.Driver Unit State Unit where
  hot := false
  copy := ⟨⟨fun _ => ok (), fun _ _ => ok ()⟩⟩
  ops := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false false true
  callback := ⟨⟨fun _ _ => ok ()⟩, fun _ _ => ok ((), ())⟩
  nodes := Slice.new _
  stop := 0#u64
  horizon := none

theorem enters : Enters drives swiftly := enters_swift rfl

theorem Handles.driven {h : model.TransitionHandler} (run : Handles true x n h parent y c) : drives.ops.dispatch_into x n h parent (alloc.vec.Vec.new _) = ok (.Ok (), y, c) :=
  (enters x n h parent (alloc.vec.Vec.new _)).trans run

open DispatchProof.Sizes (Holds)

theorem launch_out {port p target} : Holds (scalar.switch.TransitionState.launch false x n parent port p target none) fun v => v.2.2 = none := by
  unfold scalar.switch.TransitionState.launch; dsimp only; unwind <;> rfl

theorem credit_out {port} : Holds (scalar.switch.TransitionState.switch_credit_tx_ready false false x n parent port children none) fun v => v.2.2.2 = none := by
  unfold scalar.switch.TransitionState.switch_credit_tx_ready
  dsimp only
  unwind <;> first | rfl | exact launch_out _ ‹_›

attribute [local irreducible] scalar.switch.TransitionState.switch_credit_tx_ready scalar.switch.TransitionState.launch in
theorem switch_out : Holds (scalar.switch.TransitionState.switch_tx_ready_with false false x n parent children none) fun v => v.2.2.2 = none := by
  unfold scalar.switch.TransitionState.switch_tx_ready_with
  dsimp only
  unwind <;> first | rfl | exact credit_out | exact launch_out _ ‹_›

/-- **The dispatcher of Swift leaves these calls to the common one.** At a host with Swift these are the first packet of a source, the end of a transmission, and the
    arrivals and timers that do not belong to Swift. At a switch it is each call. -/
theorem Handles.common {F h} (is : Common x n parent) (other : h ≠ .HostTxReady) (run : Handles F x n h parent y c) :
    scalar.TransitionState.dispatch_selected false false x n h parent (alloc.vec.Vec.new _) none = ok (.Ok (), y, c, none) := by
  cases F with
  | false => exact run
  | true =>
    have run := Into.common is run
    unfold shipped at run
    obtain ⟨⟨_, _, _, out⟩, run, eq⟩ := bound run
    cases same eq
    suffices out = none from this ▸ run
    cases h <;> simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok, ne_eq, not_true_eq_false] at run other
    case SwitchTxReady => exact switch_out _ run
    all_goals (obtain ⟨⟨_, _, _⟩, _, run⟩ := bound run; cases same run; rfl)

theorem arrival_run {out} (run : scalar.TransitionState.dispatch_selected false false x n .HostRemoteArrival parent blank none = ok (.Ok (), y, c, out)) :
    scalar.host.TransitionState.host_remote_arrival false false x n parent blank = ok (.Ok (), y, c) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  obtain ⟨⟨_, _, _⟩, call, run⟩ := bound run
  cases same run; exact call

theorem pacing_run {out} (run : scalar.TransitionState.dispatch_selected false false x n .HostPacingTimer parent blank none = ok (.Ok (), y, c, out)) :
    scalar.host.TransitionState.dispatch_host_pacing_timer false false x n parent blank = ok (.Ok (), y, c) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  obtain ⟨⟨_, _, _⟩, call, run⟩ := bound run
  cases same run; exact call

theorem timeout_run {out} (run : scalar.TransitionState.dispatch_selected false false x n .HostRetransmissionTimeout parent blank none = ok (.Ok (), y, c, out)) :
    scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false false x n parent blank = ok (.Ok (), y, c) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  obtain ⟨⟨_, _, _⟩, call, run⟩ := bound run
  cases same run; exact call

theorem ready_run {out} (run : scalar.TransitionState.dispatch_selected false false x n .HostTxReady parent blank none = ok (.Ok (), y, c, out)) :
    HostArm.step false false x n parent blank = ok (.Ok (), y, c) := by
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
  unfold HostArm.step
  change scalar.host.TransitionState.host_tx_ready false false x n parent blank none = _ at run
  rw [run, bind_ok]; rfl

/-- A call for an arrival or a pacing timer in a run with Swift reads the packet of its event first. -/
theorem Handles.reads {F h} (inv : StoreInv payloadOf x.packets) (host : n.kind = .Host) (due : parent.kind = .RemoteArrival ∧ h = .HostRemoteArrival ∨ parent.kind = .PacingTimer ∧ h = .HostPacingTimer)
    (run : Handles F x n h parent y c) : ∃ e, packets x parent.payload.val = some e := by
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
      unfold scalar.host.TransitionState.dispatch_host_pacing_timer scalar.host.TransitionState.host_pacing_timer_selective at run
      split at run <;>
      · rw [pacing_eq] at run
        obtain ⟨r, read, run⟩ := bound run
        rcases ok' read with ⟨_, rfl⟩ | h
        · cases same run
        · exact h
  | true =>
    have run : scalar.TransitionState.dispatch_swift_selected x n h parent (alloc.vec.Vec.new _) = ok (.Ok (), y, c) := run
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

/-- What the four kinds of arrivals below share: both tables have the packet, with the same header, and no path choice is open. -/
structure Arrived (n : Node) (g l : State) (parent : event.Event) (e f : Entry) : Prop where
  twin : Twin n (arrival parent.payload) (g, l) g l
  store : StoreInv payloadOf g.packets
  lstore : StoreInv payloadOf l.packets
  whole : g.local_node = none
  host : n.kind = .Host
  due : parent.kind = .RemoteArrival
  off : g.spray = none
  serial : packets g parent.payload.val = some e
  local' : packets l parent.payload.val = some f
  alike : e.descriptor = f.descriptor
  key : f.descriptor.id.val = parent.payload.val
  out : parent.payload.val ∉ waiting l

variable {e f : Entry}

theorem Arrived.bare (S : Arrived n g l parent e f) : arrival parent.payload f.descriptor.id.val ∧ f.descriptor.id.val ∉ waiting l ∧ picked g.spray f.descriptor.id.val = none :=
  ⟨by rw [S.key]; rfl, by rw [S.key]; exact S.out, by rw [S.off]; rfl⟩

/-- Data of Swift: the receiver takes it and sends an acknowledgment. -/
theorem Arrived.data {header} (S : Arrived n g l parent e f) (is : f.descriptor.kind = .SwiftData header) (idle : F = false → Without n g)
    (serial : Handles true g n .HostRemoteArrival parent g' c) (local' : Handles F l n .HostRemoteArrival parent l' c') : c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  have one := Into.swift_data enters S.host S.due S.store S.serial (S.alike ▸ is) serial.driven
  rw [S.alike] at one
  cases F with
  | false => exact absurd one (no_data S.whole S.store (idle rfl))
  | true => exact (swift_data_agree S.twin S.host S.bare.1 S.bare.2.1 S.bare.2.2 rfl _ _ one (Into.swift_data enters S.host S.due S.lstore S.local' is local'.driven) _ _ rfl rfl).symm

/-- An acknowledgment of Swift: the sender takes it. -/
theorem Arrived.says {said header} (S : Arrived n g l parent e f) (is : Into.SwiftSays f.descriptor.kind said header) (idle : F = false → Without n g)
    (serial : Handles true g n .HostRemoteArrival parent g' c) (local' : Handles F l n .HostRemoteArrival parent l' c') : c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  have one := Into.swift_feedback enters S.host S.due S.store S.serial (S.alike ▸ is) serial.driven
  rw [S.alike] at one
  cases F with
  | false => exact absurd one (no_feedback S.whole S.store (idle rfl))
  | true => exact (swift_feedback_agree S.twin S.host S.bare.1 S.bare.2.1 S.bare.2.2 rfl _ _ one (Into.swift_feedback enters S.host S.due S.lstore S.local' is local'.driven) _ _ rfl rfl).symm

/-- A pause or resume frame: after a resume, the senders of Swift that waited go on. -/
theorem Arrived.pause {header} (S : Arrived n g l parent e f) (is : f.descriptor.kind = .Pfc header) (form : F = swifted l)
    (usual : Agree (Step fun _ _ x y => Alongside n (arrival parent.payload) (g, l) x y) (scalar.host.TransitionState.host_remote_arrival false false g n parent (alloc.vec.Vec.new _))
      (scalar.host.TransitionState.host_remote_arrival false false l n parent (alloc.vec.Vec.new _)))
    (serial : Handles true g n .HostRemoteArrival parent g' c) (local' : Handles F l n .HostRemoteArrival parent l' c') : c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  obtain ⟨was, x₁, c₁, before, one, one'⟩ := Into.swift_pause enters S.host S.due S.store S.serial (S.alike ▸ is) serial.driven
  cases F with
  | true =>
    obtain ⟨was', y₁, c₂, before', two, two'⟩ := Into.swift_pause enters S.host S.due S.lstore S.local' is local'.driven
    have e : was = was' := class_paused_agree S.twin _ _ before before' _ _ rfl rfl
    subst e
    obtain ⟨T₁, eq⟩ := usual _ _ one two _ _ rfl rfl
    replace eq : c₁ = c₂ := eq
    subst eq
    cases was with
    | false => obtain ⟨rfl, rfl⟩ := one'; obtain ⟨rfl, rfl⟩ := two'; exact ⟨rfl, T₁⟩
    | true =>
    obtain ⟨now, after, one'⟩ := one'
    obtain ⟨now', after', two'⟩ := two'
    have e : now = now' := class_paused_agree T₁ _ _ after after' _ _ rfl rfl
    subst e
    cases now with
    | true => obtain ⟨rfl, rfl⟩ := one'; obtain ⟨rfl, rfl⟩ := two'; exact ⟨rfl, T₁⟩
    | false => exact (resume_pfc_agree T₁ S.host _ _ one' two' _ _ rfl rfl).symm
  | false =>
    obtain ⟨T₁, eq⟩ := usual _ _ one (arrival_run local') _ _ rfl rfl
    replace eq : c₁ = c' := eq
    subst eq
    suffices g' = x₁ ∧ c = c₁ by obtain ⟨rfl, rfl⟩ := this; exact ⟨rfl, T₁⟩
    cases was with
    | false => exact one'
    | true =>
    obtain ⟨now, _, one'⟩ := one'
    cases now with
    | true => exact one'
    | false => exact pfc_none T₁.whole (T₁.unpaired S.host form.symm) one'

/-- A credit that returns: the senders of Swift that waited for it go on. -/
theorem Arrived.credit {header} (S : Arrived n g l parent e f) (is : f.descriptor.kind = .CreditReturn header) (form : F = swifted l)
    (usual : Agree (Step fun _ _ x y => Alongside n (arrival parent.payload) (g, l) x y) (scalar.host.TransitionState.host_remote_arrival false false g n parent (alloc.vec.Vec.new _))
      (scalar.host.TransitionState.host_remote_arrival false false l n parent (alloc.vec.Vec.new _)))
    (serial : Handles true g n .HostRemoteArrival parent g' c) (local' : Handles F l n .HostRemoteArrival parent l' c') : c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  obtain ⟨x₁, c₁, one, one'⟩ := Into.swift_credit enters S.host S.due S.store S.serial (S.alike ▸ is) serial.driven
  cases F with
  | true =>
    obtain ⟨y₁, c₂, two, two'⟩ := Into.swift_credit enters S.host S.due S.lstore S.local' is local'.driven
    obtain ⟨T₁, eq⟩ := usual _ _ one two _ _ rfl rfl
    replace eq : c₁ = c₂ := eq
    subst eq
    exact (resume_credit_agree T₁ S.host _ _ one' two' _ _ rfl rfl).symm
  | false =>
    obtain ⟨T₁, eq⟩ := usual _ _ one (arrival_run local') _ _ rfl rfl
    replace eq : c₁ = c' := eq
    subst eq
    obtain ⟨rfl, rfl⟩ := credit_none T₁.whole (T₁.unpaired S.host form.symm) one'
    exact ⟨rfl, T₁⟩

/-- **A packet arrives at a host in a run with Swift.** `F` is what the worker passes. `idle`: a host whose worker has no store for Swift has no
    sender and no receiver of it. -/
theorem swift_arrival_same (P : Part n g l) (host : n.kind = .Host) (due : parent.kind = .RemoteArrival) (off : g.spray = none) (form : F = swifted l)
    (idle : F = false → Without n g) (which : Chosen n g) (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0)
    (out : parent.payload.val ∉ waiting l) (serial : Handles true g n .HostRemoteArrival parent g' c) (local' : Handles F l n .HostRemoteArrival parent l' c') :
    c = c' ∧ Twin n (arrival parent.payload) (g, l) g' l' := by
  have T := P.twin (arrival parent.payload) fun _ h => h ▸ fresh
  have on : false = g.spray.isSome := by rw [off]; rfl
  have plain : Plain g l parent.payload := fun _ _ _ => by rw [off]; rfl
  obtain ⟨y, here⟩ := Handles.reads P.lstore host (.inl ⟨due, rfl⟩) local'
  obtain ⟨⟨x, hereG, alike⟩, key⟩ := T.arrived rfl here
  have S : Arrived n g l parent x y := ⟨T, P.store, P.lstore, P.whole, host, due, off, hereG, here, alike, congrArg (·.val) key, out⟩
  have usual := @remote_arrival_agree n _ (g, l) g l false parent (alloc.vec.Vec.new _) T host rfl out which on plain nofun
  by_cases foreign : Foreign y.descriptor.kind
  · have one := Handles.common (h := .HostRemoteArrival) (.arrival due ⟨P.store, x, hereG, alike ▸ foreign⟩) nofun serial
    have two := Handles.common (h := .HostRemoteArrival) (.arrival due ⟨P.lstore, y, here, foreign⟩) nofun local'
    exact (usual _ _ (arrival_run one) (arrival_run two) _ _ rfl rfl).symm
  cases kind : y.descriptor.kind <;> rw [kind] at foreign <;> first
    | exact absurd trivial foreign
    | exact S.data kind idle serial local'
    | exact S.pause kind form usual serial local'
    | exact S.credit kind form usual serial local'
    | exact S.says (said := .Ack) (by rw [kind]; exact rfl) idle serial local'
    | exact S.says (said := .Nack) (by rw [kind]; exact rfl) idle serial local'
    | exact S.says (said := .ResourceNack) (by rw [kind]; exact rfl) idle serial local'

/-- The packet of a timer of Swift. It stays with its host. -/
def timed : image.PacketKind → Bool
  | .SwiftPacingTimer | .SwiftDrainTimer => true
  | _ => false

theorem unclocked_iff {k : image.PacketKind} : Unclocked k ↔ timed k = false := by cases k <;> simp [Unclocked, timed]

/-- The packet of a pacing timer, if it is not a token of a queue pair or of Swift. -/
def Brings (g : State) (id : event.PayloadId) (p : Nat) : Prop := Carried g id p ∧ ∀ x, packets g p = some x → timed x.descriptor.kind = false

/-- **A pacing timer expires at a host in a run with Swift.** -/
theorem swift_pacing_same (P : Part n g l) (host : n.kind = .Host) (due : parent.kind = .PacingTimer) (off : g.spray = none) (idle : F = false → Without n g) (which : Chosen n g)
    (fresh : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting l)
    (serial : Handles true g n .HostPacingTimer parent g' c) (local' : Handles F l n .HostPacingTimer parent l' c') :
    c = c' ∧ Twin n (starting (Brings g parent.payload)) (g, l) g' l' := by
  have T := P.twin (starting (Brings g parent.payload)) fun _ h => h.1.1 ▸ fresh
  have on : false = g.spray.isSome := by rw [off]; rfl
  obtain ⟨y, here⟩ := Handles.reads P.lstore host (.inr ⟨due, rfl⟩) local'
  obtain ⟨x, hereG, C⟩ := (P.held parent.payload.val).copy y here
  have alike := (C.exact (fresh y here)).1
  cases kind : timed y.descriptor.kind with
  | false =>
    have kindG : timed x.descriptor.kind = false := alike ▸ kind
    have one := Handles.common (h := .HostPacingTimer) (.timer due ⟨P.store, x, hereG, unclocked_iff.mpr kindG⟩) nofun serial
    have two := Handles.common (h := .HostPacingTimer) (.timer due ⟨P.lstore, y, here, unclocked_iff.mpr kind⟩) nofun local'
    refine (pacing_agree T host which out on (fun x' h plain => ?_) _ _ (pacing_run one) (pacing_run two) _ _ rfl rfl).symm
    have own : Brings g parent.payload parent.payload.val := ⟨⟨rfl, x', h, plain⟩, fun x' h => by cases h.symm.trans hereG; exact kindG⟩
    exact ⟨own, own, by rw [off]; rfl⟩
  | true =>
  cases is : y.descriptor.kind <;> rw [is] at kind <;> cases kind
  · have one := Into.swift_pacing enters host due P.store hereG (alike ▸ is) serial.driven
    rw [alike] at one
    cases F with
    | false => exact absurd one (no_tick P.whole (idle rfl))
    | true => exact (pair_timer_agree T host _ _ one (Into.swift_pacing enters host due P.lstore here is local'.driven) _ _ rfl rfl).symm
  · have one := Into.swift_drain enters host due P.store hereG (alike ▸ is) serial.driven
    rw [alike] at one
    cases F with
    | false => exact absurd one (no_drain P.whole (idle rfl))
    | true => exact (drain_timer_agree T _ _ one (Into.swift_drain enters host due P.lstore here is local'.driven) _ _ rfl rfl).symm

/-- **A retransmission timer expires at a host in a run with Swift.** `known`: the worker has the token of a queue pair, also of Swift, if the serial
    engine has it. -/
theorem swift_timeout_same (P : Part n g l) (host : n.kind = .Host) (due : parent.kind = .RetransmissionTimeout) (idle : F = false → Without n g) (which : Chosen n g)
    (known : Tokened parent.payload g l) (known' : ∀ x, packets g parent.payload.val = some x → x.descriptor.kind = .SwiftPacingTimer → packets l parent.payload.val ≠ none)
    (serial : Handles true g n .HostRetransmissionTimeout parent g' c) (local' : Handles F l n .HostRetransmissionTimeout parent l' c') :
    c = c' ∧ Twin n nothing (g, l) g' l' := by
  have T := P.twin nothing fun _ h => h.elim
  have same' : ∀ y, packets l parent.payload.val = some y → ∃ x, packets g parent.payload.val = some x ∧ y.descriptor.kind = x.descriptor.kind := fun y here => by
    obtain ⟨x, h, C⟩ := (P.held parent.payload.val).copy y here
    obtain ⟨_, eq, _⟩ := C.near
    exact ⟨x, h, by rw [eq]⟩
  by_cases token : ∃ x, packets g parent.payload.val = some x ∧ x.descriptor.kind = .SwiftPacingTimer
  · obtain ⟨x, hereG, is⟩ := token
    obtain ⟨y, here⟩ := Option.ne_none_iff_exists'.mp (known' x hereG is)
    obtain ⟨_, h, eq⟩ := same' y here
    cases hereG.symm.trans h
    have one := Into.swift_timeout enters host due P.store hereG is serial.driven
    cases F with
    | false => exact absurd one (no_timeout P.whole (idle rfl))
    | true => exact (swift_timeout_agree T _ _ one (Into.swift_timeout enters host due P.lstore here (eq.trans is) local'.driven) _ _ rfl rfl).symm
  · have one := Handles.common (h := .HostRetransmissionTimeout) (.timeout due P.store fun x h is => token ⟨x, h, is⟩) nofun serial
    have two := Handles.common (h := .HostRetransmissionTimeout) (.timeout due P.lstore fun y h is => have ⟨x, h', eq⟩ := same' y h; token ⟨x, h', eq.symm.trans is⟩) nofun local'
    exact host_timeout_same P host which known (timeout_run one) (timeout_run two)

theorem Handles.starts (host : n.kind = .Host) (due : parent.kind = .TxReady) (run : Handles true x n .HostTxReady parent y c) : Started x n parent y c :=
  Into.swift_ready enters host due run.driven

/-- **The transmitter of a host is due in a run with Swift.** If the worker uses the dispatcher of Swift, then both engines write the departure time into the
    packet that leaves. It waited at the host when the call began, and both tables still have it with the same header. If not, then `plain` says that
    the packet is not one of Swift. -/
theorem swift_ready_same (P : Part n g l) (host : n.kind = .Host) (due : parent.kind = .TxReady) (once : (waiting l).Nodup) (ready : Ready n nothing (g, l))
    (plain : F = false → ∀ q, Leaves c q → ∀ x, packets g q = some x → dated x.descriptor.kind = false)
    (serial : Handles true g n .HostTxReady parent g' c) (local' : Handles F l n .HostTxReady parent l' c') :
    c = c' ∧ Twin n (.sends c) (g, l) g' l' ∧ ∀ q, Leaves c q → q ∈ waiting l ∧ ∃ x y, packets g' q = some x ∧ packets l' q = some y ∧ y.descriptor = x.descriptor := by
  cases F with
  | true => exact swift_start_same P host once ready (serial.starts host due) (local'.starts host due)
  | false =>
    obtain ⟨eq, T, leaves⟩ := plain_start_same P host once ready (plain rfl) (serial.starts host due) (ready_run local')
    exact ⟨eq, T.may_stamp _ fun _ h => h.elim, leaves⟩

/-! ## The other workers -/

variable {m : Node} {k k' : State}

/-- **An arrival at another host keeps the part of `n`** in a run with Swift. -/
theorem swift_arrival_elsewhere (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (away : ∀ y, packets l parent.payload.val = some y → y.resident.transmitters ≠ 0) (host : m.kind = .Host) (due : parent.kind = .RemoteArrival) (off : g.spray = none)
    (form : F = swifted k) (idle : F = false → Without m g) (which : Chosen m g) (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0)
    (out : parent.payload.val ∉ waiting k) (serial : Handles true g m .HostRemoteArrival parent g' c) (local' : Handles F k m .HostRemoteArrival parent k' c') : Part n g' l :=
  (swift_arrival_same Q host due off form idle which fresh out serial local').2.keeps P apart share (fun _ h => h ▸ away) fun _ h => h.elim

/-- **A pacing timer at another host keeps the part of `n`** in a run with Swift. -/
theorem swift_pacing_elsewhere (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (absent : Brings g parent.payload parent.payload.val → packets l parent.payload.val = none) (host : m.kind = .Host) (due : parent.kind = .PacingTimer) (off : g.spray = none)
    (idle : F = false → Without m g) (which : Chosen m g) (fresh : ∀ y, packets k parent.payload.val = some y → y.resident.transmitters = 0) (out : parent.payload.val ∉ waiting k)
    (serial : Handles true g m .HostPacingTimer parent g' c) (local' : Handles F k m .HostPacingTimer parent k' c') : Part n g' l := by
  have gone : ∀ p, Brings g parent.payload p → packets l p = none := fun p h => by have eq := h.1.1; subst eq; exact absent h
  exact (swift_pacing_same Q host due off idle which fresh out serial local').2.keeps P apart share (fun p h y at' => nomatch (gone p h).symm.trans at') gone

/-- **A timeout at another host keeps the part of `n`** in a run with Swift. -/
theorem swift_timeout_elsewhere (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (host : m.kind = .Host) (due : parent.kind = .RetransmissionTimeout) (idle : F = false → Without m g) (which : Chosen m g) (known : Tokened parent.payload g k)
    (known' : ∀ x, packets g parent.payload.val = some x → x.descriptor.kind = .SwiftPacingTimer → packets k parent.payload.val ≠ none)
    (serial : Handles true g m .HostRetransmissionTimeout parent g' c) (local' : Handles F k m .HostRetransmissionTimeout parent k' c') : Part n g' l :=
  (swift_timeout_same Q host due idle which known known' serial local').2.keeps P apart share (fun _ h => h.elim) fun _ h => h.elim

/-- **A start at another host keeps the part of `n`** in a run with Swift. `alone`: only the worker of its host has the packet that leaves. -/
theorem swift_ready_elsewhere (P : Part n g l) (Q : Part m g k) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p))
    (alone : ∀ q, Leaves c q → packets l q = none) (host : m.kind = .Host) (due : parent.kind = .TxReady) (once : (waiting k).Nodup) (ready : Ready m nothing (g, k))
    (plain : F = false → ∀ q, Leaves c q → ∀ x, packets g q = some x → dated x.descriptor.kind = false)
    (serial : Handles true g m .HostTxReady parent g' c) (local' : Handles F k m .HostTxReady parent k' c') : Part n g' l :=
  (swift_ready_same Q host due once ready plain serial local').2.1.keeps P apart share (fun _ h => h.elim) (fun _ h => h.elim) alone

end LocalProof
