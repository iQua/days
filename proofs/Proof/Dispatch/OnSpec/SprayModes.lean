import Proof.Dispatch.OnSpec.SprayFeedbackRun

/-! # Spraying in a run of the shipped driver, in each mode and with PLB

`nextChoice` is the selection of the specification for a flow: `PlbSpec.labelOf` for a flow with PLB, and for each other flow one case for each mode,
`selectRandom`, `selectPermute`, `selectEcmp` and `selectFeedback` ([SprayStep.lean](SprayStep.lean)). `spraying_on_spec` is the theorem about a run of an
accepted image: each call of the run changes the sprayer only by steps of the specification, each choice of the run is one of the specification, and the path
of a packet is the one that the specification gives to its choice. The packets that each call draws for, and their order, come from the record of the call
([SprayOrder.lean](SprayOrder.lean)). [SprayLog.lean](SprayLog.lean) has what one call does. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open SprayProof SpraySpec
open Model Completion SwitchArm Assembly Start
open HostArm (decodes sprays pathsOf)
open StoreProof (StoreInv store_get store_insert store_insert_room)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {T : Nat} {x y : scalar.TransitionState}

variable {HeapT M A Y : Type} {c : Containers HeapT M A} {d : Driver A Rust Y}

/-! ## The paths -/

variable {r : Setting HeapT M A Y}

/-- **The path that the engine decodes for a stored packet is the path of the run, and it is the path in its direction for the choice that the sprayer
    holds for the packet.** -/
theorem held_path (on : r.SPRAY = true) (woven : Woven r.net plan) (has : r.net.spray = some plan) {z : Rust} {t : MachineState Rows}
    (sync : Synced r.image r.shape z t) {packet : image.PacketDescriptor} {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : SwitchArm.packets z packet.id.val = some e) (alike : Alike e.descriptor packet) {way : spray.DecodedPath}
    (run : decodes true z packet = ok (some way)) {value : U32} (drawn : drawnFor z packet.id = some value) :
    ∃ g, entryOf plan packet.flow = some g ∧ (plan.config.mode ≠ .Adaptive → pathsOf r.values.chosen packet.id = some way) ∧ Routes r.net plan g value (HostArm.forward packet.kind) way := by
  have still := (during_of_sync sync).still
  obtain ⟨g, entry, routes⟩ := held_routes woven has still run drawn
  exact ⟨g, entry, fun off => fixed_path on (ordinary_mode has off) sync stored alike run, routes⟩

/-- **An injected packet has the path of its choice**, in each mode. The packet gets its choice at an injection from `z` to `w`. In the later
    state `y` it is stored and has the same choice. Then the run has a path for it, the one of the choice. -/
theorem drawn_path (on : r.SPRAY = true) (woven : Woven r.net plan) (has : r.net.spray = some plan) {now : Nat} {z w : scalar.TransitionState}
    (table : SprayTable r.net plan T z) {packet : image.PacketDescriptor} {f f' : spray.SprayFlowState} {value : U32}
    (draw : Draw r.net plan now z w packet.flow packet.id f f' value) {y : Rust} {t : MachineState Rows}
    (sync : Synced r.image r.shape y t) {e : StoreSpec.Entry image.PacketDescriptor} (stored : SwitchArm.packets y packet.id.val = some e)
    (alike : Alike e.descriptor packet) (sprayed : sprays r.net packet = true) (kept : drawnFor y packet.id = some value) :
    ∃ way, (plan.config.mode ≠ .Adaptive → pathsOf r.values.chosen packet.id = some way) ∧ Routes r.net plan f value (HostArm.forward packet.kind) way := by
  have eq : ∀ g, entryOf plan packet.flow = some g → aim f = aim g := fun g entry => by
    obtain ⟨f₀, here, eq⟩ := table.entry has entry
    cases here.symm.trans draw.was
    exact eq
  obtain ⟨g, way, entry, path, routes⟩ := path_of_choice on woven has sync stored alike sprayed kept fun g m entry count plain mode => by
    obtain ⟨data, plan', g', has', entry', routed⟩ := sprays_iff.mp sprayed
    cases has.symm.trans has'
    cases entry.symm.trans entry'
    have noLabel := (plain_aimed (eq g entry)).mpr plain
    rcases or_assoc.mpr mode with mode | active
    swap
    · have spec := draw.spec
      simp only [nextChoice, noLabel, active, Option.some.injEq, Prod.mk.injEq] at spec
      rw [← spec.1]
      exact woven.charted.some_way (List.mem_of_getElem? entry) routed count
    obtain ⟨n, count', less⟩ := draw.names noLabel mode
    have there := ways_counted woven.joined.wired (woven.charted.slots g (List.mem_of_getElem? entry) routed) count
    have : pathCount plan f = pathCount plan g := by
      obtain ⟨_, _, src, dst⟩ := aim_fields (eq g entry)
      unfold pathCount; rw [src, dst]
    rw [this, there] at count'
    cases count'; exact less
  exact ⟨way, path, routes.aimed (eq g entry)⟩

/-- **Each call of a run draws in the order of its record** (`InOrder`). -/
theorem run_in_order {HPCC SPRAY SWIFT TRIM : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM) (woven : Woven r.net plan)
    (has : r.net.spray = some plan) {body : Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)} (run : Execution c d r.image body r.shape q before x y last final log frames after)
    {i : Nat} {visit : Visit HeapT M Rust} (at' : log[i]? = some visit) {z : Rust} (entry : StartsAt d x log i z) :
    ∃ frame, frames[i]? = some frame ∧ (frame.parent.payload = visit.parent.payload.val ∧ frame.parent.kind = EventProof.kind visit.parent.kind) ∧
      InOrder r.net plan z visit.shown frame.parent frame.result.observedPackets := by
  have view := congrArg (·[i]?) run.batches
  simp only [List.getElem?_map, at', Option.map_some] at view
  obtain ⟨frame, there, eq⟩ := Option.map_eq_some_iff.mp view.symm
  have parent : frame.parent = project c.marks visit.parent := congrArg Prod.fst eq
  refine ⟨frame, there, by rw [parent]; exact ⟨rfl, rfl⟩, ?_⟩
  obtain ⟨z', w, s, first, next, sync, _, _, drew⟩ := run.told i frame there
  have still := (during_of_sync sync).still
  obtain ⟨u, _, _, at'', take⟩ := next
  cases at'.symm.trans at''
  rw [ops] at take
  exact (drew_in_order woven has still.choosing still.image (still.sprays.trans (by rw [has]; rfl)) drew).of (starts_same ops first entry)
    (taken_still take).2.symm

/-- **Spraying is on its specification in a whole run, in each mode and with PLB.** The image is an accepted one, `new` made the first state from it,
    and each pending event of the start is one of the image (`starts`). Values can be blocked at the start, as in a checkpoint.

    * Each call of the run changes the sprayer only by steps of the specification at the time of its event (`SprayCall`). An injection takes the
      value of `nextChoice`, which has one case for PLB and one for each mode. An acknowledgment event of the packet of the event is a PLB step of its flow
      (`PlbSpec.computePlb`), and a congestion note of the packet of the event is `onMarkedFeedback` in the mode `Feedback` and nothing in the
      others. A copy goes to the reply that the call makes, and it starts at rank zero in Adaptive and otherwise copies the data packet (`CopyFor`). A call that lets a
      sprayed packet without a choice enter at its source injects this packet. The draws of the call are those for the data packets that the model records as
      sent for the first time, one for each and in the order of the record (`SprayCall.order`). In the mode `Feedback` this fixes the number and the order of
      the draws, and not that each packet has the value of its own place. A flow with PLB counts no ordinal, and its packets of one call have the same label. If the packet of the event arrives at a host and tells of congestion that the
      host acts on (`ActsOn`), the call makes the congestion note. If a data packet arrives and its receiver replies (`Replies`), the reply has the choice of the
      data packet after the call. Each other choice stays as it is until its packet is no longer stored.
    * Let the sprayer hold a choice for the packet `p` after the call `i`. Then `ChoiceOf` traces it back: the image has it, or the specification
      drew it for the packet, or the packet is a reply and has the choice of the packet that it answers, which is traced back in the same way.
    * If the engine decodes a path for the stored packet in this state, it agrees with the full path of the run outside Adaptive, and it is the one of
      the choice (`Routes`). In the modes `Ecmp`, `Feedback` and `Static` each stored packet of a sprayed flow has such a path. In `Static` only the flows with PLB
      are sprayed. -/
theorem spraying_on_spec (on : r.SPRAY = true) {HPCC SWIFT TRIM : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true SWIFT TRIM)
    (plain : TRIM = false → ∀ h ∈ r.net.host_states.val, (HostArm.scores h.tcp_receivers).isSome = false)
    (woven : Woven r.net plan) (has : r.net.spray = some plan) (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    (valid : plan.config.mode = .Feedback → spray.config_valid plan.config = ok true)
    (checked : plan.config.mode = .Adaptive → AdaptiveProof.Initial.Passed r.net plan ∧ HPCC = false)
    {body : Body Rows} {mode : scalar.ObservationMode} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}
    (starts : ∀ b ∈ before.pending, ∃ e ∈ r.net.initial_events.val, b.key.timeNs = e.key.time_ns.val)
    (made : scalar.TransitionState.new r.net mode = ok (.Ok x)) (run : Execution c d r.image body r.shape q before x y last final log frames after) :
    ∀ i visit, log[i]? = some visit → (∃ z node handler frame, frames[i]? = some frame ∧ StartsAt d x log i z ∧ SprayCall SWIFT d r.net plan z visit node handler frame) ∧
      ∀ p value, drawnFor visit.shown p = some value → ChoiceOf d r.net plan x log (i + 1) p value ∧
        ∀ (z : Rust) (t : MachineState Rows) (packet : image.PacketDescriptor) (e : StoreSpec.Entry image.PacketDescriptor),
          Synced r.image r.shape z t → z.spray = visit.shown.spray → packet.id = p → SwitchArm.packets z p.val = some e →
          Alike e.descriptor packet →
          (∀ way, decodes true z packet = ok (some way) →
            ∃ g, entryOf plan packet.flow = some g ∧ (plan.config.mode ≠ .Adaptive → pathsOf r.values.chosen p = some way) ∧ Routes r.net plan g value (HostArm.forward packet.kind) way) ∧
          (plan.config.mode = .Ecmp ∨ plan.config.mode = .Feedback ∨ plan.config.mode = .Static → sprays r.net packet = true →
            ∃ g way, entryOf plan packet.flow = some g ∧ pathsOf r.values.chosen p = some way ∧ Routes r.net plan g value (HostArm.forward packet.kind) way) := by
  obtain ⟨first, least, _⟩ := woven.flows
  have early : ∀ b ∈ before.pending, cutTime first ≤ b.key.timeNs := fun b mem => by
    obtain ⟨e, inE, is⟩ := starts b mem
    rw [is]
    exact cutTime_least least e (by rwa [slice_val])
  have calls := calls_stepped ops woven has checked run.calls (LiveLog.of_run run (Into.takes ops) plain)
    (RowsFit.start has made) (spray_start woven has valid few made least) (times_from run early) (times_sorted run)
  have calls : ∀ i visit, log[i]? = some visit → ∃ z node handler frame, frames[i]? = some frame ∧ StartsAt d x log i z ∧
      SprayCall SWIFT d r.net plan z visit node handler frame := by
    intro i visit at'
    obtain ⟨z, node, handler, entry, call⟩ := calls i visit at'
    obtain ⟨frame, there, event, order⟩ := run_in_order ops woven has run at' entry
    exact ⟨z, node, handler, frame, there, entry, call frame event order⟩
  have traced := choices_traced (plan := plan) ops has (fun p value => first_held has few made) fun i visit at' =>
    have ⟨z, node, handler, frame, _, rest⟩ := calls i visit at'
    ⟨z, node, handler, frame, rest⟩
  intro i visit at'
  obtain ⟨z, node, handler, frame, there, entry, call⟩ := calls i visit at'
  refine ⟨⟨z, node, handler, frame, there, entry, call⟩, fun p value drawn => ⟨traced i visit at' p value (drawn_held drawn), ?_⟩⟩
  rintro z t packet e sync sprayer rfl stored alike
  have drawn : drawnFor z packet.id = some value := by unfold drawnFor at drawn ⊢; rw [sprayer]; exact drawn
  refine ⟨fun way decoded => held_path on woven has sync stored alike decoded drawn, ?_⟩
  intro mode sprayed
  have off : plan.config.mode ≠ .Adaptive := by rcases mode with m | m | m <;> rw [m] <;> nofun
  obtain ⟨g, way, entry, path, routes⟩ := path_of_choice on woven has sync stored alike sprayed drawn
    fun _ _ _ _ _ other => by rcases mode with mode | mode | mode <;> rw [mode] at other <;> rcases other with h | h | h <;> cases h
  exact ⟨g, way, entry, path off, routes⟩

/-! ## Two facts of the run that complete the statement -/

/-- **A packet whose arrival at its source is pending has no choice yet.** So `SprayCall.enters` speaks of each sprayed packet that enters. -/
theorem entering_unchosen {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {b : Event} (pending : b ∈ s.pending)
    (arrives : b.kind = .packetArrival) {p : event.PayloadId} (is : b.payload = p.val) : choiceNow x p = none := by
  have stage := during_of_sync sync
  by_contra held
  obtain ⟨value, held⟩ := Option.ne_none_iff_exists'.mp held
  exact (stage.noted p.val ⟨p, rfl, by rw [choiceNow_drawn held]; nofun⟩).2 b pending (.inr arrives) is

/-- **A packet number that the run has not given out has no choice.** So no call of a run can draw a choice for a packet that no call has made, and leave it
    with this choice. -/
theorem unissued_unchosen {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {p : event.PayloadId}
    (new : ¬ Below r.image r.facts.counter s p.val) : choiceNow x p = none := by
  have stage := during_of_sync sync
  by_contra held
  obtain ⟨value, held⟩ := Option.ne_none_iff_exists'.mp held
  exact new (stage.noted p.val ⟨p, rfl, by rw [choiceNow_drawn held]; nofun⟩).1

/-- **A sprayed data packet that waits in a queue has a choice**, also a segment that a timer or an acknowledgement released. `ChoiceOf` says
    where the choice comes from. -/
theorem waiting_chosen (on : r.SPRAY = true) {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s) {m : NodeDescriptor}
    (mem : m ∈ r.image.nodes) {e : StoreSpec.Entry image.PacketDescriptor} (waits : e.descriptor.id.val ∈ (s.localState m).serviceQueue)
    (stored : SwitchArm.packets x e.descriptor.id.val = some e) (sprayed : sprays x.image e.descriptor = true)
    (required : ordinaryReply x.image e.descriptor = false) :
    drawnFor x e.descriptor.id ≠ none := by
  have stage := during_of_sync sync
  have still := stage.still
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, waited⟩ := stage.here
  obtain ⟨w, _, now, _, _⟩ := waited m mem _ waits
  intro none'
  change chosenPath r.SPRAY x _ = some w at now
  rw [on, chosenPath, stored, Option.bind_some] at now
  cases run : (decodes true x e.descriptor).match with
  | ok o =>
    cases o with
    | none => simp [run, sprayed, required] at now
    | some path => exact undrawn still.choosing none' (show decodes true x e.descriptor = ok (some path) by
        cases d : decodes true x e.descriptor <;> simp_all)
  | _ => simp [run] at now

end DispatchProof.OnSpec
