import Proof.Dispatch.Production
import Proof.Dispatch.OnSpec.SprayDraw
import Proof.Dispatch.OnSpec.SprayPrefix

/-! # The calls of a sprayed run

`SprayCall` says what one call of the dispatcher does to the sprayer, and `calls_stepped` proves it for each call of a driver that starts with a good
table. `ChoiceOf` traces a choice through switch decisions to its draw, reply or image. `held_routes` and `path_exists` say which links the engine
decodes for a packet with a choice. None of this reads the run of the model. [SprayModes.lean](SprayModes.lean) puts both together. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open SprayProof SpraySpec
open Model Completion SwitchArm Start
open HostArm (decodes sprays)
open StoreProof (StoreInv)

variable {im : image.SimulationImage} {plan : spray.SprayImage} {T : Nat} {x y : scalar.TransitionState}
variable {HeapT M A Y : Type} {c : Containers HeapT M A} {d : Driver A Rust Y}

/-- An event that enters at its source is a `PacketArrival`, and one that a link brings to a host is a `RemoteArrival`. -/
theorem target_kind {nodes : Slice image.NodeDescriptor} {a : Raw} {node : image.NodeDescriptor} {h : model.TransitionHandler}
    (run : scalar.dispatch_target nodes a = ok (.Ok (node, h))) :
    (h = .HostPacketArrival → a.kind = .PacketArrival) ∧ (h = .HostRemoteArrival → a.kind = .RemoteArrival) := by
  have eq := congrArg Prod.snd (dispatch_target run).2.2.2
  constructor <;> rintro rfl <;> revert eq <;> cases a.kind <;> intro eq <;> first | rfl | cases eq

/-- **One call of the dispatcher**, from the state `z`. `frame` is the model's record of this call. -/
structure SprayCall (SWIFT : Bool) (d : Driver A Rust Y) (im : image.SimulationImage) (plan : spray.SprayImage) (z : Rust) (visit : Visit HeapT M Rust)
    (node : image.NodeDescriptor) (handler : model.TransitionHandler) {S : StateFamily} (frame : Frame S) : Prop where
  /-- The record is one of this event. -/
  event : frame.parent.payload = visit.parent.payload.val ∧ frame.parent.kind = EventProof.kind visit.parent.kind
  /-- The LP and the handler of the event. -/
  target : scalar.dispatch_target d.nodes visit.parent = ok (.Ok (node, handler))
  ran : ∃ old, d.ops.dispatch_into z node handler visit.parent old = ok (.Ok (), visit.shown, visit.children)
  table : SprayTable im plan visit.parent.key.time_ns.val z
  /-- A switch may compare before admission. Everything afterwards is an
      ordinary step. The memory and all other choices survive until a drop
      or the installation of an answer with that exact packet number. -/
  steps : ∃ w, BeforeMoves plan z node handler visit.parent w ∧
    SpraySteps im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) w visit.shown ∧
    memories visit.shown = memories w ∧
    (∀ p value, choiceNow w p = some value → choiceNow visit.shown p = some value ∨
      ∃ u v, SpraySteps im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) w u ∧
        Rewrites (Permits z node visit.parent.payload) u v p ∧
        SpraySteps im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) v visit.shown) ∧
    ∀ p value, Held visit.shown p value → Held w p value ∨ DrawnBy im plan visit.parent.key.time_ns p value ∨
      ∃ reply, reply.id = p ∧ (Permits z node visit.parent.payload) reply value
  /-- **The call draws for the packets that it sends for the first time, for each once and in the order of the record**, and it draws for no other packet
      (`InOrder`). These are the data packets of the record without the packet that the event brings from a link or takes to one. -/
  order : InOrder im plan z visit.shown frame.parent frame.result.observedPackets
  /-- If a data packet of a sprayed flow enters at its source and has no choice yet, the call injects this packet, and the specification draws its choice. -/
  enters : handler = .HostPacketArrival → ∀ packet, z.packet visit.parent.payload = ok (.Ok packet) →
    HostArm.kindOf packet.kind = .data → sprays im packet = true → choiceNow z packet.id = none →
    Enters im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) packet z visit.shown
  /-- If a packet with a choice arrives at a host, the host acts on the congestion that the packet tells of (`ActsOn`), and the flow is sprayed, then the
      call notes this congestion for this flow on the path of this choice. -/
  hears : handler = .HostRemoteArrival → ∀ packet value, z.packet visit.parent.payload = ok (.Ok packet) → ActsOn z node packet → choiceNow z packet.id = some value →
    (∃ g, entryOf plan packet.flow = some g ∧ usesPaths g = true) →
    Hears im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) packet value z visit.shown
  /-- If a data packet with a choice arrives at a host and its receiver replies (`Replies`), then the call stores the reply, and after the call the reply has
      rank zero in Adaptive and the choice of the data packet otherwise. -/
  answers : handler = .HostRemoteArrival → ∀ packet value, z.packet visit.parent.payload = ok (.Ok packet) → Replies SWIFT z node visit.parent packet →
    choiceNow z packet.id = some value → Replied im plan visit.parent.key.time_ns (Permits z node visit.parent.payload) node packet (replyRank im value) z visit.shown

theorem calls_stepped {HPCC SWIFT TRIM : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC true SWIFT TRIM)
    (woven : Woven im plan) (has : im.spray = some plan)
    (checked : plan.config.mode = .Adaptive → AdaptiveProof.Initial.Passed im plan ∧ HPCC = false) {q last : Queue HeapT M} {x final : Rust} {y : Y} {old ts}
    {log : List (Visit HeapT M Rust)} (calls : Calls c d q x y old ts log last final) :
    LiveLog TRIM d x log → RowsFit plan x → ∀ {T : Nat}, SprayTable im plan T x → (∀ v ∈ log, T ≤ v.parent.key.time_ns.val) →
      log.Pairwise (fun v w => v.parent.key.time_ns.val ≤ w.parent.key.time_ns.val) →
      ∀ i visit, log[i]? = some visit → ∃ z node handler, StartsAt d x log i z ∧
        (∀ {S : StateFamily} (frame : Frame S), (frame.parent.payload = visit.parent.payload.val ∧ frame.parent.kind = EventProof.kind visit.parent.kind) →
          InOrder im plan z visit.shown frame.parent frame.result.observedPackets → SprayCall SWIFT d im plan z visit node handler frame) := by
  induction calls with
  | done => intro _ _ T _ _ _ i visit at'; simp at at'
  | @step q x y old timers a popped node h shown children y' next requests mid out rest last final _ _ target dispatch _ take _ _ _ ih =>
    intro live fits T table low sorted i visit at'
    obtain ⟨first, sorted⟩ := List.pairwise_cons.mp sorted
    have here := table.later (low _ List.mem_cons_self)
    have dispatch' := dispatch
    have take' := take
    rw [ops] at dispatch' take'
    obtain ⟨w, firstStep, moved⟩ := dispatch_prefix ops here fits has checked (live 0 _ _ rfl rfl).1 target dispatch
    obtain ⟨midTable, midFits⟩ := firstStep.table here has fits
    obtain ⟨net, same'⟩ := taken_still take'
    obtain ⟨_, steps, made⟩ := moved.stepped midTable woven has
    have rest := moved.still net same'
    obtain ⟨after, _, _⟩ := rest.stepped midTable woven has
    cases i with
    | zero =>
      obtain rfl := Option.some.inj at'
      refine ⟨x, node, h, rfl, fun {_} frame event order =>
        ⟨event, target, ⟨old, dispatch⟩, here,
          ⟨w, firstStep, steps, moved.memory, fun _ _ => moved.choice_stays midTable woven has, made⟩,
          order, ?_, ?_, ?_⟩⟩
      · rintro rfl packet there data sprayed none'
        exact (dispatch_injects ((target_kind target).1 rfl) there data dispatch').draws here woven has sprayed none'
      · rintro rfl packet value there heeds had sprayed
        exact (dispatch_hears (asks := Permits x node a.payload) trivial ((target_kind target).2 rfl) there heeds (here.reads_iff.mpr had)
          (fun off => (live 0 _ _ rfl rfl).2 off node) dispatch').hears here woven has sprayed
          ⟨packet, there, heeds.congested, had, rfl⟩
      · rintro rfl packet value there replies had
        have label : replyLabel x.image (choiceNow x packet.id) = some (replyRank im value) := by
          rw [here.net, had, replyLabel, replyRank]
          split <;> rfl
        exact (dispatch_copies (asks := Permits x node a.payload) trivial ((target_kind target).2 rfl) there replies
          (here.echo.mpr label) dispatch').replied here woven has
          fun reply answers number => ⟨packet, .inl ⟨there, replies.data, label, answers, number⟩⟩
    | succ i =>
      obtain ⟨z, node, handler, entry, call⟩ := ih (live.tail take) (midFits.kept rest.memory) after first sorted i visit at'
      refine ⟨z, node, handler, ?_, call⟩
      cases i with
      | zero => cases entry; exact ⟨_, timers, requests, rfl, take⟩
      | succ i => exact entry

/-- **Where the choice of a packet comes from**, for the choices that the sprayer holds after the first `n` calls of the log. A chain of copies ends
    at a draw, at a choice of the image or at a Falcon label supplied by the receiver of a labelled flow. -/
inductive ChoiceOf (d : Driver A Rust Y) (im : image.SimulationImage) (plan : spray.SprayImage) (x : Rust) (log : List (Visit HeapT M Rust)) :
    Nat → event.PayloadId → U32 → Prop
  | image {n p value} (mem : ⟨p, value⟩ ∈ plan.packet_choices.val) : ChoiceOf d im plan x log n p value
  | drawn {n j u p value} (before : j < n) (at' : log[j]? = some u) (drawn : DrawnBy im plan u.parent.key.time_ns p value) :
      ChoiceOf d im plan x log n p value
  | labelled {n j u z node handler packet reply value} (before : j < n) (at' : log[j]? = some u) (entry : StartsAt d x log j z)
      (target : scalar.dispatch_target d.nodes u.parent = ok (.Ok (node, handler)))
      (source : LabelledReply z node u.parent.payload packet reply value) : ChoiceOf d im plan x log n reply.id value
  | copied {n j u z node handler packet reply value} (before : j < n) (at' : log[j]? = some u) (entry : StartsAt d x log j z)
      (target : scalar.dispatch_target d.nodes u.parent = ok (.Ok (node, handler))) (answers : CopyFor z node u.parent.payload packet reply value)
      (ordinary : Routing.adaptive z.image = false) (origin : ChoiceOf d im plan x log j packet.id value) :
      ChoiceOf d im plan x log n reply.id value
  | restart {n j u z node handler packet reply} (before : j < n) (at' : log[j]? = some u) (entry : StartsAt d x log j z)
      (target : scalar.dispatch_target d.nodes u.parent = ok (.Ok (node, handler)))
      (active : plan.config.mode = .Adaptive) (answers : CopyFor z node u.parent.payload packet reply 0#u32) :
      ChoiceOf d im plan x log n reply.id 0#u32
  | refined {n j u z w node p value old} (before : j < n) (at' : log[j]? = some u) (entry : StartsAt d x log j z)
      (target : scalar.dispatch_target d.nodes u.parent = ok (.Ok (node, .SwitchRemoteArrival)))
      (active : plan.config.mode = .Adaptive) (id : p = u.parent.payload)
      (change : Compared plan z w node p old value) (origin : ChoiceOf d im plan x log j p old) :
      ChoiceOf d im plan x log n p value

theorem ChoiceOf.later {x : Rust} {log : List (Visit HeapT M Rust)} {n m : Nat} {p : event.PayloadId} {value : U32} (h : ChoiceOf d im plan x log n p value)
    (le : n ≤ m) : ChoiceOf d im plan x log m p value := by
  cases h with
  | image mem => exact .image mem
  | drawn before at' drawn => exact .drawn (by omega) at' drawn
  | labelled before at' entry target source => exact .labelled (by omega) at' entry target source
  | copied before at' entry target answers off origin => exact .copied (by omega) at' entry target answers off origin
  | restart before at' entry target mode answers => exact .restart (by omega) at' entry target mode answers
  | refined before at' entry target mode id change origin => exact .refined (by omega) at' entry target mode id change origin

theorem choices_traced {S : StateFamily} {HPCC SPRAY SWIFT TRIM : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM) {x : Rust}
    {log : List (Visit HeapT M Rust)} (has : im.spray = some plan) (start : ∀ p value, Held x p value → ⟨p, value⟩ ∈ plan.packet_choices.val)
    (calls : ∀ i visit, log[i]? = some visit → ∃ z node handler, ∃ frame : Frame S, StartsAt d x log i z ∧ SprayCall SWIFT d im plan z visit node handler frame) :
    ∀ i visit, log[i]? = some visit → ∀ p value, Held visit.shown p value → ChoiceOf d im plan x log (i + 1) p value := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro visit at' p value held
    obtain ⟨z, node, handler, _, entry, call⟩ := calls i visit at'
    have back : ∀ p value, Held z p value → ChoiceOf d im plan x log i p value := by
      intro p value h
      cases i with
      | zero => cases entry; exact .image (start _ _ h)
      | succ i =>
        obtain ⟨u, ts, ts', there, take⟩ := entry
        rw [ops] at take
        have eq := (taken_still take).2
        exact ih _ (Nat.lt_succ_self i) u there p value (by unfold Held choiceNow at h ⊢; rw [← eq]; exact h)
    obtain ⟨w, first, _, _, _, made⟩ := call.steps
    rcases made p value held with old | drawn | ⟨reply, rfl, packet, copy | label⟩
    · rcases first.traces old with same | ⟨rfl, active, id, r, change⟩
      · exact (back p value same).later (Nat.le_succ _)
      exact .refined (Nat.lt_succ_self _) at' entry call.target active id change (back _ _ (.inl change.frame.1))
    · exact .drawn (Nat.lt_succ_self _) at' drawn
    · have had := copy.had
      unfold replyLabel at had
      cases mode : Routing.adaptive z.image with
      | false =>
        simp only [mode, Bool.false_eq_true, ↓reduceIte] at had
        exact .copied (Nat.lt_succ_self _) at' entry call.target copy mode (back _ _ (.inl had))
      | true =>
        simp only [mode, ↓reduceIte, Option.some.injEq] at had
        subst value
        rw [call.table.net] at mode
        obtain ⟨_, is, active⟩ := Routing.adaptive_iff.mp mode
        cases is.symm.trans has
        exact .restart (Nat.lt_succ_self _) at' entry call.target active copy
    · exact .labelled (Nat.lt_succ_self _) at' entry call.target label

/-- The state from which a call starts is the same but for the timers that the driver took. -/
theorem starts_same {HPCC SPRAY SWIFT TRIM : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT TRIM) {x : Rust}
    {log : List (Visit HeapT M Rust)} {i : Nat} {z z' : Rust} (one : StartsAt d x log i z) (two : StartsAt d x log i z') : z'.spray = z.spray := by
  cases i with
  | zero => cases one; cases two; rfl
  | succ i =>
    obtain ⟨u, _, _, at', take⟩ := one
    obtain ⟨u', _, _, at'', take'⟩ := two
    cases at'.symm.trans at''
    rw [ops] at take take'
    exact (taken_still take').2.trans (taken_still take).2.symm

/-- A value that the specification draws for a flow without PLB in the modes `Random` and `Permute` is the number of a path. -/
theorem Draw.names {now : Nat} {flow : event.FlowId} {payload : event.PayloadId} {f f' : spray.SprayFlowState} {value : U32}
    (draw : Draw im plan now x y flow payload f f' value) (plain : f.plb = none) (mode : plan.config.mode = .Random ∨ plan.config.mode = .Permute) :
    ∃ m, pathCount plan f = some m ∧ value.val < m := by
  have spec := draw.spec
  unfold nextChoice at spec
  rw [plain] at spec
  rcases mode with mode | mode <;> simp only [mode] at spec
  · obtain ⟨m, count, spec⟩ := Option.bind_eq_some_iff.mp spec
    obtain ⟨a, spec, eq⟩ := Option.map_eq_some_iff.mp spec
    refine ⟨m, count, ?_⟩
    rw [← show a.1 = value.val from congrArg Prod.fst eq]
    unfold selectRandom at spec
    split at spec
    · cases spec
    · rename_i more
      have : 0 < m := by simp at more; omega
      cases spec
      dsimp only
      split
      · exact this
      · exact Nat.mod_lt _ this
  · obtain ⟨m, count, spec⟩ := Option.bind_eq_some_iff.mp spec
    obtain ⟨a, spec, eq⟩ := Option.map_eq_some_iff.mp spec
    refine ⟨m, count, ?_⟩
    rw [← show a.1 = value.val from congrArg Prod.fst eq]
    unfold selectPermute at spec
    split at spec
    · cases spec
    · rename_i more
      cases spec
      exact permute_lt (by simp at more; omega)

/-! ## The times of the calls -/

variable {S : StateFamily} {net : SimulationImage S} {body : Body S} {v : View S Rust}

/-- **The events of a run come in the order of time.** -/
theorem times_sorted {q last : Queue HeapT M} {before after : MachineState S} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)}
    {frames : List (Frame S)} (run : Execution c d net body v q before x y last final log frames after) :
    log.Pairwise fun v w => v.parent.key.time_ns.val ≤ w.parent.key.time_ns.val := by
  have laws := run.protocol.laws
  have order := canonicalSerialExecution_keyOrdered net _ laws.ids laws.oracle laws.targets laws.descriptors
    (child_obligations (realized body)).1 _ _ _ _ run.start.machine run.serial.1.1
  have eq : log.map (fun v => project c.marks v.parent) = frames.map Frame.parent := by
    have := congrArg (List.map Prod.fst) run.batches
    simpa [List.map_map, Function.comp_def, Visit.view, Frame.observation] using this
  rw [← eq] at order
  exact (List.pairwise_map.mp order).imp fun less => key_time less

/-- **No event of a run is before the first pending one.** -/
theorem times_from {q last : Queue HeapT M} {before after : MachineState S} {x final : Rust} {y : Y} {log : List (Visit HeapT M Rust)}
    {frames : List (Frame S)} (run : Execution c d net body v q before x y last final log frames after) {T : Nat}
    (early : ∀ e ∈ before.pending, T ≤ e.key.timeNs) : ∀ v ∈ log, T ≤ v.parent.key.time_ns.val := by
  have eq : log.map (fun v => project c.marks v.parent) = frames.map Frame.parent := by
    have := congrArg (List.map Prod.fst) run.batches
    simpa [List.map_map, Function.comp_def, Visit.view, Frame.observation] using this
  have sorted := times_sorted run
  have serial := run.serial.1.1
  rw [← eq] at serial
  cases log with
  | nil => exact fun _ mem => nomatch mem
  | cons first rest =>
    have here : T ≤ first.parent.key.time_ns.val := by
      cases serial with
      | step one _ => exact early _ one.2.1
    intro v mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact here
    · exact here.trans ((List.pairwise_cons.mp sorted).1 v mem)

/-! ## The path of a choice -/

/-- **The path that the engine decodes for a packet is the path in its direction for the choice that the sprayer holds for it.** -/
theorem held_routes (woven : Woven im plan) (has : im.spray = some plan) {z : Rust} (still : HostArm.Still im z) {packet : image.PacketDescriptor}
    {way : spray.DecodedPath} (run : decodes true z packet = ok (some way)) {value : U32} (drawn : drawnFor z packet.id = some value) :
    ∃ g, entryOf plan packet.flow = some g ∧ Routes im plan g value (HostArm.forward packet.kind) way := by
  have sprayed := HostArm.decoded_sprays run
  rw [Bool.and_eq_true, still.image] at sprayed
  obtain ⟨data, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed.2
  cases has.symm.trans has'
  obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp (still.sprays.trans (by rw [has]; rfl))
  rw [decodes_choice still.choosing (by rw [still.image]; exact has) is data entry routed,
    show choiceAt runtime packet.id = some value by simpa only [drawnFor, is, Option.bind_some] using drawn, still.image] at run
  exact ⟨g, entry, OnSpec.routed woven (woven.charted.slots g (List.mem_of_getElem? entry) routed) run⟩

/-- **A packet with a choice has a path.** For a path number (`low`) it must be the number of a path. An entropy value and a label always name one. -/
theorem path_exists (woven : Woven im plan) (has : im.spray = some plan) {z : Rust} (still : HostArm.Still im z) {packet : image.PacketDescriptor}
    (sprayed : sprays im packet = true) {value : U32} (drawn : drawnFor z packet.id = some value)
    (low : ∀ g m, entryOf plan packet.flow = some g → ways plan g = ok m → g.plb = none →
      plan.config.mode = .Random ∨ plan.config.mode = .Permute ∨ plan.config.mode = .Adaptive → value.val < m.val) :
    ∃ g way, entryOf plan packet.flow = some g ∧ decodes true z packet = ok (some way) ∧ Routes im plan g value (HostArm.forward packet.kind) way := by
  obtain ⟨data, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed
  cases has.symm.trans has'
  obtain ⟨runtime, is⟩ := Option.isSome_iff_exists.mp (still.sprays.trans (by rw [has]; rfl))
  have noted : choiceAt runtime packet.id = some value := by simpa only [drawnFor, is, Option.bind_some] using drawn
  have mem := List.mem_of_getElem? entry
  have inside := woven.charted.slots g mem routed
  have named : Decodable plan im.seed g value := by
    cases row : g.plb with
    | some label => exact woven.charted.labelled mem routed _ value row
    | none =>
    have here : (UScalar.cast .Usize g.src_slot).val < plan.fabric.host_switch.val.length := by rw [SprayProof.u32_to_usize_val]; exact inside.1
    have there : (UScalar.cast .Usize g.dst_slot).val < plan.fabric.host_switch.val.length := by rw [SprayProof.u32_to_usize_val]; exact inside.2
    obtain ⟨m, counted, _⟩ := SprayProof.candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b
      plan.fabric.host_switch.val[(UScalar.cast .Usize g.src_slot).val] plan.fabric.host_switch.val[(UScalar.cast .Usize g.dst_slot).val]
      woven.joined.wired.params_match
    have count : ways plan g = ok m := by
      unfold ways
      rw [StoreProof.vindex _ _ here, StoreProof.vindex _ _ there, bind_ok, bind_ok, counted]
    have active : plan.config.mode ≠ .Static := by
      intro static
      obtain ⟨_, _, flows⟩ := woven.flows
      obtain ⟨empty, gbn, check⟩ := flows g mem
      obtain ⟨_, _, idle⟩ | ⟨_, sound⟩ := validate_flow_spray_state_sound _ _ _ _ _ _ woven.joined.wired.params_match check
      · rw [static_idle idle] at routed; cases routed
      · cases empty with
        | true => have off := Completion.same ((HostArm.routed_read g).symm.trans sound.1); rw [routed] at off; cases off
        | false => have checked := sound.2.2.2.2; unfold CheckedPolicy at checked; rw [row, static] at checked; exact checked
    exact woven.charted.leads mem routed _ count row active (low g m entry count row)
  obtain ⟨way, leads'⟩ := named (!HostArm.forward packet.kind)
  refine ⟨g, way, entry, ?_, OnSpec.routed woven inside leads'⟩
  rw [decodes_choice still.choosing (by rw [still.image]; exact has) is data entry routed, noted, still.image]
  exact leads'

end DispatchProof.OnSpec
