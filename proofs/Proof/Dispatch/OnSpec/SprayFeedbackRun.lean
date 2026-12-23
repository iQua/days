import Proof.Dispatch.Cloned
import Proof.Dispatch.OnSpec.SprayCalls
import Proof.Dispatch.OnSpec.SprayFeedback
import Proof.Dispatch.OnSpec.SprayRun

/-! # The mode `Feedback` in a run of the shipped driver

`feedback_run` says of each call of the dispatcher in a run: the sprayer's table is good before it, and the call changes the sprayer only
by calls of the shipped functions, each on its specification at the time of the event (`Does`). The proof is by induction over the calls of
the driver, and uses that the events of a run come in the order of time. The start of the run is the state that `new` makes of an accepted
image without blocked values. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open SprayProof SpraySpec
open Model Completion SwitchArm Assembly Start
open HostArm (decodes sprays pathsOf)
open StoreProof (StoreInv)

variable {HeapT M A Y : Type} {im : image.SimulationImage} {plan : spray.SprayImage}

/-! ## The start -/

/-- `new` makes the sprayer of the plan of its image. -/
theorem new_runtime {mode : scalar.ObservationMode} {x : Rust} (has : im.spray = some plan)
    (run : scalar.TransitionState.new im mode = ok (.Ok x)) :
    ∃ runtime, scalar.SprayRuntime.for_scalar plan = ok runtime ∧ x.spray = some runtime := by
  unfold scalar.TransitionState.new at run
  obtain ⟨s, _, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨cf, branch, run⟩ := Completion.bound run
  rcases Start.carried branch with ⟨_, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨⟨r, _⟩, _, run⟩ := Completion.bound run
  obtain ⟨cf, branch, run⟩ := Completion.bound run
  rcases Start.carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨⟨r, _⟩, _, run⟩ := Completion.bound run
  obtain ⟨cf, branch, run⟩ := Completion.bound run
  rcases Start.carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨⟨r, _⟩, _, run⟩ := Completion.bound run
  obtain ⟨cf, branch, run⟩ := Completion.bound run
  rcases Start.carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨_, _, run⟩ := Completion.bound run
  obtain ⟨sprays, choose, run⟩ := Completion.bound run
  obtain ⟨⟨r, y⟩, derive, run⟩ := Completion.bound run
  obtain ⟨cf, branch, run⟩ := Completion.bound run
  rcases Start.carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  cases Completion.same run
  obtain ⟨_, _, rfl, _⟩ := derived derive
  rw [has] at choose
  obtain ⟨runtime, build, choose⟩ := Completion.bound choose
  cases Completion.same choose
  exact ⟨runtime, build, rfl⟩

theorem flows_copied : Cloned.Copies spray.SprayFlowState.Insts.CoreCloneClone := by
  have words32 : Cloned.Copies core.clone.CloneU32 := fun _ => rfl
  have back : Cloned.Copies spray.SprayFeedbackState.Insts.CoreCloneClone := by
    intro s
    simp [spray.SprayFeedbackState.Insts.CoreCloneClone.clone, Cloned.vec Cloned.words, Cloned.vec words32, lift, core.clone.impls.CloneU64.clone,
      core.clone.impls.CloneU32.clone]
  intro s
  simp [spray.SprayFlowState.Insts.CoreCloneClone.clone, Cloned.option back, lift, core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneBool.clone]

/-- The sprayer starts with the flows of the plan and with empty caches. -/
theorem runtime_flows {runtime : scalar.SprayRuntime} (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    (run : scalar.SprayRuntime.for_scalar plan = ok runtime) :
    StoreInv choiceOf runtime.packets ∧ ∃ caches, runtime.flows = .Dense plan.flows caches ∧ caches.val.length = plan.flows.val.length ∧
      ∀ c ∈ caches.val, c.valid = false := by
  obtain ⟨inv, _, _, flows, caches, dense, size, _, off⟩ := for_scalar few run
  suffices eq : flows = plan.flows by subst eq; exact ⟨inv, caches, dense, size, off⟩
  unfold scalar.SprayRuntime.for_scalar at run
  obtain ⟨t, start, run⟩ := Completion.bound run
  obtain ⟨⟨flows', t'⟩, load, run⟩ := Completion.bound run
  obtain ⟨copy, clone, run⟩ := Completion.bound run
  obtain ⟨blank, _, run⟩ := Completion.bound run
  obtain ⟨caches', _, run⟩ := Completion.bound run
  cases Completion.same run
  have empty : t = .Small (alloc.vec.Vec.new _) := by
    unfold packet_store.PacketStore.new at start; exact (Completion.same start).symm
  subst empty
  obtain ⟨rfl, _, _⟩ := choices_loop few _ rfl (by simp [StoreInv, StoreProof.Distinct]) (by simp [StoreProof.storeSize])
    (by rw [show (0#usize : Usize).val = 0 from rfl, List.take_zero]; rfl) load
  rw [Cloned.vec flows_copied] at clone
  cases Completion.same clone
  exact (by simpa using dense : plan.flows = flows ∧ caches' = caches).1.symm

/-- **The image is at its start**: no flow has a blocked value. The compiler makes only such images. -/
def Unblocked (plan : spray.SprayImage) : Prop := ∀ f ∈ plan.flows.val, ∀ fb, f.feedback = some fb → fb.fifo_count = 0#u32

/-- **`new` gives an accepted image a good table**, whatever the time of the first event is. -/
theorem feedback_start {mode : scalar.ObservationMode} {x : Rust} (woven : Woven im plan) (has : im.spray = some plan)
    (feedback : plan.config.mode = .Feedback) (valid : spray.config_valid plan.config = ok true) (unblocked : Unblocked plan)
    (few : plan.packet_choices.val.length ≤ 2 ^ 30) (start : Start.Starts im mode x) (run : scalar.TransitionState.new im mode = ok (.Ok x)) :
    FeedbackTable im plan 0 x := by
  obtain ⟨runtime, made, sprayer⟩ := new_runtime has run
  obtain ⟨inv, caches, dense, size, off⟩ := runtime_flows few made
  have bounded : plan.config.entropy_count.val ≤ maxEntropyCount := by
    obtain ⟨b, ran, iff⟩ := config_valid_iff plan.config
    obtain rfl := Completion.same (ran.symm.trans valid)
    have := iff.mp rfl
    simp only [Config.valid, cfgToSpec, modeToSpec, feedback] at this
    exact this.2.1
  refine ⟨start.image, runtime, plan.flows, caches, sprayer, dense, size, rfl, inv, fun i f c atF atC routed => ⟨?_, fun on => ?_⟩⟩
  · have mem := List.mem_of_getElem? atF
    obtain ⟨empty, gbn, first, check⟩ := woven.flows f mem
    have sound := validate_flow_spray_state_sound _ _ _ _ _ _ woven.joined.wired.params_match check
    cases empty with
    | true => rw [sound.2.1] at routed; cases routed
    | false =>
      obtain ⟨_, _, _, _, _, back⟩ := sound
      rw [feedback] at back
      obtain ⟨fb, is, fifo⟩ := back
      obtain ⟨q, linked, _⟩ := feedback_fifo_valid_sound fb _ _ _ bounded fifo
      refine ⟨fb, is, q, linked, fun e mem' => ?_⟩
      have none' : q.length = 0 := by rw [← linked.links.count_eq, unblocked f mem fb is]; rfl
      rw [List.length_eq_zero_iff.mp none'] at mem'
      cases mem'
  · rw [off c (List.mem_of_getElem? atC)] at on; cases on

/-! ## The calls of the driver -/

variable {c : Containers HeapT M A} {d : Driver A Rust Y}

/-- **One call of the dispatcher in the mode `Feedback`.** The driver gives the state `z`, whose table is good at the time of the event,
    to the dispatcher. The call leads to the state `next` by calls of the shipped functions at this time. -/
def FeedbackCall (d : Driver A Rust Y) (im : image.SimulationImage) (plan : spray.SprayImage) (visit : Visit HeapT M Rust) : Prop :=
  ∃ z next node handler old ts ts', d.ops.dispatch_into z node handler visit.parent old = ok (.Ok (), visit.shown, visit.children) ∧
    d.ops.take_timers_into visit.shown ts = ok (next, ts') ∧
    FeedbackTable im plan visit.parent.key.time_ns.val z ∧ DoesAll im plan visit.parent.key.time_ns z visit.shown ∧
    DoesAll im plan visit.parent.key.time_ns z next

theorem calls_moved {HPCC SPRAY SWIFT : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT)
    (has : im.spray = some plan) (feedback : plan.config.mode = .Feedback) {q last : Queue HeapT M} {x final : Rust} {y : Y} {old ts}
    {log : List (Visit HeapT M Rust)} (calls : Calls c d q x y old ts log last final) :
    ∀ {T : Nat}, FeedbackTable im plan T x → (∀ v ∈ log, T ≤ v.parent.key.time_ns.val) →
      log.Pairwise (fun v w => v.parent.key.time_ns.val ≤ w.parent.key.time_ns.val) →
      (∀ v ∈ log, FeedbackCall d im plan v) ∧ ∃ T', FeedbackTable im plan T' final := by
  induction calls with
  | done => exact fun {T} table _ _ => ⟨fun _ mem => absurd mem List.not_mem_nil, T, table⟩
  | @step q x y old timers a popped node h shown children y' next requests mid out rest last final _ _ _ dispatch _ take _ _ _ ih =>
    intro T table low sorted
    obtain ⟨first, sorted⟩ := List.pairwise_cons.mp sorted
    have here := table.later (low _ List.mem_cons_self)
    have dispatch' := dispatch
    have take' := take
    rw [ops] at dispatch' take'
    have moved := dispatch_moves dispatch'
    obtain ⟨net, same'⟩ := taken_still take'
    have moved' := moved.still net same'
    obtain ⟨each, final'⟩ := ih (moved'.keeps here has feedback).1 first sorted
    exact ⟨List.forall_mem_cons.mpr ⟨⟨x, next, node, h, old, timers, requests, dispatch, take, here, (moved.keeps here has feedback).2, (moved'.keeps here has feedback).2⟩, each⟩, final'⟩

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

/-- **Each call of a run in the mode `Feedback` is on the specification of spraying.** The image is an accepted one with no blocked value,
    and `new` made the first state from it. Then each injection of the run selects the value of `selectFeedback`, and each congestion note
    is `onMarkedFeedback`, both at the time of the event (`Does`). -/
theorem feedback_run {HPCC SPRAY SWIFT : Bool} (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY SWIFT)
    (woven : Woven im plan) (has : im.spray = some plan) (feedback : plan.config.mode = .Feedback)
    (valid : spray.config_valid plan.config = ok true) (unblocked : Unblocked plan) (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    {mode : scalar.ObservationMode} {q last : Queue HeapT M} {before after : MachineState S} {x final : Rust} {y : Y}
    {log : List (Visit HeapT M Rust)} {frames : List (Frame S)} (start : Start.Starts im mode x)
    (made : scalar.TransitionState.new im mode = ok (.Ok x))
    (run : Execution c d net body v q before x y last final log frames after) : ∀ visit ∈ log, FeedbackCall d im plan visit :=
  (calls_moved ops has feedback run.calls (feedback_start woven has feedback valid unblocked few start made) (fun _ _ => Nat.zero_le _)
    (times_sorted run)).1

variable {r : Setting HeapT M A Y}

/-- **The path of an injected packet in the mode `Feedback`.** A call of the run injects `packet` in the state `z` at the time `now`, which gives
    the state `w`. After the call, in the state `y`, the packet is stored and has the same choice. Then the specification selects a value for
    the packet, and the path of the run for the packet is `packetLinks` of this value. -/
theorem feedback_paths (on : r.SPRAY = true) (woven : Woven r.net plan) (has : r.net.spray = some plan) (feedback : plan.config.mode = .Feedback)
    {now : U64} {z w y : Rust} {t : MachineState Rows} {packet : image.PacketDescriptor} (table : FeedbackTable r.net plan now.val z)
    (injects : scalar.TransitionState.spray_commit_injection z packet.flow packet.id now = ok (.Ok (), w))
    (missing : drawnFor z packet.id = none)
    (after : Synced r.image r.shape y t) {e : StoreSpec.Entry image.PacketDescriptor} (stored : SwitchArm.packets y packet.id.val = some e)
    (alike : Alike e.descriptor packet) (sprayed : sprays r.net packet = true) (kept : drawnFor y packet.id = drawnFor w packet.id) :
    ∃ f f' value way, Selected r.net plan now.val z w packet.flow packet.id f f' value ∧
      pathsOf r.values.chosen packet.id = some way ∧ Routes r.net plan f value way := by
  obtain ⟨data, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed
  cases has.symm.trans has'
  -- The specification selects a value.
  obtain ⟨f, here, eq⟩ : ∃ f, entryNow z packet.flow = some f ∧ aim f = aim g := by
    obtain ⟨_, runtime, flows, caches, is, dense, _, aims, _⟩ := table
    have at' := congrArg (·[(UScalar.cast .Usize packet.flow).val]?) aims
    simp only [List.getElem?_map] at at'
    unfold entryOf at entry
    rw [entry] at at'
    obtain ⟨f, found, eq⟩ := Option.map_eq_some_iff.mp at'
    exact ⟨f, by simp only [entryNow, is, Option.bind_some, dense, found], eq⟩
  have on' : f.routed = true := (congrArg Prod.fst eq).trans routed
  obtain ⟨f', value, selected⟩ := (feedback_injected table has feedback injects).2.2 rfl missing f here on'
  -- The run decodes the path from it.
  have still := (show r.During y t from by obtain ⟨_, _, _, _, inv⟩ := after; exact inv.2.2.2.2.2.2.2).still
  have ⟨runtime, is⟩ := Option.isSome_iff_exists.mp (still.sprays.trans (by rw [has]; rfl))
  have drawn : choiceAt runtime packet.id = some value := by
    have := kept.trans selected.drawn
    simpa only [drawnFor, is, Option.bind_some] using this
  have mem := List.mem_of_getElem? entry
  have inside := woven.charted.slots g mem routed
  have here' : (UScalar.cast .Usize g.src_slot).val < plan.fabric.host_switch.val.length := by rw [SprayProof.u32_to_usize_val]; exact inside.1
  have there : (UScalar.cast .Usize g.dst_slot).val < plan.fabric.host_switch.val.length := by rw [SprayProof.u32_to_usize_val]; exact inside.2
  obtain ⟨m, counted, _⟩ := SprayProof.candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b
    plan.fabric.host_switch.val[(UScalar.cast .Usize g.src_slot).val] plan.fabric.host_switch.val[(UScalar.cast .Usize g.dst_slot).val]
    woven.joined.wired.params_match
  have count : ways plan g = ok m := by
    unfold ways
    rw [StoreProof.vindex _ _ here', StoreProof.vindex _ _ there, bind_ok, bind_ok, counted]
  have hasY : y.image.spray = some plan := by rw [still.image]; exact has
  obtain ⟨way, run⟩ := decoded_path still.choosing hasY is data entry routed drawn
    (woven.charted.leads mem routed _ count (by rw [feedback]; rintro (h | h) <;> cases h))
  have run : decodes true y packet = ok (some way) := run
  have leads' := run
  rw [decodes_choice still.choosing hasY is data entry routed, drawn, still.image] at leads'
  exact ⟨f, f', value, way, selected, fixed_path on after stored alike run, (OnSpec.routed woven inside leads').aimed eq⟩

end DispatchProof.OnSpec
