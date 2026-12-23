import Proof.Dispatch.Cloned
import Proof.Dispatch.OnSpec.SprayCalls
import Proof.Dispatch.OnSpec.SprayFeedback
import Proof.Dispatch.OnSpec.SprayRun

/-! # The start of a sprayed run, and the paths of its packets

`new` makes the sprayer of an accepted image. In the mode `Feedback` its table is good if the image has no blocked value (`feedback_start`), and
in each mode it holds only the choices of the image (`first_held`). The events of a run come in the order of time, which the mode `Feedback`
needs. `path_of_choice` says that the path of a packet is `packetLinks` of the choice that the sprayer holds for it. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open SprayProof SpraySpec
open Model Completion SwitchArm Assembly Start
open HostArm (decodes sprays pathsOf)
open StoreProof (StoreInv)

variable {HeapT M A Y : Type} {im : image.SimulationImage} {plan : spray.SprayImage}

/-! ## The start -/

/-- `new` keeps the image and makes the sprayer of its plan. -/
theorem new_runtime {mode : scalar.ObservationMode} {x : Rust} (has : im.spray = some plan)
    (run : scalar.TransitionState.new im mode = ok (.Ok x)) :
    x.image = im ∧ ∃ runtime, scalar.SprayRuntime.for_scalar plan = ok runtime ∧ x.spray = some runtime := by
  unfold scalar.TransitionState.new at run
  obtain ⟨s, first, run⟩ := Completion.bound run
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
  exact ⟨(blank first).1, runtime, build, rfl⟩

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
    (few : plan.packet_choices.val.length ≤ 2 ^ 30) (run : scalar.TransitionState.new im mode = ok (.Ok x)) :
    FeedbackTable im plan 0 x := by
  obtain ⟨net, runtime, made, sprayer⟩ := new_runtime has run
  obtain ⟨inv, caches, dense, size, off⟩ := runtime_flows few made
  have bounded : plan.config.entropy_count.val ≤ maxEntropyCount := by
    obtain ⟨b, ran, iff⟩ := config_valid_iff plan.config
    obtain rfl := Completion.same (ran.symm.trans valid)
    have := iff.mp rfl
    simp only [Config.valid, cfgToSpec, modeToSpec, feedback] at this
    exact this.2.1
  refine ⟨net, runtime, plan.flows, caches, sprayer, dense, size, rfl, inv, fun i f c atF atC routed => ⟨?_, fun on => ?_⟩⟩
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

private theorem choices_mem (l : List spray.SprayPacketChoice) : ∀ (m : StoreSpec.Map scalar.SprayPacketEntry) (n : Nat) {e},
    l.foldl (fun m c => m.put c.payload.val ⟨c.payload, c.value⟩) m n = some e →
      m n = some e ∨ ∃ c ∈ l, c.payload.val = n ∧ e.value = c.value := by
  induction l with
  | nil => exact fun _ _ _ h => .inl h
  | cons c l ih =>
    intro m n e h
    rcases ih _ n h with old | ⟨c', mem, h⟩
    · by_cases eq : n = c.payload.val
      · right
        refine ⟨c, List.mem_cons_self, eq.symm, ?_⟩
        simp only [StoreSpec.Map.put, eq, ite_true] at old
        cases old; rfl
      · left; simpa [StoreSpec.Map.put, eq] using old
    · exact .inr ⟨c', List.mem_cons_of_mem _ mem, h⟩

/-- The first state holds only the choices that the image has for its packets. -/
theorem first_held {mode : scalar.ObservationMode} {x : Rust} (has : im.spray = some plan) (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    (made : scalar.TransitionState.new im mode = ok (.Ok x)) {p : event.PayloadId} {value : U32} (held : Held x p value) :
    ⟨p, value⟩ ∈ plan.packet_choices.val := by
  obtain ⟨_, runtime, build, sprayer⟩ := new_runtime has made
  obtain ⟨_, view, none', _⟩ := for_scalar few build
  rcases held with h | ⟨_, is, c, mem, _⟩
  · simp only [choiceNow, sprayer, Option.bind_some] at h
    rw [view] at h
    obtain ⟨e, entry, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases choices_mem plan.packet_choices.val _ _ entry with none' | ⟨c, mem, eq, value'⟩
    · cases none'
    · obtain rfl := UScalar.eq_of_val_eq eq
      rw [value']; exact mem
  · rw [sprayer] at is; cases is; rw [none'] at mem; cases mem

variable {r : Setting HeapT M A Y}

/-- **The path of the run for a stored packet is `packetLinks` of the choice that the sprayer holds for it**, in each mode. -/
theorem path_of_choice (on : r.SPRAY = true) (woven : Woven r.net plan) (has : r.net.spray = some plan) {y : Rust} {t : MachineState Rows}
    (after : Synced r.image r.shape y t) {packet : image.PacketDescriptor} {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : SwitchArm.packets y packet.id.val = some e) (alike : Alike e.descriptor packet) (sprayed : sprays r.net packet = true)
    {value : U32} (drawn : drawnFor y packet.id = some value) (low : ∀ g m, entryOf plan packet.flow = some g → ways plan g = ok m →
      plan.config.mode = .Random ∨ plan.config.mode = .Permute → value.val < m.val) :
    ∃ g way, entryOf plan packet.flow = some g ∧ pathsOf r.values.chosen packet.id = some way ∧ Routes r.net plan g value way := by
  obtain ⟨data, plan', g, has', entry, routed⟩ := sprays_iff.mp sprayed
  cases has.symm.trans has'
  have still := (show r.During y t from by obtain ⟨_, _, _, _, inv⟩ := after; exact inv.2.2.2.2.2.2.2).still
  have ⟨runtime, is⟩ := Option.isSome_iff_exists.mp (still.sprays.trans (by rw [has]; rfl))
  have drawn : choiceAt runtime packet.id = some value := by simpa only [drawnFor, is, Option.bind_some] using drawn
  have mem := List.mem_of_getElem? entry
  have inside := woven.charted.slots g mem routed
  have here : (UScalar.cast .Usize g.src_slot).val < plan.fabric.host_switch.val.length := by rw [SprayProof.u32_to_usize_val]; exact inside.1
  have there : (UScalar.cast .Usize g.dst_slot).val < plan.fabric.host_switch.val.length := by rw [SprayProof.u32_to_usize_val]; exact inside.2
  obtain ⟨m, counted, _⟩ := SprayProof.candidate_count_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b
    plan.fabric.host_switch.val[(UScalar.cast .Usize g.src_slot).val] plan.fabric.host_switch.val[(UScalar.cast .Usize g.dst_slot).val]
    woven.joined.wired.params_match
  have count : ways plan g = ok m := by
    unfold ways
    rw [StoreProof.vindex _ _ here, StoreProof.vindex _ _ there, bind_ok, bind_ok, counted]
  have hasY : y.image.spray = some plan := by rw [still.image]; exact has
  obtain ⟨way, run⟩ := decoded_path still.choosing hasY is data entry routed drawn (woven.charted.leads mem routed _ count (low g m entry count))
  have run : decodes true y packet = ok (some way) := run
  have leads' := run
  rw [decodes_choice still.choosing hasY is data entry routed, drawn, still.image] at leads'
  exact ⟨g, way, entry, fixed_path on after stored alike run, OnSpec.routed woven inside leads'⟩

end DispatchProof.OnSpec
