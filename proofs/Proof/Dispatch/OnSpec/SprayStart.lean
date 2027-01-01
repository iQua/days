import Proof.Dispatch.Cloned
import Proof.Dispatch.Started
import Proof.Dispatch.OnSpec.SprayStep

/-! # The start of a sprayed run

`new` makes the sprayer of an accepted image. In the mode `Feedback` its table is good at the time of the earliest pending event (`feedback_start`), in
the other modes at any time (`spray_start`), and in each mode it holds only the choices of the image (`first_held`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime
open SprayProof SpraySpec
open Completion Start
open StoreProof (StoreInv)

variable {im : image.SimulationImage} {plan : spray.SprayImage}

/-- `new` keeps the image and makes the sprayer of its plan. -/
theorem new_runtime {mode : scalar.ObservationMode} {x : scalar.TransitionState} (has : im.spray = some plan)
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

/-- The sprayer starts with the flows of the plan and with empty caches. -/
theorem runtime_flows {runtime : scalar.SprayRuntime} (few : plan.packet_choices.val.length ≤ 2 ^ 30)
    (run : scalar.SprayRuntime.for_scalar plan = ok runtime) :
    StoreInv choiceOf runtime.packets ∧ ∃ caches, runtime.flows = .Dense plan.flows caches ∧ caches.val.length = plan.flows.val.length ∧
      ∀ c ∈ caches.val, c.valid = false := by
  obtain ⟨inv, _, _, flows, caches, dense, size, _, off⟩ := for_scalar few run
  suffices eq : flows = plan.flows by subst eq; exact ⟨inv, caches, dense, size, off⟩
  unfold scalar.SprayRuntime.for_scalar at run
  obtain ⟨t, start, run⟩ := Completion.bound run
  obtain ⟨⟨flows', rows, t'⟩, load, run⟩ := Completion.bound run
  obtain ⟨copy, clone, run⟩ := Completion.bound run
  obtain ⟨blank, _, run⟩ := Completion.bound run
  obtain ⟨caches', _, run⟩ := Completion.bound run
  obtain ⟨memory, _, run⟩ := Completion.bound run
  cases Completion.same run
  have empty : t = .Small (alloc.vec.Vec.new _) := by
    unfold packet_store.PacketStore.new at start; exact (Completion.same start).symm
  subst empty
  obtain ⟨rfl, _, _⟩ := choices_loop few _ rfl (by simp [StoreInv, StoreProof.Distinct]) (by simp [StoreProof.storeSize])
    (by rw [show (0#usize : Usize).val = 0 from rfl, List.take_zero]; rfl) load
  rw [Cloned.vec Cloned.flows_copied] at clone
  cases Completion.same clone
  exact (by simpa using dense : plan.flows = flows ∧ caches' = caches).1.symm

private theorem earliest_from {events : Slice event.Event} : ∀ (n : Nat) (first : Option U64) (i : Usize) {last : Option U64}, events.val.length - i.val = n →
    validate.spray.earliest_loop events first i = ok last →
      (∀ t, last = some t → (∀ s, first = some s → t.val ≤ s.val) ∧
        ∀ j (h : j < events.val.length), i.val ≤ j → t.val ≤ events.val[j].key.time_ns.val) ∧
      (last = none → first = none ∧ events.val.length ≤ i.val) := by
  intro n
  induction n with
  | zero =>
    intro first i last size run
    rw [validate.spray.earliest_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, show ¬ i.val < events.val.length by omega, ite_false] at run
    obtain rfl := Completion.same run
    exact ⟨fun t is => ⟨fun s is' => by rw [is] at is'; cases is'; exact Nat.le_refl _, fun j h le => by omega⟩, fun is => ⟨is, by omega⟩⟩
  | succ n ih =>
    intro first i last size run
    have inside : i.val < events.val.length := by omega
    rw [validate.spray.earliest_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, inside, ite_true] at run
    obtain ⟨e, at', run⟩ := Completion.bound run
    obtain rfl : events.val[i.val] = e := by
      obtain ⟨r, get, is⟩ := Protocols.success (Slice.index_usize_spec events i inside)
      exact is.symm.trans (Completion.same (get.symm.trans at'))
    obtain ⟨now, least, run⟩ := Completion.bound run
    obtain ⟨k, next, run⟩ := Completion.bound run
    have next : k.val = i.val + 1 := by
      obtain ⟨r, add, is⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [← Completion.same (add.symm.trans next)]; simpa using is
    obtain ⟨found, empty⟩ := ih (some now) k (by omega) run
    have low : now.val ≤ events.val[i.val].key.time_ns.val ∧ ∀ s, first = some s → now.val ≤ s.val := by
      cases first with
      | none => cases Completion.same least; exact ⟨Nat.le_refl _, nofun⟩
      | some b =>
        by_cases h : b ≤ events.val[i.val].key.time_ns
        · rw [show now = b from (Completion.same ((ite_eq_left h).symm.trans least)).symm]
          exact ⟨(UScalar.le_equiv _ _).mp h, fun s is => by cases is; exact Nat.le_refl _⟩
        · rw [show now = events.val[i.val].key.time_ns from (Completion.same ((ite_eq_right h).symm.trans least)).symm]
          have := mt (UScalar.le_equiv _ _).mpr h
          exact ⟨Nat.le_refl _, fun s is => by cases is; omega⟩
    refine ⟨fun t is => ?_, fun is => nomatch (empty is).1⟩
    obtain ⟨before, after⟩ := found t is
    have before := before now rfl
    refine ⟨fun s is => before.trans (low.2 s is), fun j h le => ?_⟩
    by_cases here : j = i.val
    · subst here; exact before.trans low.1
    · exact after j h (by omega)

/-- **`earliest` finds the first time of the events**, or none if there is no event. -/
theorem earliest_least {events : Slice event.Event} {first : Option U64} (run : validate.spray.earliest events = ok first) :
    (∀ t, first = some t → ∀ e ∈ events.val, t.val ≤ e.key.time_ns.val) ∧ (first = none → events.val = []) := by
  obtain ⟨found, empty⟩ := earliest_from _ none 0#usize rfl run
  refine ⟨fun t is e mem => ?_, fun is => List.length_eq_zero_iff.mp (Nat.le_zero.mp (empty is).2)⟩
  obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp mem
  exact (found t is).2 j h (Nat.zero_le _)

/-- The time from which the hold time counts. Without an event it is after each time of a run. -/
def cutTime (first : Option U64) : Nat := (first.map (·.val)).getD (2 ^ 64)

theorem cutTime_least {events : Slice event.Event} {first : Option U64} (run : validate.spray.earliest events = ok first) :
    ∀ e ∈ events.val, cutTime first ≤ e.key.time_ns.val := by
  intro e mem
  obtain ⟨least, empty⟩ := earliest_least run
  cases first with
  | none => rw [empty rfl] at mem; cases mem
  | some t => exact least t rfl e mem

/-- A blocked value of an accepted flow ends within the hold time after the earliest event. -/
theorem blocks_admitted {fb : spray.SprayFeedbackState} {E : U32} {hold : U64} {first : Option U64} (bounded : E.val ≤ maxEntropyCount)
    (fifo : spray.feedback_fifo_valid fb E hold first = ok true) : Blocks E.val hold.val (cutTime first) fb := by
  obtain ⟨q, linked, ends⟩ := feedback_fifo_valid_sound fb _ _ _ bounded fifo
  refine ⟨q, linked, fun e mem => ?_⟩
  have small : e.untilNs < 2 ^ 64 := by
    have inside : e.ev < fb.blocked_until.length := by rw [linked.len_until]; exact (linked.links.valid.1 e mem).1
    have is := linked.until_eq e.ev inside
    rw [show fifoLookup q e.ev = e.untilNs from fifoLookup_mem_eq linked.links.valid.2.1 mem] at is
    rw [← is]
    exact (fb.blocked_until.val[e.ev]'inside).hBounds
  cases first with
  | none => show _ ≤ 2 ^ 64 + _; omega
  | some t =>
    show _ ≤ t.val + _
    by_cases room : t.val + hold.val < SeededSpec.word
    · exact ends t rfl room e mem
    · have : SeededSpec.word = 2 ^ 64 := by decide
      omega

/-- **`new` gives an accepted image a good table** at the time of the earliest pending event, also with blocked values. So a checkpoint of a run
    can have them. -/
theorem feedback_start {mode : scalar.ObservationMode} {x : scalar.TransitionState} (woven : Woven im plan) (has : im.spray = some plan)
    (feedback : plan.config.mode = .Feedback) (valid : spray.config_valid plan.config = ok true)
    (few : plan.packet_choices.val.length ≤ 2 ^ 30) (run : scalar.TransitionState.new im mode = ok (.Ok x)) {first : Option U64}
    (least : validate.spray.earliest im.initial_events.deref = ok first) : FeedbackTable im plan (cutTime first) x := by
  obtain ⟨net, runtime, made, sprayer⟩ := new_runtime has run
  obtain ⟨inv, caches, dense, size, off⟩ := runtime_flows few made
  have bounded : plan.config.entropy_count.val ≤ maxEntropyCount := by
    obtain ⟨b, ran, iff⟩ := config_valid_iff plan.config
    obtain rfl := Completion.same (ran.symm.trans valid)
    have := iff.mp rfl
    simp only [Config.valid, cfgToSpec, modeToSpec, feedback] at this
    exact this.2.1
  refine ⟨net, runtime, plan.flows, caches, sprayer, dense, size, rfl, inv, fun i f c atF atC routed => ?_⟩
  · obtain ⟨first', least', flows⟩ := woven.flows
    obtain rfl := Completion.same (least.symm.trans least')
    obtain ⟨empty, gbn, check⟩ := flows f (List.mem_of_getElem? atF)
    obtain ⟨other, _⟩ | ⟨_, sound⟩ := validate_flow_spray_state_sound _ _ _ _ _ _ woven.joined.wired.params_match check
    · rw [feedback] at other; cases other
    have checked : CheckedPolicy plan.config f first := by
      cases empty with
      | true => have off := Completion.same ((HostArm.routed_read f).symm.trans sound.1); rw [routed] at off; cases off
      | false => exact sound.2.2.2.2
    unfold CheckedPolicy at checked
    refine ⟨fun plain => ⟨?_, fun on => ?_⟩, fun label => ?_⟩
    · rw [plain, feedback] at checked
      obtain ⟨fb, is, fifo⟩ := checked
      exact ⟨fb, is, blocks_admitted bounded fifo⟩
    · rw [off c (List.mem_of_getElem? atC)] at on; cases on
    · cases row : f.plb with
      | none => exact absurd row label
      | some _ => rw [row] at checked; exact checked.1

/-- **`new` gives an accepted image a good table** at the time of the earliest pending event. -/
theorem spray_start {mode : scalar.ObservationMode} {x : scalar.TransitionState} (woven : Woven im plan) (has : im.spray = some plan)
    (valid : plan.config.mode = .Feedback → spray.config_valid plan.config = ok true)
    (few : plan.packet_choices.val.length ≤ 2 ^ 30) (run : scalar.TransitionState.new im mode = ok (.Ok x)) {first : Option U64}
    (least : validate.spray.earliest im.initial_events.deref = ok first) : SprayTable im plan (cutTime first) x := by
  obtain ⟨net, runtime, made, sprayer⟩ := new_runtime has run
  refine ⟨net, by rw [sprayer]; rfl, fun feedback => feedback_start woven has feedback (valid feedback) few run least, fun _ => ?_⟩
  obtain ⟨inv, caches, dense, size, off⟩ := runtime_flows few made
  refine ⟨fun _ eq => ?_, fun plan' _ is eq => ?_, Remembers.start (plan := plan) (by rw [net]; exact has) sprayer (AdaptiveProof.Initial.load_rows.1 made)⟩
  · cases sprayer.symm.trans eq; exact inv
  · cases sprayer.symm.trans eq
    cases has.symm.trans (net ▸ is)
    exact ⟨_, caches, dense, size, rfl, fun i f c m _ atC _ on => by rw [off c (List.mem_of_getElem? atC)] at on; cases on⟩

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
theorem first_held {mode : scalar.ObservationMode} {x : scalar.TransitionState} (has : im.spray = some plan) (few : plan.packet_choices.val.length ≤ 2 ^ 30)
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

end DispatchProof.OnSpec
