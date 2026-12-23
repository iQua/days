import Proof.Dispatch.OnSpec.SprayModes

/-! # Steps of the sprayer that the specification refuses

Three theorems refuse the whole call (`¬ SprayCall`): it draws nothing although a sprayed packet enters (S3), it ignores the congestion that its packet
tells of (S4), or it stores a reply without the choice of the packet that the reply answers (S5).

The theorems of S1 and S2 refuse less. `data_not_copied`, `other_choice_refused` and `other_reply_refused` say that a choice is no *copy*, and
`free_install_refused` and `other_note_refused` say the same of one step and of a congestion note. They do not refuse the call, because a call may draw a
choice for any packet that has none: `SprayStep.injects` does not say which packets a call injects, or in which order. `first_choice_refused` is about the
choices before the first call. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime
open SprayProof SpraySpec
open Model Completion SwitchArm Assembly Start
open HostArm (sprays)
open StoreProof (StoreInv)

variable {HeapT M A Y : Type} {im : image.SimulationImage} {plan : spray.SprayImage} {x y z : scalar.TransitionState} {node : image.NodeDescriptor}
  {a : event.PayloadId} {packet reply : image.PacketDescriptor} {value : U32}

/-! ## S1. A copy without the packet that it answers -/

/-- A data packet gets no copy of a choice. So an engine that gives each data packet the path 0 does not meet the specification by copies. -/
theorem data_not_copied (data : HostArm.forward reply.kind = true) : ¬ CopyFor x node a packet reply value := fun h => by
  have := h.answers.2; rw [data] at this; cases this

/-- A reply gets no other choice than the one of the packet of the event. -/
theorem other_choice_refused {event : image.PacketDescriptor} (there : x.packet a = ok (.Ok event)) (other : choiceNow x event.id ≠ some value) :
    ¬ CopyFor x node a packet reply value := fun h => by
  cases Completion.same (there.symm.trans h.there)
  exact other h.had

theorem NextNumber.same {p q : event.PayloadId} (one : NextNumber x node p) (two : NextNumber x node q) : p = q := by
  obtain ⟨state, back, count, read, many, number⟩ := one
  obtain ⟨state', back', count', read', many', number'⟩ := two
  cases Completion.same (read.symm.trans read')
  cases Completion.same (many.symm.trans many')
  exact Option.some.inj (Completion.same (number.symm.trans number'))

/-- A packet with another number than the next one of the host is not the reply. -/
theorem other_reply_refused {p : event.PayloadId} (next : NextNumber x node p) (other : reply.id ≠ p) : ¬ CopyFor x node a packet reply value := by
  exact fun h => other (h.number.same next)

/-- Before the first call only the image gives choices. -/
theorem first_choice_refused {d : Driver A Rust Y} {x : Rust} {log : List (Visit HeapT M Rust)} {p : event.PayloadId}
    (new : ⟨p, value⟩ ∉ plan.packet_choices.val) : ¬ ChoiceOf d im plan x log 0 p value := by
  intro h
  cases h with
  | image mem => exact new mem
  | drawn before => exact absurd before (Nat.not_lt_zero _)
  | copied before => exact absurd before (Nat.not_lt_zero _)

/-! ## S2. A choice that no reply may get -/

/-- To give the packet `p` a choice that `asks` permits for no reply with this number is no step that leaves the flows as they are. -/
theorem free_install_refused {now : U64} {asks : Asks} {runtime : scalar.SprayRuntime} {p : event.PayloadId} (sprayer : x.spray = some runtime)
    (inv : StoreInv choiceOf runtime.packets) (none' : ¬ Held x p value) (run : scalar.TransitionState.install_spray_choice x p value = ok y)
    (gets : Held y p value) (free : ∀ reply, reply.id = p → ¬ asks reply value) : ¬ Passes now asks x y := by
  intro h
  cases h with
  | same eq => exact none' (by unfold Held choiceNow at gets ⊢; rw [← eq]; exact gets)
  | drops payload _ drop => exact none' ((dropped_held sprayer inv drop).2 p value gets)
  | copies reply v asked _ copy =>
    rcases (copied_held sprayer inv copy).2 p value gets with old | ⟨is, rfl⟩
    · exact none' old
    · exact free reply is asked

/-- **No flow hears of congestion on a path that the packet of the event did not take**, and no other flow than the one of this packet hears of it. -/
theorem other_note_refused {arrived : image.PacketDescriptor} {flow : event.FlowId} (there : x.packet a = ok (.Ok arrived))
    (other : ¬ Congested arrived ∨ choiceNow x arrived.id ≠ some value ∨ flow ≠ arrived.flow) : ¬ (Permits x node a).note flow value := by
  rintro ⟨packet, is, tells, had, eq⟩
  cases Completion.same (there.symm.trans is)
  exact other.elim (· tells) (·.elim (· had) (· eq))

/-! ## S3. A call that draws nothing -/

/-- Each flow has counted at least as many choices in `y` as in `x`. -/
def Counted (x y : scalar.TransitionState) : Prop :=
  ∀ flow f, entryNow x flow = some f → ∃ f', entryNow y flow = some f' ∧ f.send_ordinal.val ≤ f'.send_ordinal.val

theorem SameCounts.counted (h : SameCounts x y) : Counted x y := by
  intro flow f here
  have := h flow
  rw [here, Option.map_some] at this
  obtain ⟨f', is, eq⟩ := Option.map_eq_some_iff.mp this
  exact ⟨f', is, by rw [eq]⟩

/-- The specification counts each choice that it draws. -/
theorem next_counts {now : Nat} {f : spray.SprayFlowState} {v : Nat} {s : FeedbackState} (next : nextChoice im plan now f = some (v, s)) :
    s.sendOrdinal = f.send_ordinal.val + 1 := by
  unfold nextChoice at next
  have one : ∀ {o : Option (Nat × Nat)} (_ : ∀ b, o = some b → b.2 = f.send_ordinal.val + 1),
      o.map (fun a => (a.1, { stateOf f with sendOrdinal := a.2 })) = some (v, s) → s.sendOrdinal = f.send_ordinal.val + 1 := by
    intro o counts next
    obtain ⟨b, eq, is⟩ := Option.map_eq_some_iff.mp next
    cases is
    exact counts b eq
  cases mode : plan.config.mode <;> simp only [mode] at next
  · obtain ⟨m, _, next⟩ := Option.bind_eq_some_iff.mp next
    exact one (fun b eq => by unfold selectRandom at eq; split at eq <;> cases eq; rfl) next
  · obtain ⟨m, _, next⟩ := Option.bind_eq_some_iff.mp next
    exact one (fun b eq => by unfold selectPermute at eq; split at eq <;> cases eq; rfl) next
  · exact one (fun b eq => by unfold selectEcmp at eq; split at eq <;> cases eq; rfl) next
  · unfold selectFeedback at next
    split at next
    · cases next
    dsimp only at next
    split at next
    · split at next <;> cases next
      rfl
    · split at next
      · cases next
      · split at next <;> cases next
        rfl

theorem Draw.counts {now : Nat} {flow : event.FlowId} {p : event.PayloadId} {f f' : spray.SprayFlowState} (draw : Draw im plan now x y flow p f f' value) :
    f'.send_ordinal.val = f.send_ordinal.val + 1 := next_counts draw.spec

theorem Draw.counted {now : Nat} {flow : event.FlowId} {p : event.PayloadId} {f f' : spray.SprayFlowState} (draw : Draw im plan now x y flow p f f' value) :
    Counted x y := by
  intro other g here
  by_cases eq : UScalar.cast .Usize other = UScalar.cast .Usize flow
  · have same : ∀ z, entryNow z other = entryNow z flow := fun z => by unfold entryNow; rw [eq]
    rw [same, draw.was] at here
    cases here
    exact ⟨f', by rw [same, draw.is], by rw [draw.counts]; omega⟩
  · exact ⟨g, by rw [draw.others other eq, here], le_rfl⟩

theorem SprayStep.counted {now : U64} {asks : Asks} (h : SprayStep im plan now asks x y) : Counted x y := by
  have still : (∀ flow, entryNow y flow = entryNow x flow) → Counted x y := fun all flow f here => ⟨f, by rw [all, here], le_rfl⟩
  cases h with
  | rests all => exact still all
  | injects packet r run does =>
    cases does with
    | rests _ all => exact still all
    | draws f f' value draw => exact draw.counted
    | refuses f was spec counts _ e => exact counts.counted
  | notes flow value r _ run learns ignores =>
    by_cases mode : plan.config.mode = .Feedback
    · cases learns mode with
      | rests _ all => exact still all
      | refuses _ _ _ counts _ => exact counts.counted
      | learns f f' was is aims spec others =>
        have count : f'.send_ordinal = f.send_ordinal := by
          unfold onMarkedFeedback at spec
          split at spec
          · cases spec
          · exact (UScalar.eq_of_val_eq (congrArg FeedbackState.sendOrdinal (Option.some.inj spec))).symm
        exact (SameCounts.one was is count others).counted
    · exact still fun _ => by rw [(ignores mode).2]

theorem SpraySteps.counted {now : U64} {asks : Asks} (h : SpraySteps im plan now asks x y) : Counted x y := by
  induction h with
  | refl => exact fun _ f here => ⟨f, here, le_rfl⟩
  | step _ _ does ih =>
    intro flow f here
    obtain ⟨g, there, le⟩ := ih flow f here
    obtain ⟨g', after, le'⟩ := does.counted flow g there
    exact ⟨g', after, le.trans le'⟩

/-- After a call that injects a packet the sprayer is another one: the flow of the packet has counted one more choice. -/
theorem Enters.changes {now : U64} {asks : Asks} (h : Enters im plan now asks packet x y) : y.spray ≠ x.spray := by
  obtain ⟨z, w, f, f', value, rests, _, draw, rest⟩ := h
  intro eq
  obtain ⟨g, after, le⟩ := rest.counted _ _ draw.is
  have same : entryNow y packet.flow = some f := by rw [← draw.was]; unfold entryNow; rw [eq, rests.2]
  cases after.symm.trans same
  rw [draw.counts] at le
  omega

/-- **A call that leaves the sprayer as it is, although a sprayed packet without a choice enters at its source, is no call of a run.** -/
theorem idle_entry_refused {d : Driver A Rust Y} {z : Rust} {visit : Visit HeapT M Rust} (there : z.packet visit.parent.payload = ok (.Ok packet))
    (sprayed : sprays im packet = true) (none' : choiceNow z packet.id = none) (idle : visit.shown.spray = z.spray) :
    ¬ SprayCall d im plan z visit node .HostPacketArrival :=
  fun call => (call.enters rfl packet there sprayed none').changes idle

/-! ## S4. A congestion note that is missing -/

/-- A draw keeps the blocked values of its flow. -/
theorem next_blocks {now : Nat} {f : spray.SprayFlowState} {v : Nat} {s : FeedbackState} (next : nextChoice im plan now f = some (v, s)) {u : Nat}
    (blocked : now < (stateOf f).blockedUntil u) : s.blockedUntil u = (stateOf f).blockedUntil u := by
  unfold nextChoice at next
  have one : ∀ {o : Option (Nat × Nat)}, o.map (fun a => (a.1, { stateOf f with sendOrdinal := a.2 })) = some (v, s) →
      s.blockedUntil u = (stateOf f).blockedUntil u := by
    intro o next
    obtain ⟨b, _, is⟩ := Option.map_eq_some_iff.mp next
    cases is; rfl
  have expired : expirePenalties now (stateOf f).blockedUntil u = (stateOf f).blockedUntil u := by
    unfold expirePenalties; rw [ite_eq_right (by omega)]
  cases mode : plan.config.mode <;> simp only [mode] at next
  · obtain ⟨m, _, next⟩ := Option.bind_eq_some_iff.mp next; exact one next
  · obtain ⟨m, _, next⟩ := Option.bind_eq_some_iff.mp next; exact one next
  · exact one next
  · unfold selectFeedback at next
    split at next
    · cases next
    dsimp only at next
    split at next
    · split at next <;> cases next
      exact expired
    · split at next
      · cases next
      · split at next <;> cases next
        exact expired

/-- The flow does not take the path of `v` before the time `n`. -/
def Avoids (n v : Nat) (flow : event.FlowId) (x : scalar.TransitionState) : Prop := ∃ f, entryNow x flow = some f ∧ n ≤ (stateOf f).blockedUntil v

theorem SprayStep.keeps {now : U64} {asks : Asks} (h : SprayStep im plan now asks x y) : KeepsBlocks now.val x y := by
  have still : (∀ flow, entryNow y flow = entryNow x flow) → KeepsBlocks now.val x y := fun all flow f f' v was is _ => by
    cases was.symm.trans ((all flow).symm.trans is); exact le_rfl
  cases h with
  | rests all => exact still all
  | injects packet r run does =>
    cases does with
    | rests _ all => exact still all
    | draws f f' value draw => exact .one draw.was draw.is (fun v blocked => (next_blocks draw.spec blocked).ge) draw.others
    | refuses _ _ _ _ blocks => exact blocks
  | notes flow value r _ run learns ignores =>
    by_cases mode : plan.config.mode = .Feedback
    · cases learns mode with
      | rests _ all => exact still all
      | refuses _ _ _ _ blocks => exact blocks
      | learns f f' was is aims spec others =>
        refine .one was is (fun v blocked => ?_) others
        unfold onMarkedFeedback at spec
        split at spec
        · cases spec
        have eq := congrFun (congrArg FeedbackState.blockedUntil (Option.some.inj spec)) v
        dsimp only at eq
        have stays : expirePenalties now.val (stateOf f).blockedUntil v = (stateOf f).blockedUntil v := by
          unfold expirePenalties; rw [ite_eq_right (by omega)]
        rw [← eq, stays]
        split
        · exact le_max_left _ _
        · exact le_rfl
    · exact still fun _ => by rw [(ignores mode).2]

theorem SpraySteps.avoids {now : U64} {asks : Asks} {n v : Nat} {flow : event.FlowId} (later : now.val < n) (h : SpraySteps im plan now asks x y)
    (had : Avoids n v flow x) : Avoids n v flow y := by
  induction h with
  | refl => exact had
  | step _ _ does ih =>
    obtain ⟨f, there, le⟩ := ih
    obtain ⟨g, after, _⟩ := does.counted flow f there
    exact ⟨g, after, le.trans (does.keeps flow f g v there after (by omega))⟩

/-- After a call that notes congestion the flow avoids the path for the hold time. -/
theorem Hears.avoids {now : U64} {asks : Asks} (feedback : plan.config.mode = .Feedback) (h : Hears im plan now asks packet value x y) :
    Avoids (now.val + plan.config.hold_ns.val) value.val packet.flow y := by
  obtain ⟨z, w, _, _, learns, _, rest⟩ := h
  obtain ⟨f, f', was, is, spec⟩ := learns feedback
  unfold onMarkedFeedback at spec
  split at spec
  · cases spec
  rename_i fits
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at fits
  refine rest.avoids (by omega) ⟨f', is, ?_⟩
  have eq := congrFun (congrArg FeedbackState.blockedUntil (Option.some.inj spec)) value.val
  dsimp only at eq
  rw [← eq, ite_eq_left rfl]
  exact le_max_right _ _

/-- **A call that ignores the congestion that its packet tells of is no call of a run in the mode `Feedback`**: after the call the flow of the packet
    could still take the marked path before the end of the hold time. -/
theorem ignored_note_refused {d : Driver A Rust Y} {z : Rust} {visit : Visit HeapT M Rust} (feedback : plan.config.mode = .Feedback)
    (there : z.packet visit.parent.payload = ok (.Ok packet)) (heeds : Heeds z packet) (had : choiceNow z packet.id = some value)
    (sprayed : ∃ g, entryOf plan packet.flow = some g ∧ g.routed = true)
    (ignored : ¬ Avoids (visit.parent.key.time_ns.val + plan.config.hold_ns.val) value.val packet.flow visit.shown) :
    ¬ SprayCall d im plan z visit node .HostRemoteArrival :=
  fun call => ignored ((call.hears rfl packet value there heeds had sprayed).avoids feedback)

/-! ## S5. A reply without the choice -/

/-- **A reply that does not have the choice of the data packet after the call is no reply of a run.** `p` is the number of the reply, the next one of the host. -/
theorem uncopied_reply_refused {d : Driver A Rust Y} {z : Rust} {visit : Visit HeapT M Rust} {p : event.PayloadId}
    (there : z.packet visit.parent.payload = ok (.Ok packet)) (replies : Replies z node visit.parent packet) (had : choiceNow z packet.id = some value)
    (next : NextNumber z node p) (uncopied : choiceNow visit.shown p ≠ some value) : ¬ SprayCall d im plan z visit node .HostRemoteArrival := by
  intro call
  obtain ⟨reply, _, _, _, number, _, _, _, has⟩ := call.answers rfl packet value there replies had
  exact uncopied (number.same next ▸ has)

end DispatchProof.OnSpec
