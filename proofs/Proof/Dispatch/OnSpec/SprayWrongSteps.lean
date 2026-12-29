import Proof.Dispatch.OnSpec.SprayModes

/-! # Calls that the specification of the sprayer refuses

Each theorem of S1, S3, S4, S5 and S6 refuses the whole call (`¬ SprayCall`). The call copies a choice to a data packet, or gives a reply another choice than
the one of the packet that it answers, or gives a choice to another packet than the reply (S1). It draws nothing although a sprayed packet enters (S3), it
ignores the congestion that its packet tells of (S4), or it stores a reply without the choice (S5). It draws once more than it sends packets, for example for
the reply, it gives a choice to a packet that it neither sends nor makes as a reply, or it draws in another order (S6).

`other_choice_refused` and `other_reply_refused` speak of calls that send no data packet for the first time. `other_place_refused` speaks of the modes
`Random`, `Permute` and `Ecmp`. In the mode `Feedback` no theorem refuses a call that gives two packets the values of each other.

The theorems of S2 refuse one step or one note, and not the call. `first_choice_refused` is about the choices before the first call. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open SprayProof SpraySpec
open Model Completion SwitchArm Assembly Start
open HostArm (sprays)
open StoreProof (StoreInv)

variable {HeapT M A Y : Type} {im : image.SimulationImage} {plan : spray.SprayImage} {x y z : scalar.TransitionState} {node : image.NodeDescriptor}
  {a : event.PayloadId} {packet reply : image.PacketDescriptor} {value : U32}

/-! ## S1. A choice that is no copy for the reply -/

variable {d : Driver A Rust Y} {visit : Visit HeapT M Rust} {handler : model.TransitionHandler} {frame : Frame Rows} {flow : event.FlowId}
  {f g : spray.SprayFlowState}

/-- **What a call counts.** Each sprayed flow counts one ordinal for each packet that the call sends for the first time, and each other flow counts none. -/
theorem SprayCall.counts (call : SprayCall d im plan z visit node handler frame) (here : entryNow z flow = some f) (there : entryNow visit.shown flow = some g) :
    g.send_ordinal.val = f.send_ordinal.val +
      if f.routed = true then turns flow (firstSent frame.parent frame.result.observedPackets) else 0 := by
  obtain ⟨w, ps, same, _, _, _, draws, eq⟩ := call.order
  obtain ⟨f₀, at', ordinal, aims⟩ := same.entry here
  obtain ⟨g', now', _, count⟩ := draws.counts at'
  cases there.symm.trans now'
  rw [count, eq, ordinal, (aim_parts aims).1]

/-- **A data packet draws its choice, and no copy takes the place of the draw.** If a call sends a packet of a sprayed flow for the first time and the flow
    counts no draw, it is no call of a run. So an engine that gives each data packet the path 0 without a draw does not meet the specification. -/
theorem data_not_copied (here : entryNow z flow = some f) (routed : f.routed = true) (there : entryNow visit.shown flow = some g)
    (sends : 0 < turns flow (firstSent frame.parent frame.result.observedPackets)) (still : g.send_ordinal = f.send_ordinal) :
    ¬ SprayCall d im plan z visit node handler frame := fun call => by
  have := call.counts here there
  rw [ite_eq_left routed, still] at this
  omega

theorem NextNumber.same {p q : event.PayloadId} (one : NextNumber x node p) (two : NextNumber x node q) : p = q := by
  obtain ⟨state, back, count, read, many, number⟩ := one
  obtain ⟨state', back', count', read', many', number'⟩ := two
  cases Completion.same (read.symm.trans read')
  cases Completion.same (many.symm.trans many')
  exact Option.some.inj (Completion.same (number.symm.trans number'))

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

/-- **Where a new choice of one step comes from**: the step copies it, or a flow counts a draw. -/
theorem SprayStep.source {now : U64} {asks : Asks} {p : event.PayloadId} (woven : Woven im plan) (has : im.spray = some plan)
    (table : SprayTable im plan now.val x) (h : SprayStep im plan now asks x y) (gets : Held y p value) : Held x p value ∨ (∃ reply, reply.id = p ∧ asks reply value) ∨
      ∃ flow f f', entryNow x flow = some f ∧ entryNow y flow = some f' ∧ f.send_ordinal.val < f'.send_ordinal.val := by
  obtain ⟨runtime, sprayer, inv⟩ := table.choices
  cases h with
  | rests _ call =>
    cases call with
    | same eq => left; unfold Held choiceNow at gets ⊢; rw [eq] at gets; exact gets
    | drops payload _ run => exact .inl ((dropped_held sprayer inv run).2 _ _ gets)
    | copies reply v asked _ run =>
      rcases (copied_held sprayer inv run).2 _ _ gets with old | ⟨is, rfl⟩
      · exact .inl old
      · exact .inr (.inl ⟨reply, is, asked⟩)
  | injects packet r run =>
    have drawn : Held x p value ∨ packet.id = p ∧ r = .Ok () ∧ ∃ f f', Draw im plan now.val x y packet.flow p f f' value := by
      by_cases mode : plan.config.mode = .Feedback
      · exact (feedback_held (table.feedback mode) has mode run gets).imp_right fun ⟨is, ok', f, f', selected⟩ => ⟨is, ok', f, f', selected.draw mode⟩
      · exact (other_injected table woven has mode run).2.2 _ _ gets
    exact drawn.imp_right fun ⟨_, _, f, f', draw⟩ => .inr ⟨_, f, f', draw.was, draw.is, by rw [draw.counts]; omega⟩
  | notes flow v r _ run => exact .inl (noted_held sprayer run gets)

/-- If no flow counts a draw, each new choice is a copy. -/
theorem SpraySteps.copied {now : U64} {asks : Asks} {p : event.PayloadId} (woven : Woven im plan) (has : im.spray = some plan) (h : SpraySteps im plan now asks x y)
    (counts : SameCounts x y) (new : ¬ Held x p value) (gets : Held y p value) : ∃ reply, reply.id = p ∧ asks reply value := by
  induction h with
  | refl => exact absurd gets new
  | @step u y before table does ih =>
    have back : ∀ {flow f'}, entryNow y flow = some f' → ∃ f u', entryNow x flow = some f ∧ entryNow u flow = some u' ∧
        f.send_ordinal = f'.send_ordinal ∧ f.send_ordinal.val ≤ u'.send_ordinal.val := by
      intro flow f' there
      have := counts flow
      rw [there, Option.map_some] at this
      obtain ⟨f, here, eq⟩ := Option.map_eq_some_iff.mp this.symm
      obtain ⟨u', mid, le⟩ := before.counted flow f here
      exact ⟨f, u', here, mid, eq, le⟩
    rcases does.source woven has table gets with old | copy | ⟨flow, f, f', was, is, less⟩
    · refine ih (fun flow => ?_) old
      cases mid : entryNow u flow with
      | none =>
        cases here : entryNow x flow with
        | none => rfl
        | some f => obtain ⟨_, there, _⟩ := before.counted flow f here; cases mid.symm.trans there
      | some u' =>
        obtain ⟨f', there, le'⟩ := does.counted flow u' mid
        obtain ⟨f, u'', here, mid', eq, le⟩ := back there
        cases mid.symm.trans mid'
        rw [here, Option.map_some, Option.map_some]
        exact congrArg some (UScalar.eq_of_val_eq (by rw [eq] at le ⊢; omega))
    · exact copy
    · obtain ⟨f₀, u', _, mid, eq, le⟩ := back is
      cases was.symm.trans mid
      rw [eq] at le; omega

/-- **If a call sends no data packet for the first time, each new choice is a copy**, and it goes to the reply. -/
theorem SprayCall.copied (call : SprayCall d im plan z visit node handler frame) (woven : Woven im plan) (has : im.spray = some plan) {p : event.PayloadId}
    (silent : firstSent frame.parent frame.result.observedPackets = []) (new : ¬ Held z p value) (gets : Held visit.shown p value) :
    ∃ packet reply, reply.id = p ∧ CopyFor z node visit.parent.payload packet reply value := by
  obtain ⟨w, ps, same, _, _, _, draws, eq⟩ := call.order
  rw [silent, List.map_eq_nil_iff] at eq
  subst eq
  obtain ⟨reply, is, packet, copy⟩ := call.steps.copied woven has (fun flow => by
    have eq := congrArg (Option.map Prod.fst) (same flow)
    rw [Option.map_map, Option.map_map] at eq
    rw [show entryNow visit.shown flow = entryNow w flow by unfold entryNow; rw [show visit.shown.spray = w.spray from draws]]
    exact eq) new gets
  exact ⟨packet, reply, is, copy⟩

/-- **A reply gets no other choice than the one of the packet of the event.** The call sends no data packet for the first time, and after it the packet `p` has
    a new choice that the packet of the event did not have. -/
theorem other_choice_refused (woven : Woven im plan) (has : im.spray = some plan) {arrived : image.PacketDescriptor} {p : event.PayloadId}
    (silent : firstSent frame.parent frame.result.observedPackets = []) (new : ¬ Held z p value) (gets : Held visit.shown p value)
    (there : z.packet visit.parent.payload = ok (.Ok arrived)) (other : choiceNow z arrived.id ≠ some value) :
    ¬ SprayCall d im plan z visit node handler frame := fun call => by
  obtain ⟨packet, reply, _, copy⟩ := call.copied woven has silent new gets
  cases Completion.same (there.symm.trans copy.there)
  exact other copy.had

/-- **No other packet than the reply gets a choice.** The call sends no data packet for the first time, `q` is the next packet number of the host, and after the
    call another packet has a new choice. -/
theorem other_reply_refused (woven : Woven im plan) (has : im.spray = some plan) {p q : event.PayloadId}
    (silent : firstSent frame.parent frame.result.observedPackets = []) (new : ¬ Held z p value) (gets : Held visit.shown p value)
    (next : NextNumber z node q) (other : p ≠ q) : ¬ SprayCall d im plan z visit node handler frame := fun call => by
  obtain ⟨packet, reply, rfl, copy⟩ := call.copied woven has silent new gets
  exact other (copy.number.same next)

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
theorem idle_entry_refused (there : z.packet visit.parent.payload = ok (.Ok packet))
    (data : HostArm.forward packet.kind = true) (sprayed : sprays im packet = true) (none' : choiceNow z packet.id = none) (idle : visit.shown.spray = z.spray) :
    ¬ SprayCall d im plan z visit node .HostPacketArrival frame :=
  fun call => (call.enters rfl packet there data sprayed none').changes idle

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
theorem ignored_note_refused (feedback : plan.config.mode = .Feedback)
    (there : z.packet visit.parent.payload = ok (.Ok packet)) (heeds : ActsOn z packet) (had : choiceNow z packet.id = some value)
    (sprayed : ∃ g, entryOf plan packet.flow = some g ∧ g.routed = true)
    (ignored : ¬ Avoids (visit.parent.key.time_ns.val + plan.config.hold_ns.val) value.val packet.flow visit.shown) :
    ¬ SprayCall d im plan z visit node .HostRemoteArrival frame :=
  fun call => ignored ((call.hears rfl packet value there heeds had sprayed).avoids feedback)

/-! ## S5. A reply without the choice -/

/-- **A reply that does not have the choice of the data packet after the call is no reply of a run.** `p` is the number of the reply, the next one of the host. -/
theorem uncopied_reply_refused {p : event.PayloadId}
    (there : z.packet visit.parent.payload = ok (.Ok packet)) (replies : Replies z node packet) (had : choiceNow z packet.id = some value)
    (next : NextNumber z node p) (uncopied : choiceNow visit.shown p ≠ some value) : ¬ SprayCall d im plan z visit node .HostRemoteArrival frame := by
  intro call
  obtain ⟨reply, _, _, _, number, _, _, _, has⟩ := call.answers rfl packet value there replies had
  exact uncopied (number.same next ▸ has)

/-! ## S6. A draw too many, and draws in another order -/

/-- **A call that counts more draws for a flow than it sends packets of the flow for the first time is no call of a run.** So it draws no choice for a packet
    that it does not send, and none for its reply. -/
theorem extra_draw_refused (here : entryNow z flow = some f) (there : entryNow visit.shown flow = some g)
    (more : f.send_ordinal.val + turns flow (firstSent frame.parent frame.result.observedPackets) < g.send_ordinal.val) :
    ¬ SprayCall d im plan z visit node handler frame := fun call => by
  have := call.counts here there
  split at this <;> omega

/-- **One more draw after a call of a run gives no call of a run**, for any packet, also for the reply that the call has just stored. `y` is the state after the
    additional draw. -/
theorem second_draw_refused (call : SprayCall d im plan z visit node handler frame) {now : Nat} {p : event.PayloadId} {f₀ f' : spray.SprayFlowState}
    (here : entryNow z flow = some f) (draw : Draw im plan now visit.shown y flow p f₀ f' value) :
    ¬ SprayCall d im plan z { visit with shown := y } node handler frame := fun again => by
  have one := call.counts here draw.was
  have two := again.counts here draw.is
  rw [draw.counts, one] at two
  omega

/-- **No packet gets a choice without a reason.** The packet `p` had no choice, the call does not send it for the first time, and it is no reply in the record of
    the call. If it has a choice after the call, this is no call of a run. This holds in each mode, also for a call that sends data. -/
theorem free_choice_refused {p : event.PayloadId} (new : drawnFor z p = none) (gets : drawnFor visit.shown p ≠ none)
    (unsent : ∀ q ∈ firstSent frame.parent frame.result.observedPackets, q.id ≠ p.val)
    (unasked : ∀ q ∈ frame.result.observedPackets, q.kind = .feedback → q.id ≠ p.val) : ¬ SprayCall d im plan z visit node handler frame := fun call => by
  obtain ⟨w, ps, _, noted, _, _, draws, eq⟩ := call.order
  rw [draws.keeps fun d mem is => unsent _ (eq ▸ List.mem_map_of_mem mem) (congrArg UScalar.val is).symm] at gets
  rcases noted p gets with old | ⟨q, mem, is, reply⟩
  · exact old new
  · exact unasked q mem reply is

/-- **Each packet has the choice of its own place.** The packet `p` is the number `i` of the packets that the call sends for the first time, and its choice after
    the call is not the one of the specification for the ordinal of the flow plus the number of earlier packets of the flow. So a call that sends two packets
    of a flow and draws for the second one first is no call of a run, if the two values differ. -/
theorem other_place_refused (mode : plan.config.mode ≠ .Feedback) (here : entryNow z flow = some f) (routed : f.routed = true) {i : Nat} {q : PacketDescriptor}
    {p : event.PayloadId} (sends : (firstSent frame.parent frame.result.observedPackets)[i]? = some q) (is : q.id = p.val) (own : q.flow = flow.val)
    (other : ∀ value, drawnFor visit.shown p = some value →
      ¬ Selects im plan f (f.send_ordinal.val + turns flow ((firstSent frame.parent frame.result.observedPackets).take i)) value.val) :
    ¬ SprayCall d im plan z visit node handler frame := fun call => by
  obtain ⟨w, ps, same, _, _, distinct, draws, eq⟩ := call.order
  rw [← eq, List.getElem?_map] at sends
  obtain ⟨d', there, rfl⟩ := Option.map_eq_some_iff.mp sends
  obtain rfl : d'.id = p := UScalar.eq_of_val_eq is
  obtain rfl : d'.flow = flow := UScalar.eq_of_val_eq own
  obtain ⟨f₀, at', ordinal, aims⟩ := same.entry here
  obtain ⟨value, drawn, selects⟩ := draws.place mode distinct i d' there f₀ at' ((aim_parts aims).1.trans routed)
  refine other value drawn ?_
  rw [← eq, ← List.map_take, ← ordinal]
  exact selects.aimed aims.symm

end DispatchProof.OnSpec
