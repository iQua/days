import Proof.Dispatch.StageStarts

/-! # Feedback that ends a stage and arms the timers of others

`FeedbackTimerEffect` says what feedback at a host may do to its retransmission timers. Feedback that ends a stage
releases the timer of its own flow, and may start TCP senders of other stages, which arm theirs. `completing_effect`
proves the effect for such a call, for every transport of the acknowledged flow. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-- The retransmission timers among the events of a plan. -/
theorem emits_rung {a : Raw} {seq : Nat} {ops : List scalar.ChildEmission} :
    (∀ child ∈ (emits a seq ops).filter fun child => child.kind == .retransmissionTimeout,
      ∃ o ∈ ops, ∃ i, o.kind = .RetransmissionTimeout ∧ child = ⟨⟨o.time_ns.val, eventPhase .retransmissionTimeout, a.target.val, i⟩,
        o.target.val, .retransmissionTimeout, o.payload.val, false⟩) ∧
    ∀ {β : Type} (f : Event → β) (g : scalar.ChildEmission → β),
      (∀ o i, o.kind = .RetransmissionTimeout → f ⟨⟨o.time_ns.val, eventPhase .retransmissionTimeout, a.target.val, i⟩,
        o.target.val, .retransmissionTimeout, o.payload.val, false⟩ = g o) →
      ((emits a seq ops).filter fun child => child.kind == .retransmissionTimeout).map f =
        (ops.filter alarming).map g := by
  induction ops generalizing seq with
  | nil => simp [emits]
  | cons o ops ih =>
    obtain ⟨each, maps⟩ := ih (seq := seq + 1)
    have cut : emits a seq (o :: ops) = ⟨⟨o.time_ns.val, eventPhase (kind o.kind), a.target.val, seq⟩, o.target.val, kind o.kind,
        o.payload.val, false⟩ :: emits a (seq + 1) ops := by
      unfold emits
      rw [List.mapIdx_cons]
      simp only [Nat.add_zero, List.cons.injEq, true_and]
      exact List.mapIdx_eq_mapIdx_iff.mpr fun i _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [cut]
    by_cases timer : o.kind = .RetransmissionTimeout
    · refine ⟨fun child mem => ?_, fun f g same' => ?_⟩
      · rw [List.filter_cons_of_pos (by simp [timer, kind])] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨o, List.mem_cons_self .., seq, timer, by simp [timer, kind]⟩
        · obtain ⟨o', inside, i, facts⟩ := each child mem
          exact ⟨o', List.mem_cons_of_mem _ inside, i, facts⟩
      · rw [List.filter_cons_of_pos (by simp [timer, kind]), List.filter_cons_of_pos (by simp [timer, alarming]), List.map_cons, List.map_cons,
          maps f g same', ← same' o seq timer]
        simp [timer, kind]
    · have no : (kind o.kind == EventKind.retransmissionTimeout) = false := by
        cases k : o.kind <;> simp_all [kind]
      refine ⟨fun child mem => ?_, fun f g same' => ?_⟩
      · rw [List.filter_cons_of_neg (by simp [no])] at mem
        obtain ⟨o', inside, i, facts⟩ := each child mem
        exact ⟨o', List.mem_cons_of_mem _ inside, i, facts⟩
      · rw [List.filter_cons_of_neg (by simp [no]), List.filter_cons_of_neg (by unfold alarming; split <;> simp_all), maps f g same']

/-- An armed flow is found. -/
private theorem lookup_none {flow : Nat} {t : ArmedTimer} : ∀ {l : List (Nat × ArmedTimer)}, l.lookup flow = none → (flow, t) ∉ l
  | [], _ => by simp
  | (f, t') :: l, none' => by
    rw [List.lookup_cons] at none'
    split at none'
    · cases none'
    · rename_i other
      intro mem
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq; simp at other
      · exact lookup_none none' mem

/-- **Feedback that ends its flow's stage.** `mid` are the timers of the host after the feedback released the one of its
    flow, and `new` those of the senders that start. Each new timer carries the id of a new segment in the queue. -/
theorem completing_effect {image : SimulationImage (family (Role Kept))} (armed : image.armedTimers = armedTimers)
    {n : NodeDescriptor} {e : Event} {st : RoleState (family (Role Kept)) n.kind}
    {r : TransitionResult (family (Role Kept)) n.kind} {a : Raw} {seq : Nat} {ops : List scalar.ChildEmission}
    {mid new : List (Nat × ArmedTimer)}
    (host : n.kind = .host) (owner : n.id = a.target.val) (time : e.key.timeNs = a.key.time_ns.val)
    (kind : e.kind = .remoteArrival) (feedback : (image.packetIdentity e.payload).kind = .feedback)
    (silent : r.supersededTimer = (armedAt st).lookup (image.packetIdentity e.payload).flow)
    (quiet : (armedAt r.nextState).lookup (image.packetIdentity e.payload).flow = none)
    (same : besides (image.packetIdentity e.payload).flow mid = besides (image.packetIdentity e.payload).flow (armedAt st))
    (timers : (armedAt r.nextState).Perm (mid ++ new)) (sent : r.children = emits a seq ops)
    (tells : (ops.filter alarming).map (armedBy fun p => (image.packetIdentity p).flow) = new)
    (each : ∀ o ∈ ops, o.kind = .RetransmissionTimeout → o.target = a.target ∧ a.key.time_ns.val < o.time_ns.val ∧
      (image.packetIdentity o.payload.val).kind = .data ∧ o.payload.val ∉ st.wireCopies ∧ o.payload.val ∈ r.nextState.serviceQueue ∧
      o.payload.val ∉ initialPayloadIds image ∧ o.payload.val ∉ (armedAt st).map fun entry => entry.2.token.payload) :
    FeedbackTimerEffect image n e st r := by
  unfold FeedbackTimerEffect
  dsimp only
  rw [ite_eq_left ⟨host, kind, feedback⟩, sent]
  have older : image.armedTimer n st (image.packetIdentity e.payload).flow = r.supersededTimer := by
    unfold SimulationImage.armedTimer; rw [armed]; exact silent.symm
  have newer : image.armedTimer n r.nextState (image.packetIdentity e.payload).flow = none := by
    unfold SimulationImage.armedTimer; rw [armed]; exact quiet
  obtain ⟨from', maps⟩ := emits_rung (a := a) (seq := seq) (ops := ops)
  rw [older, newer]
  simp only [Option.isSome_none, Bool.false_eq_true, if_false]
  refine ⟨fun child mem => ?_, ?_, ?_⟩
  · obtain ⟨o, inside, i, timer, rfl⟩ := from' child mem
    rw [time]; exact (each o inside timer).2.1
  · unfold releasedTcpTimersMatch
    rw [armed]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨?_, fun child mem => ?_⟩
    · have tells' := (maps (fun child => ((image.packetIdentity child.payload).flow, ArmedTimer.mk (.tcp child.payload) child.key.timeNs))
        (armedBy fun p => (image.packetIdentity p).flow) fun _ _ _ => rfl).trans tells
      rw [tells']
      have others := timers.filter fun entry => entry.1 != (image.packetIdentity e.payload).flow
      rw [List.filter_append] at others
      have all : new.filter (fun entry => entry.1 != (image.packetIdentity e.payload).flow) = new := by
        refine List.filter_eq_self.mpr fun entry mem => ?_
        by_contra eq
        have eq : entry.1 = (image.packetIdentity e.payload).flow := by simpa using eq
        exact lookup_none (t := entry.2) quiet (eq ▸ timers.mem_iff.mpr (List.mem_append_right _ mem))
      rw [all] at others
      exact others.trans (.of_eq (congrArg (· ++ new) same))
    · obtain ⟨o, inside, i, timer, rfl⟩ := from' child mem
      obtain ⟨target, _, data, wire, queue, first, old⟩ := each o inside timer
      exact ⟨data, ⟨by rw [target, owner], owner.symm, rfl, rfl, rfl, rfl⟩, wire, queue, first, old⟩
  · split
    · rename_i none'
      exact none'.1
    · simp [timerScheduleMatches]

end DispatchProof.HostArm
