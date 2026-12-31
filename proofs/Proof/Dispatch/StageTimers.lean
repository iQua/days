import Proof.Dispatch.StageStarts
import Proof.Dispatch.Exchange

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
    (silentDue : ∀ token due, image.tickSenders.lookup (image.packetIdentity e.payload).flow = some (.falcon token due) →
      ((due n r.nextState).map (max e.key.timeNs)).filter (· ≤ image.stopTimeNs) = none)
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
  rw [ite_eq_left ⟨host, kind, feedback⟩]
  rw [sent]
  have older : image.armedTimer n st (image.packetIdentity e.payload).flow = r.supersededTimer := by
    unfold SimulationImage.armedTimer; rw [armed]; exact silent.symm
  have newer : image.armedTimer n r.nextState (image.packetIdentity e.payload).flow = none := by
    unfold SimulationImage.armedTimer; rw [armed]; exact quiet
  obtain ⟨from', maps⟩ := emits_rung (a := a) (seq := seq) (ops := ops)
  rw [older, newer]
  simp only [Option.isSome_none, Bool.false_eq_true, if_false]
  refine ⟨?_, ?_, ?_⟩
  · have strict : ∀ child ∈ (emits a seq ops).filter fun child => child.kind == .retransmissionTimeout,
        e.key.timeNs < child.key.timeNs := by
      intro child mem
      obtain ⟨o, inside, i, timer, rfl⟩ := from' child mem
      rw [time]; exact (each o inside timer).2.1
    split
    · rename_i token due sender
      exact ⟨by rw [silentDue _ _ sender]; rfl, fun x hx => .inl (strict x hx)⟩
    · exact strict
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

/-- With one entry for each flow, the search finds exactly the entries of the list. -/
private theorem lookup_iff {k : Nat} {v : ArmedTimer} : ∀ {l : List (Nat × ArmedTimer)}, (l.map (·.1)).Nodup →
    (l.lookup k = some v ↔ (k, v) ∈ l)
  | [], _ => by simp
  | (k', v') :: l, sole => by
    simp only [List.map_cons, List.nodup_cons] at sole
    rw [List.lookup_cons, List.mem_cons]
    by_cases eq : k = k'
    · subst eq
      simp only [beq_self_eq_true]
      refine ⟨fun is => .inl (by cases is; rfl), fun is => is.elim (fun is => by cases is; rfl) fun is => ?_⟩
      exact absurd (List.mem_map.mpr ⟨_, is, rfl⟩) sole.1
    · rw [show (k == k') = false from by simpa using eq]
      simp only [Prod.mk.injEq, eq, false_and, false_or]
      exact lookup_iff sole.2

/-- **Feedback whose call may start stages.** `mid` are the timers of the host after the feedback did `ops1`, and `new`
    those of the senders that start with `ops2`. New timers come only after feedback that leaves its own flow
    without a timer (`done`). -/
theorem starting_effect {image : SimulationImage (family (Role Kept))} (armed : image.armedTimers = armedTimers)
    {n : NodeDescriptor} {e : Event} {st : RoleState (family (Role Kept)) n.kind}
    {r : TransitionResult (family (Role Kept)) n.kind} {a : Raw} {seq : Nat} {ops1 ops2 : List scalar.ChildEmission}
    {mid new : List (Nat × ArmedTimer)}
    (target : ¬OrdinaryTimer image (image.packetIdentity e.payload).flow → e.target = a.target.val)
    (host : n.kind = .host) (owner : n.id = a.target.val) (time : e.key.timeNs = a.key.time_ns.val)
    (kind : e.kind = .remoteArrival) (feedback : (image.packetIdentity e.payload).kind = .feedback)
    (same : besides (image.packetIdentity e.payload).flow mid = besides (image.packetIdentity e.payload).flow (armedAt st))
    (timers : (armedAt r.nextState).Perm (mid ++ new)) (sole : ((armedAt r.nextState).map (·.1)).Nodup)
    (apart : ∀ entry ∈ new, entry.1 ≠ (image.packetIdentity e.payload).flow)
    (sent : r.children = emits a seq (ops1 ++ ops2))
    (tells : (ops2.filter alarming).map (armedBy fun p => (image.packetIdentity p).flow) = new)
    (each : ∀ o ∈ ops2, o.kind = .RetransmissionTimeout → o.target = a.target ∧ a.key.time_ns.val < o.time_ns.val ∧
      (image.packetIdentity o.payload.val).kind = .data ∧ o.payload.val ∉ st.wireCopies ∧ o.payload.val ∈ r.nextState.serviceQueue ∧
      o.payload.val ∉ initialPayloadIds image ∧ o.payload.val ∉ (armedAt st).map fun entry => entry.2.token.payload)
    (own : Exchange image n st r.nextState (image.packetIdentity e.payload).flow e.key.timeNs ((armedAt st).lookup (image.packetIdentity e.payload).flow)
      (mid.lookup (image.packetIdentity e.payload).flow) r.supersededTimer
      ((emits a seq ops1).filter fun child => child.kind == .retransmissionTimeout))
    (done : new ≠ [] → mid.lookup (image.packetIdentity e.payload).flow = none) : FeedbackTimerEffect image n e st r := by
  have sole' : ((mid ++ new).map (·.1)).Nodup := (timers.map _).nodup_iff.mp sole
  have look : (armedAt r.nextState).lookup (image.packetIdentity e.payload).flow = mid.lookup (image.packetIdentity e.payload).flow := by
    have first : ((mid.map (·.1))).Nodup := by rw [List.map_append] at sole'; exact (List.nodup_append.mp sole').1
    refine Option.ext fun v => ?_
    rw [lookup_iff sole, lookup_iff first, timers.mem_iff, List.mem_append]
    exact ⟨fun is => is.resolve_right fun is => apart _ is rfl, .inl⟩
  by_cases none' : new = []
  · subst none'
    have quiet : ((emits a (seq + ops1.length) ops2).filter fun child => child.kind == .retransmissionTimeout) = [] := by
      refine (List.map_eq_nil_iff (f := fun _ => ())).mp ?_
      rw [(emits_rung (a := a) (seq := seq + ops1.length) (ops := ops2)).2 (fun _ => ()) (fun _ => ()) fun _ _ _ => rfl]
      rw [List.map_eq_nil_iff] at tells ⊢; exact tells
    refine Exchange.effect armed host (fun active => owner.trans (target active).symm) kind feedback ?_ ?_
    · rw [← same]
      have := timers.filter fun entry => entry.1 != (image.packetIdentity e.payload).flow
      rwa [List.append_nil] at this
    · rw [look, sent, emits_append, List.filter_append, quiet, List.append_nil]; exact own
  · have quiet := done none'
    rw [quiet] at own look
    obtain ⟨gone, empty, silentDue⟩ := own.finished
    have silent : ops1.filter alarming = [] := by
      refine (List.map_eq_nil_iff (f := fun _ => ())).mp ?_
      rw [← (emits_rung (a := a) (seq := seq) (ops := ops1)).2 (fun _ => ()) (fun _ => ()) fun _ _ _ => rfl, empty]; rfl
    refine completing_effect armed host owner time kind feedback silentDue gone look same timers sent
      (by rw [List.filter_append, silent, List.nil_append]; exact tells) fun o inside timer => ?_
    rcases List.mem_append.mp inside with inside | inside
    · have : o ∈ ops1.filter alarming := List.mem_filter.mpr ⟨inside, by simp [alarming, timer]⟩
      rw [silent] at this; cases this
    · exact each o inside timer

end DispatchProof.HostArm
