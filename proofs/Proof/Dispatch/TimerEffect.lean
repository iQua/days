import Proof.Dispatch.HostCase
import Proof.Dispatch.Armed

/-! # What feedback does to the armed timers of its host

`FeedbackTimerEffect` is the rule of the model: feedback may release the timer of its own
flow, and it may arm a new one. `Swap` says it for one flow. `Clock` is the rule of the
queue pairs (RoCE Go-back-N, HPCC), and `feedback_effect` takes the step of a protocol to
the rule of the model. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **What a call may do to the timer of one flow.** It keeps it, or it releases it and arms
    no timer, or it releases it and arms the same token again at a later time. A TCP sender may also arm a timer with a
    new token, after it released the old one if it had one. The arguments
    are the timers before and after the call, the released one, and the events for new ones. -/
inductive Swap (host now : Nat) (old : Option ArmedTimer) :
    Option ArmedTimer → Option ArmedTimer → List Event → Prop
  | keep : Swap host now old old none []
  | stop : Swap host now old none old []
  | renew {token before : Nat} {child : Event} (was : old = some ⟨.roce token, before⟩)
      (carries : (⟨.roce token, child.key.timeNs⟩ : ArmedTimer).carries host child) (later : now < child.key.timeNs) :
      Swap host now old (some ⟨.roce token, child.key.timeNs⟩) old [child]
  | start {attempt : Nat} {child : Event} (was : ∀ t, old = some t → ∃ i, t.token = .tcp i)
      (carries : (⟨.tcp attempt, child.key.timeNs⟩ : ArmedTimer).carries host child) (later : now < child.key.timeNs) :
      Swap host now old (some ⟨.tcp attempt, child.key.timeNs⟩) old [child]

/-- Only a declared Falcon sender uses the clamped deadline on feedback.
A paced TCP sender uses the ordinary rule for its replies too. -/
def OrdinaryTimer (image : SimulationImage (family (Role Kept))) (flow : Nat) : Prop :=
  ∀ token due, image.tickSenders.lookup flow ≠ some (.falcon token due)

/-- Transfer the old rule one flow at a time, including in mixed images. -/
theorem OrdinaryTimer.effect {image : SimulationImage (family (Role Kept))}
    {n : NodeDescriptor} {e : Event} {st : RoleState (family (Role Kept)) n.kind}
    {r : TransitionResult (family (Role Kept)) n.kind}
    (ordinary : OrdinaryTimer image (image.packetIdentity e.payload).flow)
    (host : n.kind = .host) (remote : e.kind = .remoteArrival)
    (feedback : (image.packetIdentity e.payload).kind = .feedback)
    (step :
      let flow := (image.packetIdentity e.payload).flow
      let old := image.armedTimer n st flow
      let next := image.armedTimer n r.nextState flow
      let emitted := r.children.filter fun child => child.kind == .retransmissionTimeout
      (∀ child ∈ emitted, e.key.timeNs < child.key.timeNs) ∧
        releasedTcpTimersMatch image n st r.nextState flow (if next.isSome then [] else emitted) = true ∧
        if old = next ∧ emitted = [] then r.supersededTimer = none
        else r.supersededTimer = old ∧
          timerScheduleMatches n.id old next (if next.isSome then emitted else []) = true) :
    FeedbackTimerEffect image n e st r := by
  unfold FeedbackTimerEffect
  dsimp only
  rw [ite_eq_left ⟨host, remote, feedback⟩]
  cases found : image.tickSenders.lookup (image.packetIdentity e.payload).flow with
  | none => exact step
  | some sender =>
    cases sender with
    | falcon token due => exact absurd found (ordinary token due)
    | bbr => exact step

/-- **A call that swaps the timer of its flow and keeps the others** has the effect that the
    model allows. -/
theorem Swap.effect {image : SimulationImage (family (Role Kept))} (armed : image.armedTimers = armedTimers)
    {n : NodeDescriptor} {e : Event} {input : RoleState (family (Role Kept)) n.kind}
    {r : TransitionResult (family (Role Kept)) n.kind} (host : n.kind = .host) (remote : e.kind = .remoteArrival)
    (feedback : (image.packetIdentity e.payload).kind = .feedback)
    (ordinary : OrdinaryTimer image (image.packetIdentity e.payload).flow)
    (others : (besides (image.packetIdentity e.payload).flow (armedAt r.nextState)).Perm
      (besides (image.packetIdentity e.payload).flow (armedAt input)))
    (own : Swap n.id e.key.timeNs ((armedAt input).lookup (image.packetIdentity e.payload).flow)
      ((armedAt r.nextState).lookup (image.packetIdentity e.payload).flow) r.supersededTimer
      (r.children.filter fun child => child.kind == .retransmissionTimeout)) :
    FeedbackTimerEffect image n e input r := by
  apply ordinary.effect host remote feedback
  dsimp only
  have old : image.armedTimer n input (image.packetIdentity e.payload).flow =
      (armedAt input).lookup (image.packetIdentity e.payload).flow := by
    unfold SimulationImage.armedTimer; rw [armed]; rfl
  have next : image.armedTimer n r.nextState (image.packetIdentity e.payload).flow =
      (armedAt r.nextState).lookup (image.packetIdentity e.payload).flow := by
    unfold SimulationImage.armedTimer; rw [armed]; rfl
  have quiet := none_released (node := n) (st := input) (st' := r.nextState) armed others
  rw [old, next]
  generalize (armedAt input).lookup (image.packetIdentity e.payload).flow = o at own ⊢
  generalize (armedAt r.nextState).lookup (image.packetIdentity e.payload).flow = m at own ⊢
  generalize r.supersededTimer = s at own ⊢
  generalize (r.children.filter fun child => child.kind == .retransmissionTimeout) = sent at own ⊢
  cases own with
  | keep => exact ⟨by simp, by cases o <;> exact quiet, by simp⟩
  | stop =>
    refine ⟨by simp, by simpa using quiet, ?_⟩
    cases o with
    | none => simp
    | some t => simp [timerScheduleMatches]
  | renew was carries later =>
    subst was
    refine ⟨by simpa using later, by simpa using quiet, ?_⟩
    simp only [List.cons_ne_nil, and_false, ite_false, Option.isSome_some, ite_true]
    exact ⟨trivial, by simp [timerScheduleMatches, TimerToken.canRearm, carries]⟩
  | start was carries later =>
    refine ⟨by simpa using later, by simpa using quiet, ?_⟩
    simp only [List.cons_ne_nil, and_false, ite_false, Option.isSome_some, ite_true]
    refine ⟨trivial, ?_⟩
    cases o with
    | none => simp [timerScheduleMatches, carries]
    | some t =>
      obtain ⟨i, is⟩ := was t rfl
      simp [timerScheduleMatches, TimerToken.canRearm, is, carries]

/-! ## The timers that a reaction asks for -/

/-- The emissions of `qp::timers`. -/
def asks (node : event.NodeId) (token : event.PayloadId) (tick deadline : Option U64) :
    List scalar.ChildEmission :=
  (tick.map fun t => (⟨node, .PacingTimer, token, t⟩ : scalar.ChildEmission)).toList ++
    (deadline.map fun t => (⟨node, .RetransmissionTimeout, token, t⟩ : scalar.ChildEmission)).toList

/-- A timer of this host that carries `token`. -/
def Rings (a : Raw) (token : event.PayloadId) (row : Recorded) : Prop :=
  row.event.target = a.target ∧ row.marked = false ∧
    (row.event.kind = .PacingTimer ∨ row.event.kind = .RetransmissionTimeout) ∧ row.event.payload = token

private theorem one {a : Raw} {k : event.EventKind} {token : event.PayloadId} {t seq last : U64}
    {before out : Children} (timer : k = .PacingTimer ∨ k = .RetransmissionTimeout)
    (run : scalar.switch.ChildEmission.emit { target := a.target, kind := k, payload := token, time_ns := t }
      a.target seq a before = ok (.Ok (), last, out)) :
    ∃ row : Recorded, row.wire = ⟨⟨t.val, eventPhase (kind k), a.target.val, seq.val⟩, a.target.val, kind k,
        token.val, false⟩ ∧ Rings a token row ∧ last.val = seq.val + 1 ∧
      EventProof.Wrote a row.event seq before last out := by
  obtain ⟨phase, named, wrote⟩ := emitted_one rfl run
  refine ⟨⟨⟨⟨t, phase, a.target, seq⟩, a.target, k, token⟩, none, false⟩, ?_, ⟨rfl, rfl, timer, rfl⟩,
    (wrote_spec wrote).2.1, wrote⟩
  simp only [Recorded.wire, EventProof.wire, EventProof.key]
  rw [named]

/-- **`qp::timers` on the shipped code**, for any token. -/
theorem asked {a : Raw} {token : event.PayloadId} {tick deadline : Option U64} {seq last : U64}
    {before out : Children}
    (run : scalar.qp.timers a.target a token tick deadline seq before = ok (.Ok (), last, out)) :
    ∃ rows, Batch a seq before rows last out ∧
      rows.map Recorded.wire = emits a seq.val (asks a.target token tick deadline) ∧
      ∀ row ∈ rows, Rings a token row := by
  unfold scalar.qp.timers at run
  have finish : ∀ {seq last : U64} {before out : Children},
      (match deadline with
        | none => ok (.Ok (), seq, before)
        | some t => do
          let (r, i, v) ← scalar.switch.ChildEmission.emit
            { target := a.target, kind := .RetransmissionTimeout, payload := token, time_ns := t }
            a.target seq a before
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue _ => ok (.Ok (), i, v)
          | .Break residual => do
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame scalar.ExecutionError) residual
            ok (r, i, v)) = ok (core.result.Result.Ok (), last, out) →
      ∃ rows, Batch a seq before rows last out ∧
        rows.map Recorded.wire = emits a seq.val (asks a.target token none deadline) ∧
        ∀ row ∈ rows, Rings a token row := by
    intro seq last before out run
    cases deadline with
    | none => cases same run; exact ⟨[], .nil .., rfl, by simp⟩
    | some t =>
      obtain ⟨⟨r, i, v⟩, send, run⟩ := bound run
      cases r with
      | Err e => simp at run
      | Ok _ =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases same run
      obtain ⟨row, shape, rings, _, wrote⟩ := one (.inr rfl) send
      exact ⟨[row], .cons wrote (.nil ..), by simp [emits, asks, shape], by simpa using rings⟩
  cases tick with
  | none => exact finish run
  | some t =>
    obtain ⟨⟨r, i, v⟩, send, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨row, shape, rings, inc, wrote⟩ := one (.inl rfl) send
    obtain ⟨rows, batch, wires, all⟩ := finish run
    refine ⟨row :: rows, .cons wrote batch, ?_, ?_⟩
    · rw [List.map_cons, shape, wires, inc]
      simp only [asks, emits, Option.map_some, Option.toList_some, List.singleton_append, Option.map_none,
        Option.toList_none, List.nil_append, List.mapIdx_cons, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    · intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact rings
      · exact all r mem

/-! ## The timer of a queue pair -/

/-- **What feedback does to the timer of a pair.** `flew` and `flies` say that data is in flight before the call and
    after it. `due` and `due'` are the two deadlines. Feedback that is not new does nothing, and a pair without a
    timeout has no timer. Else the timer of data in flight is released, and data that is still in flight gets a new one. -/
abbrev Clock (now rto : U64) (flew flies : Prop) [Decidable flew] (due due' : U64) (released fresh : Option U64) : Prop :=
  (released = none ∧ fresh = none ∧ (flies ↔ flew) ∧ due' = due) ∨
    (rto = 0#u64 ∧ released = none ∧ fresh = none) ∨
    (rto ≠ 0#u64 ∧ released = (if flew then some due else none) ∧
      ((flies ∧ fresh = some due' ∧ due'.val = now.val + rto.val) ∨ (¬flies ∧ fresh = none)))

/-- The retransmission timers that a pair asks for. -/
theorem asked_timer {a : Raw} {seq : Nat} {token : event.PayloadId} {tick fresh : Option U64} :
    ((emits a seq (asks a.target token tick fresh)).filter fun child => child.kind == .retransmissionTimeout) =
      (fresh.map fun t => (⟨⟨t.val, eventPhase .retransmissionTimeout, a.target.val, seq + tick.toList.length⟩,
        a.target.val, .retransmissionTimeout, token.val, false⟩ : Event)).toList := by
  cases tick <;> cases fresh <;> simp [emits, asks, kind]

/-- **The rule of a pair is one that the model allows.** -/
theorem Clock.swap {a : Raw} {seq : Nat} {token : event.PayloadId} {rto due due' : U64} {flew flies : Prop} [Decidable flew]
    [Decidable flies] {released fresh tick : Option U64} (rule : Clock a.key.time_ns rto flew flies due due' released fresh)
    (still : flies → flew) :
    Swap a.target.val a.key.time_ns.val (pinned token due (decide (rto.val ≠ 0 ∧ flew)))
      (pinned token due' (decide (rto.val ≠ 0 ∧ flies)))
      (released.map fun t => ⟨.roce token.val, t.val⟩)
      ((emits a seq (asks a.target token tick fresh)).filter fun child => child.kind == .retransmissionTimeout) := by
  rw [asked_timer]
  rcases rule with ⟨rfl, rfl, same', rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨on, rfl, ⟨flies, rfl, value⟩ | ⟨rests, rfl⟩⟩
  · simp only [same']; exact .keep
  · have none' : ∀ {d : U64} {p : Prop} [Decidable p], pinned token d (decide ((0#u64 : U64).val ≠ 0 ∧ p)) = none := by
      intro d p _; simp [pinned]
    rw [none', none']
    exact .keep
  · have on : rto.val ≠ 0 := fun eq => on (UScalar.eq_of_val_eq eq)
    have some' : ∀ {d : U64} {p : Prop} [Decidable p], p → pinned token d (decide (rto.val ≠ 0 ∧ p)) =
        some ⟨.roce token.val, d.val⟩ := by
      intro d p _ holds; simp [pinned, on, holds]
    rw [some' (still flies), some' flies, ite_eq_left (still flies)]
    refine .renew (child := ⟨⟨due'.val, eventPhase .retransmissionTimeout, a.target.val, seq + tick.toList.length⟩,
      a.target.val, .retransmissionTimeout, token.val, false⟩) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    change a.key.time_ns.val < due'.val; omega
  · have on : rto.val ≠ 0 := fun eq => on (UScalar.eq_of_val_eq eq)
    have none' : pinned token due' (decide (rto.val ≠ 0 ∧ flies)) = none := by simp [pinned, rests]
    have old : pinned token due (decide (rto.val ≠ 0 ∧ flew)) =
        (if flew then some due else none).map fun t => ⟨.roce token.val, t.val⟩ := by
      by_cases flew : flew <;> simp [pinned, on, flew]
    rw [none', old]
    exact .stop

/-! ## From the step of the protocol to the result of the call -/

/-- The state of a host as the model has it. -/
theorem host_state {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {x : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor}
    {s : RustTime.image.HostState} (declared : m ∈ image.nodes) (kindM : m.kind = .host)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (host : (states x.hosts)[m.stateSlot]? = some s) :
    HEq (before.localState m) (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image m.stateSlot s)) := by
  obtain ⟨id, k, slot⟩ := m
  cases kindM
  have arena := sync.arena _ declared
  change ((hosts sentBits x).map (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)))[slot]? = _ at arena
  have here : (hosts sentBits x)[slot]? =
      some (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s) := by
    unfold hosts
    rw [List.getElem?_mapIdx, show (states x.hosts)[slot]? = some s from host]; rfl
  have arena := (congrArg (Option.map _) here).symm.trans ((List.getElem?_map ..).symm.trans arena)
  exact heq_of_eq (Option.some.inj arena).symm

/-- **An arriving packet does not wait at its target.** -/
theorem not_waiting {image : SimulationImage (family (Role Kept))} {good : SwitchArm.Kept → Prop} {course : Course}
    {reached : Reached Kept} {x : Rust} {before : MachineState (family (Role Kept))} {m : NodeDescriptor}
    {s : RustTime.image.HostState} {a : Raw} {marks : Mark} (declared : m ∈ image.nodes) (kindM : m.kind = .host)
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (host : (states x.hosts)[m.stateSlot]? = some s) (pending : project marks a ∈ before.pending)
    (came : kind a.kind = .remoteArrival) : a.payload.val ∉ s.queue.contents.map (·.val) := fun waits => by
  have here := host_state declared kindM sync host
  have on := sync.valid.2.2.2.2.2.1.queued m declared a.payload.val
  obtain ⟨id, k, slot⟩ := m
  cases kindM
  rw [eq_of_heq here] at on
  exact (on waits).2 _ pending (.inl came) rfl

/-- **The HPCC record of an arriving packet** is the one that it brought, and so are its SACK blocks. -/
theorem brought_record {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {body : Body (family (Role Kept))}
    {arm : model.TransitionHandler} {course : Course} {reached : Reached Kept}
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm body reached)
    {x : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {s : RustTime.image.HostState} {hops : Hops} (there : reached x before) (pending : project fix.marks a ∈ before.pending)
    (call : a.kind = .RemoteArrival) (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (kindN : (descriptor n).kind = .host) (host : (states x.hosts)[n.state_slot.val]? = some s)
    (brings : recordIn (recordsOf s.pfc) a.payload.val = some hops) :
    fix.carried a.payload.val a.target.val = ⟨some hops, replyIn (optionsOf s.tcp_receivers) a.payload.val,
      replyIn (bitmapsOf s.swift_receivers) a.payload.val⟩ := by
  have flying := run.flying there _ pending (.inl (by change kind a.kind = _; rw [call]; rfl)) _ mem owner
  change HostArm.held x (descriptor n) a.payload.val = fix.carried a.payload.val (descriptor n).id at flying
  rw [← owner, ← flying]
  unfold HostArm.held
  rw [kindN]
  dsimp only
  rw [show (states x.hosts)[(descriptor n).stateSlot]? = some s from host]
  exact SideRecords.ext brings rfl rfl

/-- **The effect of feedback on the timers of its host**, from the step of the protocol. The
    state and the event fix the step (`once`), so the result of the call is the one of `plan`. -/
theorem feedback_effect {image : SimulationImage (family (Role Kept))} {replies : Replies (Role Kept)}
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (armed : image.armedTimers = armedTimers) {m : NodeDescriptor} {h : model.TransitionHandler} {a : Raw} {mark : Bool}
    {input : RoleState (family (Role Kept)) m.kind} (host : m.kind = .host) (owner : m.id = a.target.val)
    (came : a.kind = .RemoteArrival) {flow : Nat}
    (feedback : (image.packetIdentity a.payload.val).kind = .feedback)
    (named : (image.packetIdentity a.payload.val).flow = flow) (ordinary : OrdinaryTimer image flow)
    {R : RoleState (family (Role Kept)) .host} (here : HEq input R) {plan : Plan Kept} {timer : Option ArmedTimer}
    (does : replies .host R a plan timer)
    (others : besides flow (armedIn plan.rest.state.roce_selective plan.rest.state.generators.val) = besides flow (armedAt R))
    (own : ∀ seq, Swap a.target.val a.key.time_ns.val ((armedAt R).lookup flow)
      ((armedIn plan.rest.state.roce_selective plan.rest.state.generators.val).lookup flow) timer
      ((emits a seq plan.ops).filter fun child => child.kind == .retransmissionTimeout))
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {r : TransitionResult (family (Role Kept)) m.kind}
    (called : Replied image replies h m a mark input seq rows req r) : FeedbackTimerEffect image m (wire a mark) input r := by
  subst named
  obtain ⟨id, k, slot⟩ := m
  cases host
  cases here
  obtain ⟨p, q, busy, marks, _, _, plan', timer', call⟩ := called
  obtain ⟨rfl, rfl⟩ := once does call.does
  obtain rfl := call.result
  exact Swap.effect armed rfl (by change kind a.kind = _; rw [came]; rfl) feedback ordinary (.of_eq others)
    (by change Swap id _ _ _ _ _; rw [show id = a.target.val from owner]; exact own seq.val)

/-- **A call that writes one sender of the host** changes the timer of that sender alone, if
    no two senders of the host have the same flow. -/
theorem one_timer {sel : Option roce_selective.HostSelectiveRoceState} {gs : Slice image.FlowGeneratorState}
    {position : Usize} {g g' : image.FlowGeneratorState} (distinct : (gs.val.map (·.flow)).Nodup)
    (at' : gs.val[position.val]? = some g) (flow : g'.flow = g.flow) :
    besides g.flow.val (armedIn sel (gs.set position g').val) = besides g.flow.val (armedIn sel gs.val) ∧
      (armedIn sel gs.val).lookup g.flow.val = armedOf sel g ∧
      (armedIn sel (gs.set position g').val).lookup g.flow.val = armedOf sel g' := by
  have inside := (List.getElem?_eq_some_iff.mp at').1
  rw [Slice.set_val_eq]
  refine ⟨armed_others flow (fun _ _ => rfl) at', armed_lookup distinct at', ?_⟩
  rw [← flow]
  refine armed_lookup (i := position.val) ?_ (by rw [List.getElem?_set_self inside])
  rwa [set_view at' (·.flow) flow]

end DispatchProof.HostArm
