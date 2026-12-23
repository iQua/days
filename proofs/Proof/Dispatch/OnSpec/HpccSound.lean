import Proof.Dispatch.OnSpec.RoceSound
import Proof.Dispatch.HpccTick
import Proof.Hpcc.SenderGate
import Proof.Hpcc.SenderReply
import Proof.Dispatch.PauseSound

/-! # HPCC senders in a good state

The specification of an HPCC sender needs a sender in a good state (`HpccProof.SenderHolds`). Its host keeps the telemetry that the sender
read last. `Holding` says the same without that telemetry, so it is a fact about the sender alone, and it holds for each telemetry
(`Holding.with`). Each listed call that writes a sender keeps it (`Holding.moved`, `Holding.launch`).

`Halted` says that the pacer is idle and the sender has data that its window allows. These are the pairs that wait for the link.
`tick_resting`, `reply_resting` and `restart_pending` say how the steps of the specification change this. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Alarm Assembly
open HpccProof (SenderHolds)

/-- **The HPCC sender is in a good state**, whatever telemetry its host keeps for it. -/
def Holding (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) : Prop := SenderHolds 0 g q []

/-- The history matters only through its length. -/
theorem holds_anew {m n : Nat} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {old new : List hpcc.HpccHistoryEntry}
    (holds : SenderHolds m g q old) (fits : new = [] ∨ new.length = n) : SenderHolds n g q new := by
  refine ⟨holds.flow, ⟨?_, holds.sender.una_sent, holds.sender.sent_total, holds.sender.una_next, holds.sender.next_total, holds.sender.held,
    holds.sender.stopped, holds.sender.deadline⟩, holds.status, holds.one, holds.quiet, holds.outstanding, holds.unacknowledged, holds.token⟩
  have control := holds.sender.control
  unfold HpccSpec.validState at control ⊢
  simp only [Bool.and_eq_true] at control ⊢
  refine ⟨control.1, ?_⟩
  rcases fits with rfl | rfl <;> simp [HpccProof.senderOf, HpccProof.controlOf]

theorem Holding.with {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} (holding : Holding g q) (history : List hpcc.HpccHistoryEntry) :
    SenderHolds history.length g q history := holds_anew holding (.inr rfl)

theorem Holding.of {n : Nat} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}
    (holds : SenderHolds n g q history) : Holding g q := holds_anew holds (.inl rfl)

/-- The count of the feedback packets is no part of the state. -/
theorem Holding.noted {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} (holding : Holding g q) (count : U64) :
    Holding { g with feedback := { g.feedback with arrivals := count } } q :=
  ⟨holding.flow, holding.sender, holding.status, holding.one, holding.quiet, holding.outstanding, holding.unacknowledged, holding.token⟩

/-- A tick is served only while it is scheduled, and at its time. -/
theorem hpcc_due {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {step : scalar.host.pair.Tick} (kind : g.kind = .Hpcc q)
    (run : scalar.host.pair.hpcc c g next v link = ok (.Ok step, g', seq, sourced, pfc)) :
    q.pacer_armed = true ∧ g.next_emission.departure_time_ns = c.parent.key.time_ns ∧ q.pacing_timer_payload = c.parent.payload := by
  unfold scalar.host.pair.hpcc at run
  simp only [kind] at run
  split at run; swap
  · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
  rename_i armed
  obtain ⟨b, differs, run⟩ := Completion.bound run
  split at run
  · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
  rename_i mine
  split at run
  · obtain ⟨_, _, run⟩ := Completion.bound run; cases Completion.same run
  rename_i now
  refine ⟨armed, by simpa only [bne_iff_ne, ne_eq, not_not] using now, ?_⟩
  rw [Bool.not_eq_true] at mine
  subst mine
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, bind_tc_ok, ok.injEq, decide_eq_false_iff_not, not_not, decide_eq_true_eq] at differs
  exact differs

/-! ## Waiting for the link -/

/-- **The sender has data to send and no tick**, so it waits for its window or for the link. -/
def Pending (f : HpccSpec.Flow) (s : HpccSpec.Sender) : Bool :=
  (match s.pacer with | .idle | .held _ => true | .armed _ | .stopped _ => false) && s.waits f

/-- The shipped code decides it the same way. -/
theorem parks_pending {n : Nat} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}
    (holds : SenderHolds n g q history) : parks g q = Pending (HpccProof.flowOf q) (HpccProof.senderOf g q history) := by
  have status := holds.status
  unfold parks Pending HpccSpec.Sender.waits
  simp only [HpccProof.senderOf, HpccProof.flowOf, HpccProof.pacerOf, HpccSpec.Sender.status, UScalar.lt_equiv] at status ⊢
  cases armed : q.pacer_armed <;> cases held : q.window_parked <;> cases st : g.next_emission.status <;>
    simp only [armed, held, st, HpccProof.statusOf, Bool.false_eq_true, ite_false, ite_true] at status ⊢ <;> simp_all
  all_goals first | rfl | (split at status <;> simp_all)

/-- The timeout and the feedback ask the same of a pair that stays in its set. -/
theorem waits_parks (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) : waits g q = parks g q := by
  unfold waits parks
  cases q.pacer_armed <;> cases g.next_emission.status <;> simp

/-- The flow of the specification is a constant. -/
theorem _root_.HpccProof.SenderStill.same {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator} (still : HpccProof.SenderStill g q g' q') :
    HpccProof.flowOf q' = HpccProof.flowOf q := by
  unfold HpccProof.flowOf
  rw [still.config, still.mtu, still.total, still.interval, still.overhead, still.rto]

/-- A sender waits for the link if it has data to send and its pacer rests (`HostArm.Halted`). A restart never leaves it so, and no
    tick or timer is left out. -/
theorem restart_pending (f : HpccSpec.Flow) (now stop : Nat) (s : HpccSpec.Sender) : Pending f (s.restart f now stop) = false := by
  unfold HpccSpec.Sender.restart
  split
  · rename_i t is; simp [Pending, is]
  · split
    · rename_i done; simp only [Pending, HpccSpec.Sender.waits, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    · by_cases inside : HpccSpec.grid f s.anchor now ≤ stop <;> simp [Pending, HpccSpec.schedule, inside]

theorem resting_pending {f : HpccSpec.Flow} {s : HpccSpec.Sender} (idle : s.pacer = .idle) (waits : s.waits f = true) : Pending f s = true := by
  simp [Pending, idle, waits]

/-- After a tick on an open link the pacer rests only if there is nothing to send. -/
theorem tick_resting {f : HpccSpec.Flow} {now stop : Nat} {s : HpccSpec.Sender} (idle : (s.tick f now stop).sender.pacer = .idle) :
    (s.tick f now stop).sender.waits f = false := by
  unfold HpccSpec.Sender.tick at idle ⊢
  split at idle
  · cases idle
  · rename_i open'
    rw [ite_eq_right open']
    simp only [HpccSpec.Sender.after] at idle
    simp only [HpccSpec.Sender.waits, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    split at idle
    · left; omega
    · split at idle
      · cases idle
      · split at idle <;> cases idle

/-- **An answer takes the pair out of its wait or leaves it there**: the pair waits for the link afterwards exactly if it did before, and still has
    data to send and no tick. -/
theorem reply_resting {f : HpccSpec.Flow} {now stop ack : Nat} {nack : Bool} {samples : List HpccSpec.LinkSample} {s : HpccSpec.Sender}
    {r : HpccSpec.Reply} (run : s.reply f now stop ack nack samples = some r) :
    r.sender.pacer = .idle ∧ r.sender.waits f = true ↔ (s.pacer = .idle ∧ s.waits f = true) ∧ Pending f r.sender = true := by
  unfold HpccSpec.Sender.reply at run
  obtain ⟨learned, learns, rfl⟩ := Option.map_eq_some_iff.mp run
  have ⟨pacer, next, una⟩ : learned.pacer = s.pacer ∧
      (s.fresh ack nack = false → learned.next = s.next) ∧ (s.fresh ack nack = false → learned.una = s.una) := by
    unfold HpccSpec.Sender.learn at learns
    cases fresh : s.fresh ack nack <;> simp only [fresh, Bool.false_eq_true, ite_true, ite_false] at learns <;> split at learns <;>
      first
        | (cases learns; simp [HpccSpec.Sender.advance]; done)
        | (obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp learns; simp [HpccSpec.Sender.advance])
  simp only
  unfold HpccSpec.Sender.release
  split
  · rename_i done
    simp only [Pending, HpccSpec.Sender.waits, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  rename_i more
  have waits : learned.waits f = true := by simp only [HpccSpec.Sender.waits, Bool.and_eq_true, decide_eq_true_eq]; omega
  split
  · rename_i t is; simp [pacer ▸ is, is]
  · rename_i floor is
    have was : s.pacer = .held floor := pacer ▸ is
    rw [was]
    split
    · simp [is]
    · split <;> simp only [HpccSpec.schedule] <;> split <;> simp
  all_goals
    rename_i is
    have was := pacer ▸ is
    cases fresh : s.fresh ack nack with
    | true =>
      rw [ite_eq_left rfl]
      have none' := restart_pending f now stop learned
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [resting_pending h.1 h.2] at none'; cases none'
      · rw [none'] at h; cases h.2
    | false =>
      rw [ite_eq_right (by simp)]
      have same' : s.waits f = learned.waits f := by simp only [HpccSpec.Sender.waits, next fresh, una fresh]
      simp [Pending, is, was, same', waits]

section
variable {g g' : image.FlowGeneratorState} {q : hpcc.HpccGenerator}

/-- **A tick.** -/
theorem Holding.ticked {c : scalar.host.pair.Context} {next seq v sourced : U64} {link pfc : Option image.HostPfcState}
    {step : scalar.host.pair.Tick} (kind : g.kind = .Hpcc q) (holding : Holding g q)
    (run : scalar.host.pair.hpcc c g next v link = ok (.Ok step, g', seq, sourced, pfc)) : ∃ q', g'.kind = .Hpcc q' ∧ Holding g' q' := by
  obtain ⟨armed, now, _⟩ := hpcc_due kind run
  obtain ⟨q0, g1, kind', how⟩ := PairTick.hpcc_ticked run
  cases kind.symm.trans kind'
  rcases how with ⟨gate, _, rfl, _⟩ | ⟨gate, paced, q', pace, _⟩
  · rcases HpccProof.gate_spec holding (holding.one armed) gate with ⟨no, _⟩ | ⟨_, _, _, _, _, _, _, _, _, holds, is, _⟩
    · cases no
    · exact ⟨_, is, holds⟩
  · rcases HpccProof.gate_spec holding (holding.one armed) gate with ⟨_, rfl, _⟩ | ⟨no, _⟩
    · obtain ⟨_, _, _, _, holds, is, _⟩ := HpccProof.pace_spec holding armed now pace
      exact ⟨_, is, holds⟩
    · cases no

/-- **A restart** after a pause frame, a credit return or a free link. -/
theorem Holding.restarted {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
    {a : Raw} {stop : U64} {sel : Option roce_selective.HostSelectiveRoceState}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} {o : Option (event.PayloadId × U64)}
    (kind : g.kind = .Hpcc q) (holding : Holding g q)
    (run : scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records')) :
    ∃ tick q1 g1 g2, scalar.hpcc.restart_pacer g q a.key.time_ns stop false = ok (.Ok tick, g1, q1) ∧
      scalar.hpcc.settle_sender g1 q1 g1.next_emission.status = ok g2 ∧ g' = { g2 with kind := .Hpcc q1 } ∧
      o = tick.map (fun t => (q1.pacing_timer_payload, t)) ∧ Holding g' q1 := by
  unfold scalar.pfc.resume.restart_one at run
  obtain ⟨found, look, run⟩ := bound run
  cases found with
  | some pair => simp only [scalar.selective.resume_one, kind] at run; simp at run
  | none =>
  simp only [kind] at run
  obtain ⟨⟨res, g1, q1⟩, pace, run⟩ := bound run
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok tick =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨g2, settle, run⟩ := bound run
  obtain ⟨o1, token, run⟩ := bound run
  cases same run
  have asks : o = tick.map fun t => (q1.pacing_timer_payload, t) := by
    cases tick with
    | none => exact (same token).symm
    | some t =>
      simp only [core.option.Option.map,
        scalar.pfc.resume.restart_one.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64PairPayloadIdU64.call_once, bind_tc_ok] at token
      exact (same token).symm
  exact ⟨tick, q1, g1, g2, pace, settle, rfl, asks, (HpccProof.restart_spec holding pace settle).2.2.1⟩

/-- A restarted sender does not wait for the link. -/
theorem Holding.revives {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C}
    {a : Raw} {stop : U64} {sel : Option roce_selective.HostSelectiveRoceState}
    {records records' : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} {o : Option (event.PayloadId × U64)}
    (holding : Holding g q) (kind : g.kind = .Hpcc q)
    (run : scalar.pfc.resume.restart_one read a stop g sel ctx records = ok (.Ok o, g', records')) :
    ∃ q', g'.kind = .Hpcc q' ∧ Holding g' q' ∧ ¬Halted g' q' := by
  obtain ⟨_, q', _, _, pace, settle, rfl, _, holds⟩ := holding.restarted kind run
  refine ⟨q', rfl, holds, fun waits => ?_⟩
  obtain ⟨state, _, _, still⟩ := HpccProof.restart_spec holding pace settle
  have rests := restart_pending (HpccProof.flowOf q) a.key.time_ns.val stop.val (HpccProof.senderOf g q [])
  rw [← state, ← still.same, resting_pending waits.1 waits.2] at rests
  cases rests

/-- **The start of its stage.** -/
theorem Holding.launch {node : event.NodeId} {now : U64} {status : image.GeneratorStatus} (kind : g.kind = .Hpcc q) (holding : Holding g q)
    (idle : ∀ history, (HpccProof.senderOf g q history).pacer = .idle) (more : q.snd_una.val < q.pacer.total_bytes.val)
    (ready : status = .Scheduled ↔ HpccProof.armedReadySpec { q with pacer := { q.pacer with first_pacing_time_ns := now }, pacer_armed := true })
    (waits : status = .Scheduled ∨ status = .Blocked) :
    let q' : hpcc.HpccGenerator := { q with pacer := { q.pacer with first_pacing_time_ns := now }, pacer_armed := true }
    let g' : image.FlowGeneratorState := { g with kind := .Hpcc q', next_emission := ⟨status, now, q.pacing_timer_payload⟩ }
    Holding g' q' ∧ ∀ history, HpccProof.senderOf g' q' history = (HpccProof.senderOf g q history).start now.val := by
  intro q' g'
  obtain ⟨st, run, iff, either⟩ := HpccProof.armed_status_refines q'
  obtain rfl : st = status := by
    rcases either with rfl | rfl <;> rcases waits with rfl | rfl
    · rfl
    · cases ready.mpr (iff.mp rfl)
    · cases iff.mpr (ready.mp rfl)
    · rfl
  have call : scalar.stage.start_roce g node now = ok (some ⟨node, .PacingTimer, q.pacing_timer_payload, now⟩, g') := by
    unfold scalar.stage.start_roce
    simp only [kind]
    simp only [q', g'] at run ⊢
    rw [run, bind_ok]
  refine ⟨?_, fun history => ?_⟩
  · obtain ⟨q2, is, _, _, holds, _⟩ := HpccProof.start_spec holding kind (idle []) (by show ¬ q.pacer.total_bytes.val ≤ q.snd_una.val; omega) call
    cases is; exact holds
  · obtain ⟨q2, is, eq, _⟩ := HpccProof.start_spec (holding.with history) kind (idle history) (by show ¬ q.pacer.total_bytes.val ≤ q.snd_una.val; omega) call
    cases is; exact eq

/-- The calls for the sources refuse an HPCC sender. -/
theorem hpcc_sourceless {net : image.SimulationImage} {a : Raw} {d : image.PacketDescriptor} {next sourced seq total : U64}
    {o : SourceTick.Decision} {source : scalar.TickSource} (kind : g.kind = .Hpcc q) (step : SourceSteps net a d g next sourced o g' seq total source) :
    False := by
  cases source with
  | Compute => exact step.elim
  | Dcqcn =>
    obtain ⟨count, t, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.dcqcn.tick a.target count net.stop_time_ns false a d g next sourced none) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.dcqcn.tick
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    exact all _ step _ rfl
  | Rate =>
    obtain ⟨count, t, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.source.rate a.target count net.stop_time_ns a d g next sourced) fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.source.rate
      simp only [kind]
      unwind
      intro t eq; simp at eq
    exact all _ step _ rfl

theorem hpcc_constantless {a : Raw} {d : image.PacketDescriptor} {next next' nodes stop : U64} {o} (kind : g.kind = .Hpcc q)
    (step : scalar.source.constant a.target nodes stop a d g next = ok (.Ok o, g', next')) : False := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a d g next) fun res => ∀ t, res.1 = .Ok t → False := by
    unfold scalar.source.constant
    simp only [kind]
    unwind
    all_goals intro t eq; simp at eq
  exact all _ step _ rfl

/-- **Each listed call that writes an HPCC sender keeps it in a good state.** The start of a stage is left out (`Holding.launch`). -/
theorem Holding.moved {HPCC : Bool} {k : HostArm.Kept} {a : Raw} (move : Moved HPCC k a g g') (alone : ¬Staged k.state.stages.val)
    (kind : g.kind = .Hpcc q) (holding : Holding g q) : ∃ q', g'.kind = .Hpcc q' ∧ Holding g' q' := by
  cases move with
  | start staged _ => exact absurd staged alone
  | roceAck what step => obtain ⟨_, _, _, _, _, kind', _⟩ := step; cases kind.symm.trans kind'
  | restart step =>
    obtain ⟨_, q1, _, _, _, _, rfl, _, holds⟩ := holding.restarted kind step
    exact ⟨q1, rfl, holds⟩
  | tallied one => exact ⟨q, kind, holding.noted _⟩
  | @pairTimeout _ _ _ new own step =>
    rcases step with ⟨_, _, kind', _⟩ | ⟨_, _, _, kind', _⟩ | ⟨q0, kind', live, _, _, q1, _, late, _⟩ | ⟨_, kind', _⟩ <;>
      cases kind.symm.trans kind'
    obtain ⟨_, _, _, holds, is, _⟩ := HpccProof.timeout_spec holding live late
    exact ⟨q1, is, holds⟩
  | pairTick here own which size step =>
    rw [kind] at step
    change scalar.host.pair.tick hpccPair _ _ _ _ _ _ _ _ = _ at step
    unfold scalar.host.pair.tick at step
    rw [ite_eq_right (by simp [scalar.host.pair.GO_BACK_N, hpccPair]), ite_eq_right (by simp [scalar.host.pair.SELECTIVE, hpccPair]),
      ite_eq_right (by simp [scalar.host.pair.SWIFT, hpccPair])] at step
    obtain ⟨⟨_, _, _, _, _⟩, inner, done⟩ := bound step
    cases same done
    exact holding.ticked kind inner
  | selectiveAck own step =>
    obtain ⟨_, _, _, _, _, _, _, _, kind', _⟩ := step
    cases kind.symm.trans kind'
  | hpccAck on step =>
    obtain ⟨_, _, _, _, history, _, history', _, _, kind', note, _, fed, _⟩ := step
    cases kind.symm.trans kind'
    unfold scalar.qp.note_feedback at note
    obtain ⟨o, _, note⟩ := bound note
    cases o with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at note
    | some count =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at note
    cases same note
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, holds, _⟩, is, _⟩ := HpccProof.feedback_refines ((holding.noted count).with history.val) fed
    exact ⟨_, is, Holding.of holds⟩
  | tcpAck route step => unfold scalar.tcp.feedback at step; simp [kind] at step
  | tcpSend step => unfold scalar.tcp.prepare at step; simp [kind] at step
  | tcpFirst step => unfold scalar.tcp.initial at step; simp [kind] at step
  | tcpExpire step => unfold scalar.tcp.timeout at step; simp [kind] at step
  | constant count step => exact (hpcc_constantless kind step).elim
  | source step => exact (hpcc_sourceless kind step).elim
  | cnp step => obtain ⟨_, other⟩ := noticed step; cases kind.symm.trans other
  | @ends message _ stage _ _ _ _ staged step =>
    cases message with
    | true => unfold StageEnds scalar.stage.notify at step; simp [kind] at step
    | false =>
      obtain ⟨s, _, is, _⟩ := step.computes
      exact absurd (staged s is) alone

end

end DispatchProof.OnSpec
