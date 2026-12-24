import Proof.Dispatch.SwiftReopen
import Proof.Dispatch.StageProgress
import Proof.Dispatch.HpccFeedback

/-! # Swift feedback, as a case of `host_remote_arrival`

An ACK, a NACK or a resource NACK of Swift goes to the first sender of its flow. `SwiftReacts`
is the reaction on the shipped code: the pair moves its window, its timeout and its pace.
`swift_feedback_arrival` is the case for the run. The pair refuses an acknowledgment that is
not at a packet boundary, so no fact about the packet is needed. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The delay table -/

/-- **The host store has the right table for each Swift pair.** The store computes the tables
    at the start, and no call changes them. -/
def Scaled (x : Rust) : Prop :=
  ∀ {slot p : Usize} {s : image.HostState} {g : image.FlowGeneratorState} {q : image.SwiftGenerator} {t : swift.SwiftScaleTable},
    (states x.hosts)[slot.val]? = some s → s.generators.val[p.val]? = some g → g.kind = .Swift q →
      scalar.HostStore.swift_table x.hosts slot p = ok (some t) → scaleOf q = ok t

theorem scale_read {x : Rust} {node : image.NodeDescriptor} {s : image.HostState} {p : Usize}
    {g : image.FlowGeneratorState} {q : image.SwiftGenerator} {t : swift.SwiftScaleTable} (whole : x.local_node = none)
    (scaled : Scaled x) (host : (states x.hosts)[node.state_slot.val]? = some s) (at' : s.generators.val[p.val]? = some g)
    (kind : g.kind = .Swift q) (run : scalar.TransitionState.swift_scale_table x node p q = ok (.Ok t)) : scaleOf q = ok t := by
  unfold scalar.TransitionState.swift_scale_table at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨o, read, run⟩ := bound run
  cases o with
  | none =>
    obtain ⟨most, one, run⟩ := bound run
    obtain ⟨table, two, run⟩ := bound run
    cases same run
    simp only [scaleOf, one, bind_ok, two]
  | some table =>
    cases same run
    exact scaled (by simpa using host) at' kind read

/-! ## The step -/

/-- What the pair has after the reaction, and its timers. -/
structure SwiftReaction where
  generator : image.FlowGeneratorState
  sender : image.SwiftGenerator
  timers : swift.SwiftFeedbackResult

/-- **The reaction of one Swift pair to its feedback.** -/
def SwiftReacts (net : image.SimulationImage) (said : swift.SwiftFeedbackKind) (header : image.SwiftAckHeader)
    (g : image.FlowGeneratorState) (a : Raw) (out : SwiftReaction) : Prop :=
  ∃ q table count departs status left, g.kind = .Swift q ∧ scaleOf q = ok table ∧
    U64.checked_add g.feedback.arrivals 1#u64 = some count ∧
    swift.on_feedback q g.bytes_emitted g.next_emission.departure_time_ns g.next_emission.status table said header
      net.stop_time_ns a.key.time_ns = ok (.Ok out.timers, out.sender, departs, status) ∧
    g.bytes_emitted - out.sender.snd_una = ok left ∧
    out.generator = { g with
      next_emission := { g.next_emission with status := status, departure_time_ns := departs }
      feedback := { arrivals := count, outstanding_bytes := left, unacknowledged_bytes := left }
      kind := .Swift out.sender }

theorem SwiftReacts.once {net : image.SimulationImage} {said : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader}
    {g : image.FlowGeneratorState} {a : Raw} {out out' : SwiftReaction} (one : SwiftReacts net said header g a out)
    (two : SwiftReacts net said header g a out') : out = out' := by
  obtain ⟨g1, q1, t1⟩ := out
  obtain ⟨g2, q2, t2⟩ := out'
  obtain ⟨q, table, count, departs, status, left, kind, scale, counts, step, rest, new⟩ := one
  obtain ⟨_, _, _, _, _, _, kind', scale', counts', step', rest', new'⟩ := two
  dsimp only at step rest new step' rest' new'
  obtain rfl := image.FlowGeneratorKind.Swift.inj (kind.symm.trans kind')
  obtain rfl := same (scale.symm.trans scale')
  obtain rfl := Option.some.inj (counts.symm.trans counts')
  have eq := same (step.symm.trans step')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  obtain rfl := same (rest.symm.trans rest')
  rw [new, new']

/-- `on_feedback` is the feedback step of the Swift specification. -/
theorem on_feedback_shared : RustSwift.swift.on_feedback = swift.on_feedback := by
  with_unfolding_all rfl

/-- The table of the store is the table of the specification. -/
theorem scale_spec {q : image.SwiftGenerator} {table : swift.SwiftScaleTable} (usual : SwiftProof.SenderInv q)
    (scale : scaleOf q = ok table) : SwiftProof.ScaleTableMatches q table := by
  obtain ⟨most, times, build⟩ := bound scale
  have value : most.val = q.max_cwnd_packets.val * SwiftSpec.Q16 := by
    have := UScalar.mul_equiv q.max_cwnd_packets swift.SWIFT_Q16
    rw [show UScalar.mul q.max_cwnd_packets swift.SWIFT_Q16 = ok most from times] at this
    simpa [swift.SWIFT_Q16, SwiftSpec.Q16] using this.2.1
  have bound' := usual.max_cwnd_bound
  have small : most.val ≤ 2 ^ 32 := by
    rw [value]; simp only [SwiftSpec.maxCwndPacketsBound, SwiftSpec.Q16] at bound' ⊢; omega
  obtain ⟨t, ran, entries⟩ := SwiftProof.build_scale_table_refines q.min_cwnd_q16 most q.flow_scale_ns
    (by rw [value]; exact usual.min_le_max) small
  rw [show RustSwift.swift.build_scale_table = swift.build_scale_table by with_unfolding_all rfl] at ran
  obtain rfl := same (build.symm.trans ran)
  intro b inside
  rw [← value]; exact entries b inside

/-- **The reaction is the feedback step of the Swift specification**, for a pair in its usual
    state (`SenderInv`), and the pair stays in it. -/
theorem SwiftReacts.spec {net : image.SimulationImage} {said : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader}
    {g : image.FlowGeneratorState} {a : Raw} {out : SwiftReaction} {q : image.SwiftGenerator} (pe : U64)
    (kind : g.kind = .Swift q) (usual : SwiftProof.SenderInv q) (sent : g.bytes_emitted.val ≤ q.total_bytes.val)
    (run : SwiftReacts net said header g a out) :
    ∃ r, SwiftSpec.onFeedback (SwiftProof.senderConfigOf q) (SwiftProof.senderStateOf q g.bytes_emitted pe
        g.next_emission.departure_time_ns g.next_emission.status) net.stop_time_ns.val a.key.time_ns.val
        (SwiftProof.feedbackHeaderOf said header) = .ok r ∧
      SwiftProof.senderStateOf out.sender g.bytes_emitted pe out.generator.next_emission.departure_time_ns
        out.generator.next_emission.status = r.state ∧
      out.timers.superseded_rto_ns.map (·.val) = r.supersededRtoNs ∧ out.timers.new_rto_ns.map (·.val) = r.newRtoNs ∧
      out.timers.pace_timer_ns.map (·.val) = r.paceTimerNs ∧
      SwiftProof.senderConfigOf out.sender = SwiftProof.senderConfigOf q ∧ SwiftProof.SenderInv out.sender := by
  obtain ⟨g', q', timers⟩ := out
  obtain ⟨q0, table, count, departs, status, left, kind', scale, counts, step, rest, new⟩ := run
  dsimp only at step rest new
  subst new
  obtain rfl := image.FlowGeneratorKind.Swift.inj (kind.symm.trans kind')
  have refines := SwiftProof.on_feedback_refines q g.bytes_emitted pe g.next_emission.departure_time_ns
    g.next_emission.status table said header net.stop_time_ns a.key.time_ns usual (scale_spec usual scale) sent
  rw [on_feedback_shared, step] at refines
  split at refines
  · obtain ⟨r, p, d, t, eq, refines⟩ := refines
    have eq := same eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    split at refines
    · rename_i o r ok' spec
      cases ok'
      obtain ⟨config, state, gone, fresh, tick, -, inv⟩ := refines
      exact ⟨r, spec, state, gone, fresh, tick, config, inv⟩
    · rename_i no _; cases no
    · exact refines.elim
  · obtain ⟨_, _, _, eq⟩ := refines
    simpa using same eq

/-- The scalar wrapper runs `swift::on_feedback` and stores its result. -/
private theorem reacted {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor} {said : swift.SwiftFeedbackKind}
    {header : image.SwiftAckHeader} {net : image.SimulationImage} {full : Bool} {table : swift.SwiftScaleTable}
    {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator} {out : scalar.swift.FeedbackOut}
    (kind : g.kind = .Swift q) (scale : scaleOf q = ok table)
    (run : scalar.swift.feedback node a packet said header net.stop_time_ns full table g q = ok (.Ok out, g', q')) :
    ∃ timers, SwiftReacts net said header g a ⟨g', q', timers⟩ ∧ out.superseded_rto_ns = timers.superseded_rto_ns ∧
      out.new_rto_ns = timers.new_rto_ns ∧ out.pace_timer_ns = timers.pace_timer_ns := by
  unfold scalar.swift.feedback at run
  simp only [lift, bind_ok] at run
  cases count : U64.checked_add g.feedback.arrivals 1#u64 with
  | none => rw [count] at run; simp [core.option.Option.ok_or] at run
  | some n =>
  rw [count] at run
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r, q1, departs, status⟩, step, run⟩ := bound run
  simp only [uncurry] at run
  cases r with
  | Err e =>
    obtain ⟨r1, again, run⟩ := bound run
    simp only [core.result.Result.map_err] at again
    obtain ⟨e', _, again⟩ := bound again
    cases same again
    simp at run
  | Ok timers =>
  simp only [core.result.Result.map_err, bind_ok] at run
  obtain ⟨left, rest, run⟩ := bound run
  split at run
  · obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    exact ⟨timers, ⟨q, table, n, departs, status, left, kind, scale, count, step, rest, rfl⟩, rfl, rfl, rfl⟩
  · cases same run
    exact ⟨timers, ⟨q, table, n, departs, status, left, kind, scale, count, step, rest, rfl⟩, rfl, rfl, rfl⟩

/-! ## What the pair keeps -/

/-- A step that moves no sequence number and does not touch the timer. -/
structure SwiftStays (q q' : image.SwiftGenerator) : Prop where
  marks : Edges.swift q' = Edges.swift q
  rto : q'.rto_ns = q.rto_ns
  due : q'.rto_deadline_ns = q.rto_deadline_ns

private theorem frontier {q : image.SwiftGenerator} {bytes ack now : U64} {said : swift.SwiftFeedbackKind}
    {sample : swift.SwiftFeedbackSample} :
    Holds (swift.apply_feedback_frontier q bytes said ack sample now) fun v => ∀ o, v.1 = .Ok o →
      v.2.total_bytes = q.total_bytes ∧ q.snd_una.val ≤ v.2.snd_una.val ∧ v.2.rto_ns = q.rto_ns ∧
      Clock bytes now q.rto_ns q.snd_una q.rto_deadline_ns v.2.snd_una v.2.rto_deadline_ns o.superseded_rto_ns o.new_rto_ns := by
  unfold swift.apply_feedback_frontier
  refine Holds.bind fun _ _ => Holds.pair (Holds.pair (Holds.bind fun _ _ => Holds.bind fun una picked => ?_))
  have grows : q.snd_una.val ≤ una.val := by
    split at picked <;> cases same picked
    · rename_i more; exact more
    · exact Nat.le_refl _
  refine Holds.bind fun _ _ => Holds.bind fun fresh _ => Holds.bind fun both moved => Holds.pair ?_
  have up : q.snd_una.val ≤ both.2.val ∧ (fresh = false → both.2 = q.snd_una) := by
    split at moved
    · rename_i yes
      obtain ⟨_, _, moved⟩ := bound moved
      cases same moved
      exact ⟨grows, fun no => by rw [no] at yes; cases yes⟩
    · cases same moved; exact ⟨Nat.le_refl _, fun _ => rfl⟩
  have old : ∀ {o : Option U64}, (if q.snd_una < bytes then ok (some q.rto_deadline_ns) else ok none) = ok o →
      o = if q.snd_una < bytes then some q.rto_deadline_ns else none := by
    intro o run
    split at run <;> cases same run <;> simp [*]
  unwind
  all_goals intro o eq
  all_goals first
    | (cases eq; done)
    | (cases eq
       first
         | (rename_i no _
            exact ⟨rfl, up.1, rfl, .inl ⟨rfl, rfl, up.2 (by simpa using no), rfl⟩⟩)
         | (have zero : q.rto_ns = 0#u64 := by
              have := ‹¬q.rto_ns > 0#u64›
              exact UScalar.eq_of_val_eq (by scalar_tac)
            exact ⟨rfl, up.1, rfl, .inr (.inl ⟨zero, rfl, rfl⟩)⟩)
         | (have on : ¬q.rto_ns = 0#u64 := by
              have := ‹q.rto_ns > 0#u64›
              intro zero; rw [zero] at this; scalar_tac
            have gone := old ‹(if q.snd_una < bytes then ok _ else ok none) = ok _›
            first
              | exact ⟨rfl, up.1, rfl, .inr (.inr ⟨on, gone, .inr ⟨‹¬_ < bytes›, rfl⟩⟩)⟩
              | (refine ⟨rfl, up.1, rfl, .inr (.inr ⟨on, gone, .inl ⟨‹_ < bytes›, rfl, ?_⟩⟩)⟩
                 have sum := same ‹lift (U64.checked_add now q.rto_ns) = ok _›
                 have some' := ‹core.option.Option.ok_or _ _ = ok _›
                 have go := ‹core.result.Result.Insts.CoreOpsTry.branch _ = ok (.Continue _)›
                 rw [← sum] at some'
                 cases value : U64.checked_add now q.rto_ns with
                 | none => rw [value] at some'; simp only [core.option.Option.ok_or] at some'; cases same some'; simp at go
                 | some d =>
                   rw [value] at some'; simp only [core.option.Option.ok_or] at some'
                   cases same some'; cases same go; exact plus value)))

private theorem windows {q : image.SwiftGenerator} {table : swift.SwiftScaleTable} {said : swift.SwiftFeedbackKind}
    {sample : swift.SwiftFeedbackSample} {now acked : U64} :
    Holds (swift.apply_feedback_windows q table said sample now acked) fun v => SwiftStays q v.2 := by
  unfold swift.apply_feedback_windows
  unwind
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- The pace of a pair with data left: its sequence numbers and its timer stay, and it is not
    finished. -/
private theorem pace_step {q : image.SwiftGenerator} {tick now stop : U64} {st : image.GeneratorStatus} :
    Holds (swift.maybe_schedule_pace q tick st now stop) fun v => ∀ t, v.1 = .Ok t →
      SwiftStays q v.2.1 ∧ (v.2.2.2 = .Finished → q.total_bytes.val ≤ q.snd_una.val) := by
  have settles : Holds (swift.settle_status q .Blocked) fun s => s = .Finished → q.total_bytes.val ≤ q.snd_una.val := by
    unfold swift.settle_status
    unwind
    all_goals intro over
    all_goals first
      | (cases over; done)
      | (have := ‹q.snd_una ≥ q.total_bytes›; exact this)
  unfold swift.maybe_schedule_pace
  unwind
  all_goals intro t eq
  all_goals first
    | (cases eq; done)
    | (refine ⟨⟨rfl, rfl, rfl⟩, fun over => ?_⟩
       first
         | (cases over; done)
         | (have := ‹q.snd_una ≥ q.total_bytes›; exact this)
         | exact settles _ ‹swift.settle_status q _ = ok _› over)

/-- **What the reaction keeps of the pair**, and how it moves. -/
structure SwiftReacted (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState)
    (q : image.SwiftGenerator) (a : Raw) (out : SwiftReaction) : Prop where
  before : g.kind = .Swift q
  after : out.generator.kind = .Swift out.sender
  flow : out.generator.flow = g.flow
  bytes : out.generator.bytes_emitted = g.bytes_emitted
  token : out.sender.pacing_timer_payload = q.pacing_timer_payload
  rto : out.sender.rto_ns = q.rto_ns
  grows : q.snd_una.val ≤ out.sender.snd_una.val
  clock : Clock g.bytes_emitted a.key.time_ns q.rto_ns q.snd_una q.rto_deadline_ns out.sender.snd_una out.sender.rto_deadline_ns
    out.timers.superseded_rto_ns out.timers.new_rto_ns
  fixed : fixedOf out.generator = fixedOf g
  over : Idle g → Idle out.generator
  counted : Counted sel out.generator

theorem SwiftReacts.keeps {sel : Option roce_selective.HostSelectiveRoceState} {net : image.SimulationImage}
    {said : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader} {g : image.FlowGeneratorState} {a : Raw}
    {node : event.NodeId} {packet : image.PacketDescriptor} {out : SwiftReaction} (counted : Counted sel g)
    (run : SwiftReacts net said header g a out) : ∃ q, SwiftReacted sel g q a out := by
  obtain ⟨g', q', timers⟩ := out
  obtain ⟨q, table, count, departs, status, left, kind, scale, counts, step, rest, new⟩ := run
  dsimp only at step rest new
  subst new
  obtain ⟨tally, whole⟩ := Edges.swift_whole counted kind
  -- The sequence numbers stay at packet boundaries. The wrapper has the lemma, so it runs here.
  have keeps : Edges.Keeps (Edges.swift q) (Edges.swift q') := by
    obtain ⟨_, wrapped⟩ : ∃ g', scalar.swift.feedback node a packet said header net.stop_time_ns false table g q =
        ok (.Ok ⟨timers.superseded_rto_ns, timers.new_rto_ns, timers.pace_timer_ns, none⟩, g', q') := by
      refine ⟨{ g with
        next_emission := { g.next_emission with status := status, departure_time_ns := departs }
        feedback := ⟨count, left, left⟩, kind := .Swift q' }, ?_⟩
      unfold scalar.swift.feedback
      simp only [lift, bind_ok, counts, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, step,
        uncurry, core.result.Result.map_err, rest, Bool.false_eq_true, ite_false]
    exact Edges.swift_feedback whole _ wrapped
  have moves : (q.snd_una.val ≤ q'.snd_una.val ∧ q'.rto_ns = q.rto_ns ∧ Clock g.bytes_emitted a.key.time_ns q.rto_ns
      q.snd_una q.rto_deadline_ns q'.snd_una q'.rto_deadline_ns timers.superseded_rto_ns timers.new_rto_ns) ∧
      (g.next_emission.status = .Finished → status = .Finished) ∧
      (status = .Finished → q.total_bytes.val ≤ q'.snd_una.val) := by
    unfold swift.on_feedback at step
    obtain ⟨r, _, step⟩ := bound step
    cases r with
    | Err e => simp at step
    | Ok sample =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
    split at step
    · rename_i done
      cases same step
      exact ⟨⟨Nat.le_refl _, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩, id, fun _ => done⟩
    rename_i busy
    have busy : ¬q.total_bytes.val ≤ q.snd_una.val := busy
    split at step
    · cases same step
      exact ⟨⟨Nat.le_refl _, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩, id, fun over => tally.all over⟩
    obtain ⟨⟨r, q1⟩, front, step⟩ := bound step
    cases r with
    | Err e => simp at step
    | Ok o =>
    obtain ⟨total, grows, rto, clock⟩ := frontier _ front _ rfl
    simp only [uncurry, bind_ok] at step
    split at step
    · rename_i done
      cases same step
      exact ⟨⟨grows, rto, clock⟩, fun _ => rfl, fun _ => total ▸ done⟩
    rename_i more
    obtain ⟨⟨r, q2⟩, window, step⟩ := bound step
    have two := windows _ window
    cases r with
    | Err e => simp at step
    | Ok _ =>
    simp only [uncurry, bind_ok] at step
    obtain ⟨⟨r, q3, d, st⟩, pace, step⟩ := bound step
    cases r with
    | Err e => simp at step
    | Ok t =>
    obtain ⟨three, over⟩ := pace_step _ pace _ rfl
    simp only [uncurry, bind_ok] at step
    cases same step
    have una : q'.snd_una = q1.snd_una :=
      (congrArg Edges.Marks.una three.marks).trans (congrArg Edges.Marks.una two.marks)
    refine ⟨⟨by rw [una]; exact grows, (three.rto.trans two.rto).trans rto, ?_⟩,
      fun idle => absurd (tally.all idle) busy, fun idle => ?_⟩
    · rw [una, three.due.trans two.due]; exact clock
    · have := over idle
      have u2 : q2.snd_una = q1.snd_una := congrArg Edges.Marks.una two.marks
      have t2 : q2.total_bytes = q1.total_bytes := congrArg Edges.Marks.total two.marks
      rw [u2, t2, total] at this
      rw [una]; exact this
  obtain ⟨⟨grows, rto, clock⟩, idle, done⟩ := moves
  have fixed := keeps.fixed
  have total : q'.total_bytes = q.total_bytes := keeps.total
  simp only [Edges.swift] at fixed
  refine ⟨q, kind, rfl, rfl, rfl, ?_, rto, grows, clock, ?_, idle, ?_⟩
  · injection fixed
  · simp only [fixedOf, kind, fixed]
  · refine Edges.swift_counted ⟨?_, fun over => ?_⟩ keeps.whole rfl
    · rw [total]; exact tally.within
    · rw [total]; exact done over

/-- **The timer of the pair after its reaction.** -/
theorem SwiftReacted.swap {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {q : image.SwiftGenerator} {a : Raw} {out : SwiftReaction} {seq : Nat} (P : SwiftReacted sel g q a out) :
    Swap a.target.val a.key.time_ns.val (armedOf sel g) (armedOf sel out.generator)
      (out.timers.superseded_rto_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩)
      ((emits a seq (asks a.target out.sender.pacing_timer_payload out.timers.pace_timer_ns out.timers.new_rto_ns)).filter
        fun child => child.kind == .retransmissionTimeout) := by
  have := P.clock.swap (seq := seq) (token := out.sender.pacing_timer_payload) (tick := out.timers.pace_timer_ns) P.grows
  unfold armedOf
  rw [P.before, P.after]
  dsimp only
  rw [P.bytes, P.rto, ← P.token]
  exact this

/-! ## The shipped handler -/

/-- **What one successful call does to the run.** -/
structure SwiftFeeds (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor)
    (said : swift.SwiftFeedbackKind) (header : image.SwiftAckHeader) (blank children : Children) (s s' : image.HostState)
    (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState) (position : Usize) (out : SwiftReaction) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  index : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index)
  generator : s.generators.val[position.val]? = some g
  reacts : SwiftReacts x.image said header g a out
  row : s' = { s with generators := s.generators.set position out.generator, next_origin_seq := s'.next_origin_seq }
  hosts : states y.hosts = (states x.hosts).set node.state_slot.val s'
  slots : layout y.hosts = layout x.hosts
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = x.local_node
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  flag : y.has_selective_roce = x.has_selective_roce
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) packet.id.val false = .ok (packets y)
  paths : KeepsPaths x y
  sent : scalar.qp.timers node.id a out.sender.pacing_timer_payload out.timers.pace_timer_ns out.timers.new_rto_ns
    s.next_origin_seq blank = ok (.Ok (), s'.next_origin_seq, children)
  released : y.superseded_timers.val = x.superseded_timers.val ++
    (out.timers.superseded_rto_ns.map fun t => (⟨node.id, out.sender.pacing_timer_payload, t⟩ :
      scalar.SupersededTimer)).toList
  /-- The packet of the event is recorded, and nothing else. -/
  books : Completion.Wrote [.arrived packet a.key .Feedback] x y

/-- A swift reaction keeps the token of the pair, in every state. -/
private theorem token_kept {q : image.SwiftGenerator} {bytes tick stop now : U64} {st : image.GeneratorStatus}
    {table : swift.SwiftScaleTable} {said : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader} :
    Holds (swift.on_feedback q bytes tick st table said header stop now) fun v => ∀ t, v.1 = .Ok t →
      v.2.1.pacing_timer_payload = q.pacing_timer_payload := by
  have one : ∀ {ack sample}, Holds (swift.apply_feedback_frontier q bytes said ack sample now) fun v =>
      v.2.pacing_timer_payload = q.pacing_timer_payload := by
    unfold swift.apply_feedback_frontier; unwind; all_goals rfl
  have two : ∀ (q : image.SwiftGenerator) sample acked, Holds (swift.apply_feedback_windows q table said sample now acked)
      fun v => v.2.pacing_timer_payload = q.pacing_timer_payload := by
    intro q sample acked; unfold swift.apply_feedback_windows; unwind; all_goals rfl
  have three : ∀ q : image.SwiftGenerator, Holds (swift.maybe_schedule_pace q tick st now stop)
      fun v => v.2.1.pacing_timer_payload = q.pacing_timer_payload := by
    intro q; unfold swift.maybe_schedule_pace; unwind; all_goals rfl
  unfold swift.on_feedback
  unwind
  all_goals intro t eq
  all_goals first
    | (cases eq; done)
    | rfl
    | exact one _ ‹swift.apply_feedback_frontier _ _ _ _ _ _ = ok _›
    | exact (three _ _ ‹swift.maybe_schedule_pace _ _ _ _ _ = ok _›).trans
        ((two _ _ _ _ ‹swift.apply_feedback_windows _ _ _ _ _ _ = ok _›).trans
          (one _ ‹swift.apply_feedback_frontier _ _ _ _ _ _ = ok _›))

/-- **`host_swift_feedback_arrival` on the shipped code.** -/
theorem swift_fed {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {said : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (scaled : Scaled x)
    (run : scalar.host.TransitionState.host_swift_feedback_arrival x node a packet said header blank =
      ok (.Ok (), y, children)) :
    ∃ s s' i g position out, SwiftFeeds x y node a packet said header blank children s s' i g position out := by
  unfold scalar.host.TransitionState.host_swift_feedback_arrival at run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok flow =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨r, x0⟩, log, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨⟨r, x1⟩, mark, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  have ends : scalar.host.TransitionState.deliver false x node.id a packet .Feedback = ok (.Ok (), x1) := by
    simp only [scalar.host.TransitionState.deliver, log, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      scalar.TransitionState.mark_terminal_mode, mark, Bool.false_eq_true, ite_false]
  obtain ⟨settled, store', drop, paths⟩ := HostReply.delivered (.inr rfl) store ends
  obtain ⟨hosts1, image1, node1, ledger1, timers1, flag1, switches1⟩ : x1.hosts = x.hosts ∧
      x1.image = x.image ∧ x1.local_node = x.local_node ∧ x1.tcp_sent_segments = x.tcp_sent_segments ∧
      x1.superseded_timers = x.superseded_timers ∧ x1.has_selective_roce = x.has_selective_roce ∧ (x1.switch_states = x.switch_states ∧
        x1.switch_queue_bytes = x.switch_queue_bytes ∧ x1.switch_pfc_orders = x.switch_pfc_orders) := by
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have whole1 := node1.trans whole
  -- The pair is read.
  obtain ⟨⟨r, back⟩, lend, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s, i, host, slot, rfl, vgens, -, -, -, -, -⟩ := stages_lent whole1 lend
  simp only [uncurry] at run
  obtain ⟨⟨o, index1⟩, first, run⟩ := bound run
  obtain rfl : index1 = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  simp only [uncurry] at run
  cases o with
  | none => cases same run
  | some position =>
  obtain ⟨g, get, run⟩ := bound run
  have at' : s.generators.val[position.val]? = some g := by
    rw [vgens] at get
    unfold stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index Slice.index_usize at get
    split at get
    · simp at get
    · rename_i eq; cases same get; exact eq
  cases kind : g.kind <;> rw [kind] at run
  case Swift q =>
    simp only [lent_back lend] at run
    obtain ⟨r, table, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok t =>
    have scale := scale_read whole1 (fun {_ _ _ _ _ _} => by unfold Scaled at scaled; rw [hosts1]; exact scaled) host at' kind table
    simp only [bind_ok] at run
    -- The pair reacts.
    obtain ⟨⟨r, back1⟩, lend1, run⟩ := bound run
    cases r with
    | Err e => cases same run
    | Ok p =>
    obtain ⟨v1, index2⟩ := p
    obtain ⟨s1, i1, host1, slot1, rfl, vgens1, vstages1, -, vpay1, vseq1, put1⟩ := stages_lent whole1 lend1
    obtain rfl := Option.some.inj (host.symm.trans host1)
    obtain rfl := Option.some.inj (slot.symm.trans slot1)
    simp only [uncurry] at run
    obtain ⟨⟨g1, restore⟩, take, run⟩ := bound run
    obtain ⟨rfl, stored⟩ : g = g1 ∧ ∀ g', (restore g').items.val = s.generators.val.set position.val g' := by
      rw [vgens1] at take
      unfold stage_index.ProbedTable.into_item Slice.index_mut_usize at take
      obtain ⟨⟨t1, put⟩, borrow, take⟩ := bound take
      obtain ⟨t2, read, borrow⟩ := bound borrow
      cases same borrow; cases same take
      refine ⟨?_, fun g' => by simp [lentSenders]; rfl⟩
      unfold Slice.index_usize at read
      split at read
      · simp at read
      · rename_i eq; cases same read; exact Option.some.inj (at'.symm.trans eq)
    simp only [uncurry] at run
    obtain ⟨⟨r, g', q'⟩, react, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok fo =>
    obtain ⟨timers, reacts, released, fresh, tick⟩ := reacted (net := x1.image) kind scale react
    simp only [uncurry, bind_ok] at run
    obtain ⟨hs1, eq1, own1, index1', form1⟩ := put1 (restore g') v1.stages v1.next_payload_seq v1.next_origin_seq i.index
    rw [eq1] at run
    obtain ⟨x2, supersede, run⟩ := bound run
    obtain ⟨ts, rfl, asked⟩ := superseded supersede
    obtain ⟨trace, _, run⟩ := bound run
    -- The timers are sent.
    obtain ⟨⟨r, back2⟩, lend2, run⟩ := bound run
    cases r with
    | Err e => cases same run
    | Ok p =>
    obtain ⟨v2, index3⟩ := p
    obtain ⟨s2, i2, host2, slot2, rfl, vgens2, vstages2, -, vpay2, vseq2, put2⟩ :=
      stages_lent (x := { x1 with hosts := hs1, superseded_timers := ts, mechanism_transitions := trace }) whole1 lend2
    simp only [uncurry] at run
    obtain ⟨⟨r, last, out1⟩, sent, run⟩ := bound run
    obtain ⟨hs2, eq2, own2, index2', form2⟩ := put2 v2.generators v2.stages v2.next_payload_seq last i2.index
    cases same run
    dsimp only at eq2
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp host
    obtain ⟨insideI, hereI⟩ := List.getElem?_eq_some_iff.mp slot
    have host2 : (states hs1)[node.state_slot.val]? = some s2 := host2
    have slot2 : (indices hs1)[node.state_slot.val]? = some i2 := slot2
    have own2 : states hs2 = (states hs1).set _ _ := own2
    have index2' : indices hs2 = (indices hs1).set _ _ := index2'
    have kept1 : indices hs1 = indices x1.hosts := by rw [index1']; exact hereI ▸ List.set_getElem_self insideI
    have kept2 : indices hs2 = indices hs1 := by
      obtain ⟨insideJ, hereJ⟩ := List.getElem?_eq_some_iff.mp slot2
      rw [index2']; exact hereJ ▸ List.set_getElem_self insideJ
    rw [own1, List.getElem?_set_self inside] at host2
    obtain rfl := Option.some.inj host2
    have token : q'.pacing_timer_payload = q.pacing_timer_payload := by
      obtain ⟨q0, _, _, _, _, _, kind0, _, _, step, _⟩ := reacts
      obtain rfl := image.FlowGeneratorKind.Swift.inj (kind.symm.trans kind0)
      exact token_kept _ step _ rfl
    have gens : keptSenders (restore g') = s.generators.set position g' :=
      (alloc.vec.Vec.eq_iff ..).mpr (by change (restore g').items.val = _; rw [stored]; simp)
    rw [hosts1] at host slot own1
    rw [image1] at reacts
    rw [← token] at asked sent
    rw [released] at asked
    rw [fresh, tick, vseq2] at sent
    refine ⟨s, { s with generators := s.generators.set position g', next_origin_seq := last }, i, g, position,
      ⟨g', q', timers⟩, host, slot, first, at', reacts, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rw [eq2]
    · change states hs2 = _
      rw [own2, own1, List.set_set, vgens2, vstages2, vpay2]
      congr 1
      rw [← gens, vstages1, vpay1]
      rfl
    · exact Prod.ext (kept2.trans (kept1.trans (by rw [hosts1]; rfl))) ((form2.trans form1).trans (by rw [hosts1]; rfl))
    · exact switches1
    · exact node1
    · exact image1
    · exact ledger1
    · exact flag1
    · exact store'
    · exact drop
    · exact paths.around rfl rfl rfl rfl rfl
    · rw [vseq1] at sent; exact sent
    · rw [← timers1]; exact asked
    · exact (quiet_wrote store (.inr rfl) ⟨x.hosts, x.spray, x.mechanism_transitions, rfl⟩ ends).frame rfl rfl
  all_goals cases same run

/-! ## The case -/

/-- **What Swift feedback does to its host.** The first sender of the packet's flow reacts, and
    no packet joins the queue. -/
def swiftFeedback (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet said header position i g out, Brings sent a packet ∧ Into.SwiftSays packet.kind said header ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      SwiftReacts input.privateState.rest.net said header g a out ∧
      plan = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                  generators := input.privateState.rest.state.generators.set position out.generator } }
               wake := input.privateState.wake, waiting := input.privateState.waiting
               join := ⟨false, [], [], [], input.serviceQueue⟩
               ops := asks a.target out.sender.pacing_timer_payload out.timers.pace_timer_ns out.timers.new_rto_ns
               ends := some .Feedback } ∧
      timer = out.timers.superseded_rto_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩

/-- The kind of the packet gives the word and the header. -/
theorem swift_says_once {kind : image.PacketKind} {said said' : swift.SwiftFeedbackKind} {header header' : image.SwiftAckHeader}
    (one : Into.SwiftSays kind said header) (two : Into.SwiftSays kind said' header') : said = said' ∧ header = header' := by
  cases kind <;> cases said <;> first
    | exact one.elim
    | (cases said' <;> first
        | exact two.elim
        | (obtain rfl : _ = header := one
           obtain rfl : _ = header' := two
           exact ⟨rfl, rfl⟩))

theorem swiftFeedback_once {sent : Sent} {k input a plan plan' timer timer'}
    (one : swiftFeedback sent k input a plan timer) (two : swiftFeedback sent k input a plan' timer') :
    plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, said, header, position, i, g, out, came, word, index, first, sender, reacts, rfl, rfl⟩ := one
  obtain ⟨p', said', header', position', i', g', out', came', word', index', first', sender', reacts', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain ⟨rfl, rfl⟩ := swift_says_once word word'
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain rfl := Option.some.inj (Prod.mk.inj (same (first.symm.trans first'))).1
  obtain rfl := Option.some.inj (sender.symm.trans sender')
  obtain rfl := reacts.once reacts'
  exact ⟨rfl, rfl⟩

/-- The packet of the event is Swift feedback. -/
def SwiftAnswers (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e said header, packets x a.payload.val = some e ∧ Into.SwiftSays e.descriptor.kind said header

/-- **Swift feedback at a host** is the step `swiftFeedback`, in every run with Swift. -/
theorem swift_feedback_arrival {image : SimulationImage (family (Role Kept))} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (enters : Into.Enters d Into.swiftly) (scaled : ∀ {x s}, reached x s → Scaled x)
    (includes : ∀ {input a plan timer}, swiftFeedback fix.content .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads false net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (given : Fits image net reached) (swifts : SwiftTokens image net)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival SwiftAnswers := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  obtain ⟨e, said, header, stored, spoken⟩ := case
  obtain ⟨s, s', i, g, position, out, F⟩ := swift_fed real.whole real.store (scaled there)
    (Into.swift_feedback enters (hosted_by (Prod.mk.inj role).1) call real.store stored spoken ran)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have sent := F.sent
  rw [own] at sent
  obtain ⟨rows, batch, wires, rings⟩ := asked sent
  let ops := asks a.target out.sender.pacing_timer_payload out.timers.pace_timer_ns out.timers.new_rto_ns
  have count : s'.next_origin_seq.val = s.next_origin_seq.val + ops.length := by
    have := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result batch).2.1, this]
  have still := run.still there
  have inside := List.mem_of_getElem? F.host
  have sender := List.mem_of_getElem? F.generator
  obtain ⟨q, P⟩ := F.reacts.keeps (node := n.id) (packet := e.descriptor) (at_host still.counted F.host g sender)
  have other : (image.packetIdentity out.sender.pacing_timer_payload.val).kind = .rocePacingTimer := by
    rw [P.token]; exact swifts.here still inside sender (by simp [swiftToken, fixedOf, P.before])
  have flows : g.flow = e.descriptor.flow := found_flow still F.host F.index F.first F.generator
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have rest : (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s').rest =
      { (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest with state := erase s' } := by
    refine rest_of (by rw [F.row]) (by rw [F.row]) fun id => ?_
    exact flows_of F.generator (show s'.generators = _ by rw [F.row]) P.flow id
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have back : kindOf e.descriptor.kind = .feedback := by
    cases is : e.descriptor.kind <;> cases said <;> rw [is] at spoken <;> first | exact spoken.elim | rfl
  have does : replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)) a _ _ :=
    includes ⟨e.descriptor, said, header, position, i, g, out, (brought run there live.1 call stored).1, spoken,
      F.index, F.first, F.generator, F.reacts, rfl, rfl⟩
  obtain ⟨others, old', new⟩ := one_timer (sel := s.roce_selective) (given.distinct still inside) F.generator P.flow
  refine answering (SPRAY := false) (ends := some .Feedback) (mark := none) (reply := none) (later := []) (echoes := false) (ops := ops) (rows := rows)
    (req := out.timers.superseded_rto_ns.map fun t => ⟨n.id, out.sender.pacing_timer_payload, t⟩)
    (timer := out.timers.superseded_rto_ns.map fun t => ⟨.roce out.sender.pacing_timer_payload.val, t.val⟩)
    owned ids distinct listed run given buf held rest' sync wf live mem owner rfl role ran (s := s) (s' := s')
    ⟨F.host, F.hosts, F.slots, F.switches, F.whole.trans real.whole, F.net, F.ledger, F.flag, F.store,
      ⟨_, named ▸ F.ends, by simp, rfl⟩, by rw [F.row]; rfl, F.paths.weaken fun _ => False.elim, by rw [F.row], by rw [F.row], by rw [F.row],
      count⟩ rfl batch wires ?_
    (renewed_one F.generator (by rw [F.row]) (by rw [F.row]) P.fixed P.over (fun _ => P.counted) (by rw [F.row]; rfl)
      (fun _ kind => nomatch P.before.symm.trans kind) (by rw [F.row]) (indexed := .still (by rw [F.row]; rfl) rfl)) ?_
    F.released (fun _ => feedback_effect once armed kindN owner call (flow := g.flow.val)
      (by rw [listed.packet identity]; exact back) (by rw [listed.packet identity, flows]; rfl)
      (host_state mem kindN sync F.host) does others fun seq => ?_) (by simp) (by simp) (by simp)
    (fun m _ p => .inl (held_host F.host F.hosts F.switches.1 fun _ _ => by rw [F.row])) ?_
    (logged := ⟨e, stored, F.books⟩) (now := no_wakes wires fun row inside is => by
      obtain ⟨_, _, timer, _⟩ := rings row inside
      rcases timer with k | k <;> rw [is] at k <;> cases k)
  · intro row inside
    obtain ⟨target, plain, timer, token⟩ := rings row inside
    exact ⟨target, plain, .inr (timer.imp_left fun is => ⟨is, .inl (token ▸ other)⟩)⟩
  · cases out.timers.superseded_rto_ns with
    | none => trivial
    | some t => exact ⟨congrArg UScalar.val own.symm, rfl, rfl⟩
  · rw [armed_row]
    refine Eq.mpr (congrArg₂ (Swap _ _ · · _ _) old' new) ?_
    exact P.swap
  · intro R N l new'
    have wake : N.wake = R.wake := by change s'.tx_ready_pending = s.tx_ready_pending; rw [F.row]
    rw [wake, show N.rest = { R.rest with state := erase s' } from rest, F.row]
    exact does

end DispatchProof.HostArm
