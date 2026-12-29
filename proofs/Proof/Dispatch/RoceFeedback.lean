import Proof.Dispatch.HostTimeout
import Proof.Dispatch.ReactionArm
import Proof.Dispatch.Selecting
import Proof.Dispatch.Settles
import Proof.Dispatch.Unrecorded
import Proof.Roce.Feedback

/-! # Go-back-N feedback at its sender, on the shipped code

`roceHears` is Go-back-N's part of the shared step `pairReplies`. It names the shipped functions in the order in which the
handler calls them. `roce_heard` proves that `host_roce_feedback_arrival` takes this step, and `roce_spared` what it keeps
of the pair. `Proof/Roce/Feedback.lean` compares the same functions with the RoCE state machine. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or lift

/-! ## The step of the protocol -/

/-- The packet is Go-back-N feedback with this header. -/
def Says (kind : image.PacketKind) (header : image.RoceAckHeader) (nack : Bool) : Prop :=
  kind = if nack then .RoceNack header else .RoceAck header

theorem Says.once {kind : image.PacketKind} {header header' : image.RoceAckHeader} {nack nack' : Bool}
    (one : Says kind header nack) (two : Says kind header' nack') : header = header' ∧ nack = nack' := by
  unfold Says at one two
  rw [one] at two
  cases nack <;> cases nack' <;> simp at two <;> exact ⟨two, rfl⟩

/-- **The acknowledgment that ends a pair**, with the time at which its packet was sent and the bytes of
    the packet. The window reached the last byte in this call. -/
def pairEnded (before after total : U64) (ack : U64 × U64 × U64) : Option (U64 × U64 × U64) :=
  if before.val < total.val ∧ total.val ≤ after.val then some ack else none

/-- **The reaction of one pair to its feedback.** It is counted. The controller applies its instants up to now, the window
    moves, and the echo cuts the rate. Then the pair looks at its next turn. The flow has no selective record. -/
def roceHears : Hears := fun net packet _ sel link _ g a out =>
  ∃ header nack r g0 timers una g1 r1, Says packet.kind header nack ∧ Bare sel packet.flow ∧ g.kind = .Roce r ∧
    scalar.qp.note_feedback g a.target = ok (.Ok (), g0) ∧
    scalar.qp.feedback g0 r a.target a packet header nack net.stop_time_ns false = ok (.Ok (timers, none, una), g1, r1) ∧
    out = ⟨⟨g1, sel, timers.tick_ns, timers.timer_ns⟩, link, r1.pacing_timer_payload, timers.superseded_ns,
      pairEnded una r1.snd_una r1.pacer.total_bytes
        (header.acknowledgment, header.echoed_sent_time_ns, core.convert.num.FromU64U32.from header.acknowledged_bytes)⟩

theorem roceHears_once {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out out' : Reaction} (one : roceHears net packet hops sel link position g a out)
    (two : roceHears net packet hops sel link position g a out') : out = out' := by
  obtain ⟨header, nack, r, g0, timers, una, g1, r1, said, _, kind, note, step, rfl⟩ := one
  obtain ⟨header', nack', r', g0', timers', una', g1', r1', said', _, kind', note', step', rfl⟩ := two
  obtain ⟨rfl, rfl⟩ := said.once said'
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  cases same (note.symm.trans note')
  cases same (step.symm.trans step')
  rfl

/-! ## The parts of the reaction -/

/-- **The feedback step is `acknowledge` and then `settle`.** Between them only the controller changes. -/
theorem roce_parts {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {node : event.NodeId}
    {a : Raw} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack full : Bool} {stop una : U64}
    {timers : scalar.qp.Timers} {row : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.qp.feedback g r node a packet header nack stop full = ok (.Ok (timers, row, una), g', r')) :
    scalar.qp.feedback g r node a packet header nack stop false = ok (.Ok (timers, none, una), g', r') ∧ una = r.snd_una ∧
    ∃ c c' r1, scalar.qp.acknowledge g { r with controller := c } packet header.acknowledgment nack a.key.time_ns =
        ok (.Ok (timers.superseded_ns, timers.timer_ns), g, r1) ∧
      scalar.qp.settle g { r1 with controller := c' } a.key.time_ns stop = ok (.Ok timers.tick_ns, g', r') := by
  unfold scalar.qp.feedback at run ⊢
  obtain ⟨⟨o, before⟩, h1, run⟩ := bound run
  rw [h1, bind_ok]
  simp only [uncurry] at run ⊢
  obtain ⟨advance, h2, run⟩ := bound run
  rw [h2, bind_ok]
  obtain ⟨⟨res, g1, r1⟩, h3, run⟩ := bound run
  rw [h3, bind_ok]
  cases res with
  | Err e => simp at run
  | Ok val =>
  obtain ⟨old, new⟩ := val
  obtain rfl := (RoceProof.acknowledge_spec h3).1.symm
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run ⊢
  obtain ⟨⟨g2, r2, froze⟩, h4, run⟩ := bound run
  rw [h4, bind_ok]
  dsimp only [uncurry]
  obtain ⟨rfl, rfl⟩ : g = g2 ∧ r1 = r2 := by
    split at h4
    · obtain ⟨_, _, h4⟩ := bound h4; cases same h4; exact ⟨rfl, rfl⟩
    · cases same h4; exact ⟨rfl, rfl⟩
  obtain ⟨⟨r3, advance1⟩, h5, run⟩ := bound run
  rw [h5, bind_ok]
  dsimp only [uncurry]
  obtain ⟨c3, rfl⟩ : ∃ c, r3 = { r1 with controller := c } := by
    split at h5
    · obtain ⟨⟨_, _⟩, _, h5⟩ := bound h5
      dsimp only [uncurry] at h5
      obtain ⟨_, _, h5⟩ := bound h5; obtain ⟨_, _, h5⟩ := bound h5; obtain ⟨_, _, h5⟩ := bound h5
      cases same h5; exact ⟨_, rfl⟩
    · cases same h5; exact ⟨_, rfl⟩
  obtain ⟨⟨r4, echoed⟩, h6, run⟩ := bound run
  rw [h6, bind_ok]
  dsimp only [uncurry]
  obtain rfl : r4 = { r1 with controller := c3 } := by
    split at h6
    · obtain ⟨_, _, h6⟩ := bound h6; cases same h6; rfl
    · cases same h6; rfl
  obtain ⟨⟨r5, advance2⟩, h7, run⟩ := bound run
  rw [h7, bind_ok]
  dsimp only [uncurry]
  obtain ⟨c5, rfl⟩ : ∃ c, r5 = { r1 with controller := c } := by
    split at h7
    · obtain ⟨⟨_, _⟩, _, h7⟩ := bound h7
      dsimp only [uncurry] at h7
      obtain ⟨_, _, h7⟩ := bound h7; obtain ⟨_, _, h7⟩ := bound h7; obtain ⟨_, _, h7⟩ := bound h7
      cases same h7; exact ⟨_, rfl⟩
    · cases same h7; exact ⟨_, rfl⟩
  obtain ⟨⟨res, g6, r6⟩, h8, run⟩ := bound run
  rw [h8, bind_ok]
  cases res with
  | Err e => simp at run
  | Ok tick =>
  simp only [bind_ok, uncurry] at run ⊢
  simp only [Bool.false_eq_true, ite_false]
  have last : ⟨old, new, tick⟩ = timers ∧ r.snd_una = una ∧ g6 = g' ∧ r6 = r' := by
    repeat' first
      | (cases same run; exact ⟨rfl, rfl, rfl, rfl⟩)
      | split at run
      | (obtain ⟨_, _, run⟩ := bound run)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := last
  exact ⟨rfl, rfl, before, c5, r1, h3, h8⟩

/-- **An acknowledgment follows the rule of the timer** (`Clock`). -/
private theorem acknowledge_rearms {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {packet : image.PacketDescriptor} {ack now : U64} {nack : Bool} :
    Sizes.Holds (scalar.qp.acknowledge g r packet ack nack now) fun v => ∀ old new, v.1 = .Ok (old, new) →
      Clock now r.rto_ns (r.snd_una < g.bytes_emitted) (v.2.2.snd_una < g.bytes_emitted) r.rto_deadline_ns v.2.2.rto_deadline_ns
        old new := by
  unfold scalar.qp.acknowledge
  repeat' first
    | refine Sizes.Holds.back fun _ => ?_
    | refine Sizes.Holds.bind fun _ _ => ?_
    | refine Sizes.Holds.pure ?_
    | refine Sizes.Holds.either (fun _ => ?_) (fun _ => ?_)
    | split
  all_goals intro old' new' eq
  all_goals first
    | (cases eq; done)
    | (cases eq; exact .inl ⟨rfl, rfl, .rfl, rfl⟩)
    | cases eq
  all_goals first
    | (have off : r.rto_ns = 0#u64 := by_contra fun some' => ‹¬(r.rto_ns != 0#u64) = true› (bne_iff_ne.mpr some')
       exact .inr (.inl ⟨off, rfl, rfl⟩))
    | (have on : r.rto_ns ≠ 0#u64 := bne_iff_ne.mp ‹(r.rto_ns != 0#u64) = true›
       have before := branched ‹(if r.snd_una < g.bytes_emitted then ok (some r.rto_deadline_ns) else ok none) = ok _›
       first
         | exact .inr (.inr ⟨on, before, .inr ⟨by assumption, rfl⟩⟩)
         | exact .inr (.inr ⟨on, before, .inl ⟨by assumption, rfl,
             timer_sum ‹lift (U64.checked_add now r.rto_ns) = ok _› ‹core.option.Option.ok_or _ _ = ok _› (by assumption)⟩⟩))

/-! ## What the reaction keeps -/

/-- **What Go-back-N's reaction keeps**, for an acknowledgment at a packet edge. -/
theorem roce_spared {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out : Reaction} (reacts : roceHears net packet hops sel link position g a out)
    (own : g.flow = packet.flow) (counted : Counted sel g)
    (edge : ∀ n size total, (factsOf packet).edge = some n → grid g = some (size, total) → Edge size total n) : Spared sel g a out := by
  obtain ⟨header, nack, r, g0, timers, una, g1, r1, said, bare, kind, note, step, rfl⟩ := reacts
  rw [← own] at bare
  obtain ⟨back, absent⟩ := bare
  obtain ⟨n, rfl, _⟩ := RoceProof.note_spec note
  have tally := Edges.roce_tally counted kind absent
  have place : (Edges.roce r).edge header.acknowledgment.val := by
    refine edge _ _ _ ?_ (by rw [grid, kind]; rfl)
    unfold Says at said
    cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at said <;> simp [factsOf, edgeOf, said]
  have keeps : Edges.Keeps (Edges.roce r) (Edges.roce r1) := Edges.roce_feedback tally.whole place _ step
  obtain ⟨_, before, c, c', r2, ack, settle⟩ := roce_parts step
  subst before
  have M := (RoceProof.acknowledge_spec ack).2
  have clock := acknowledge_rearms _ ack _ _ rfl
  obtain ⟨armed, rfl, kind1, S⟩ := roce_settles settle
  have pacer : r2.pacer = r.pacer := congrArg (·.pacer) M.sender
  have token : r2.pacing_timer_payload = r.pacing_timer_payload := congrArg (·.pacing_timer_payload) M.sender
  have rto : r2.rto_ns = r.rto_ns := congrArg (·.rto_ns) M.sender
  have grows : r.snd_una.val ≤ r2.snd_una.val := M.una ▸ Nat.le_max_left ..
  have flow : g1.flow = g.flow := S.flow
  have bytes : g1.bytes_emitted = g.bytes_emitted := S.bytes
  have done : r.pacer.total_bytes.val ≤ r2.snd_una.val → Idle g1 := fun all => S.done (by rw [pacer]; exact all)
  have just : Idle g1 → r.pacer.total_bytes.val ≤ r2.snd_una.val := fun idle => (S.just idle).elim
    (fun all => by rw [← pacer]; exact all) fun old => (tally.counts.all old).trans grows
  have within : g.bytes_emitted.val ≤ r.pacer.total_bytes.val := tally.counts.within
  have free := recordFor_none absent
  exact
    { fixed := by
        have fixed := keeps.fixed
        unfold fixedOf
        dsimp only
        rw [kind, kind1, flow]
        exact congrArg _ fixed
      over := fun idle => done ((tally.counts.all idle).trans grows)
      pair := fun t tcp => by rw [kind] at tcp; cases tcp
      token := by unfold fixedOf; rw [kind]; exact congrArg some token.symm
      records := rfl
      kept := fun _ _ => rfl
      others := fun _ => id
      counted := Edges.roce_counted (tally.keeps keeps ⟨by rw [bytes, keeps.total]; exact within,
        fun idle => by rw [keeps.total]; exact just idle⟩) kind1 (flow ▸ absent) S.ready
      swap := fun seq => by
        have rule := clock.swap (seq := seq) (token := r.pacing_timer_payload) (tick := timers.tick_ns) grows.trans_lt
        unfold armedOf
        dsimp only
        rw [kind, kind1]
        dsimp only
        rw [flow, free, bytes, rto, token]
        exact rule
      quits := fun ends => by
        have all : r.pacer.total_bytes.val ≤ r2.snd_una.val := by
          by_contra not
          refine ends (ite_eq_right fun both => not ?_)
          rw [← pacer]; exact both.2
        refine ⟨done all, ?_⟩
        unfold armedOf
        dsimp only
        rw [kind1]
        dsimp only
        rw [flow, free, bytes]
        exact ite_eq_right (by simp only [decide_eq_true_eq]; omega) }

/-! ## The shipped handler -/

/-- **`host_remote_arrival` sends Go-back-N feedback to its handler**, also in a run with selective RoCE. -/
theorem roce_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceAckHeader}
    {nack : Bool} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (spoken : Says e.descriptor.kind header nack)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_roce_feedback_arrival x node a e.descriptor header nack blank =
      ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  unfold Says at spoken
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    cases nack <;>
    · simp only [Bool.false_eq_true, ite_false, ite_true] at spoken
      rw [spoken] at selective
      cases same selective
      simp only [uncurry, bind_ok, Bool.false_eq_true, ite_false] at run
      obtain ⟨r2, _, run⟩ := bound run
      cases r2 with
      | Err e => simp at run
      | Ok flow =>
      simp only [bind_ok, spoken] at run
      exact run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    cases nack <;>
    · simp only [Bool.false_eq_true, ite_false, ite_true] at spoken
      simp only [bind_ok, spoken] at run
      exact run

/-- The priority of a flow is the one of its descriptor. -/
theorem priority_of {x : Rust} {id : event.FlowId} {flow : image.FlowDescriptor}
    (run : scalar.TransitionState.flow x id = ok (.Ok flow)) :
    scalar.image_flow_priority x.image id = ok (.Ok flow.priority) := by
  unfold scalar.TransitionState.flow at run
  unfold scalar.image_flow_priority
  rw [run]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

/-- **`host_roce_feedback_arrival` on the shipped code** is the reaction `roceHears`, the question to the card, and the end of
    the pair. -/
theorem roce_heard {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank out : Children}
    {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool}
    (real : Real (hostStorage sentBits) x) (owner : node.id = a.target) (stored : packets x a.payload.val = some e)
    (said : Says e.descriptor.kind header nack)
    (bare : ∀ s, (states x.hosts)[node.state_slot.val]? = some s → Bare s.roce_selective e.descriptor.flow)
    (run : scalar.host.TransitionState.host_roce_feedback_arrival x node a e.descriptor header nack blank = ok (.Ok (), y, out)) :
    Heard false roceHears x y node a blank out := by
  unfold scalar.host.TransitionState.host_roce_feedback_arrival at run
  obtain ⟨⟨r, z⟩, deliver, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  have C := consumed real.store deliver
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨r, z1, rows, out1⟩, react, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok settled =>
  simp only [bind_ok, uncurry] at run
  obtain ⟨z2, replaced, run⟩ := bound run
  obtain ⟨z3, publish, run⟩ := bound run
  obtain ⟨transitions, rfl⟩ := published publish
  obtain ⟨⟨r, w, mid⟩, ask, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [bind_ok, uncurry] at run
  unfold scalar.host.TransitionState.roce_feedback at react
  obtain ⟨r, routed, react⟩ := bound react
  cases r with
  | Err e => simp at react
  | Ok flow =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at react
  obtain ⟨b, _, react⟩ := bound react
  cases b with
  | true => simp at react
  | false =>
  simp only [Bool.false_eq_true, ite_false] at react
  obtain ⟨full, _, react⟩ := bound react
  obtain ⟨⟨r1, back⟩, borrow, react⟩ := bound react
  simp only [uncurry] at react
  cases r1 with
  | Err e => cases same react
  | Ok o =>
  cases o with
  | none => cases same react
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨s, i, g, L, rfl⟩ := lent (C.whole.trans real.whole) borrow
  simp only at react
  have g_eq : (SourceTick.view s g z.packets).generator = g := rfl
  rw [g_eq] at react
  cases kind : g.kind <;> simp only [kind] at react
  case Roce r =>
    obtain ⟨waited, was, react⟩ := bound react
    obtain ⟨⟨r2, g0⟩, note, react⟩ := bound react
    cases r2 with
    | Err e => simp at react
    | Ok _ =>
    simp only [bind_ok, uncurry] at react
    obtain ⟨before, _, react⟩ := bound react
    obtain ⟨⟨r3, g1, r1⟩, step, react⟩ := bound react
    cases r3 with
    | Err e => simp at react
    | Ok val =>
    obtain ⟨timers, row, una⟩ := val
    simp only [bind_ok, uncurry] at react
    obtain ⟨_, _, react⟩ := bound react
    obtain ⟨_, _, react⟩ := bound react
    obtain ⟨_, _, react⟩ := bound react
    obtain ⟨⟨r4, pfc⟩, seat, react⟩ := bound react
    cases r4 with
    | Err e => simp at react
    | Ok _ =>
    simp only [bind_ok, uncurry] at react
    obtain ⟨⟨r5, cursor, out2⟩, sent, react⟩ := bound react
    cases r5 with
    | Err e => simp at react
    | Ok _ =>
    simp only [bind_ok, uncurry] at react
    -- The result, for a pair that may end here.
    have tail := run
    obtain ⟨rfl, rfl, rfl⟩ : settled = ⟨r1.pacing_timer_payload, timers.superseded_ns,
          decide (una < r1.pacer.total_bytes) && decide (r1.snd_una ≥ r1.pacer.total_bytes)⟩ ∧
        z1 = back (.Ok (some (position, { SourceTick.view s g z.packets with
          generator := g1, pfc := pfc, port := { (SourceTick.view s g z.packets).port with next_origin_seq := cursor } }))) ∧
        out1 = out2 := by
      split at react <;> cases same react <;> simp [*]
    let new : Reaction := ⟨⟨g1, s.roce_selective, timers.tick_ns, timers.timer_ns⟩, s.pfc, r1.pacing_timer_payload,
      timers.superseded_ns, pairEnded una r1.snd_una r1.pacer.total_bytes
        (header.acknowledgment, header.echoed_sent_time_ns, core.convert.num.FromU64U32.from header.acknowledged_bytes)⟩
    have quiet := (roce_parts step).1
    rw [owner] at note quiet
    have R : Reacted roceHears x _ node a e.descriptor blank out1 s i g position new pfc cursor :=
      L.reacted (transitions := transitions) C (out := new)
        ⟨header, nack, r, g0, timers, una, g1, r1, said, bare s (by rw [← C.hosts]; exact L.state), kind, note, quiet, rfl⟩
        (Linked.refl _ _) (priority_of routed) was seat sent replaced
    refine ⟨e, _, w, out1, mid, s, i, g, position, new, pfc, cursor, stored, ?_, R, ask, ?_⟩
    · unfold Says at said
      cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at said <;> rw [said] <;> rfl
    · change AfterPair false w y node a e.descriptor (pairEnded _ _ _ _) mid out
      unfold pairEnded
      by_cases ends : una.val < r1.pacer.total_bytes.val ∧ r1.pacer.total_bytes.val ≤ r1.snd_una.val
      · rw [ite_eq_left ends]
        rw [ite_eq_left (by simpa using ends)] at tail
        obtain ⟨causes0, start, tail⟩ := bound tail
        obtain ⟨bytes, count, tail⟩ := bound tail
        obtain ⟨⟨r6, w1, causes⟩, complete, tail⟩ := bound tail
        cases r6 with
        | Err e => simp at tail
        | Ok _ =>
        simp only [uncurry, bind_ok] at tail
        exact ⟨causes0, w1, causes, start, by rw [same count]; exact complete, tail⟩
      · rw [ite_eq_right ends]
        rw [ite_eq_right (by simpa using ends)] at tail
        cases same tail
        exact ⟨rfl, rfl⟩
  all_goals cases same react

/-! ## The case of the arm -/

/-- The packet of the event is Go-back-N feedback. -/
def Feedback (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header nack, packets x a.payload.val = some e ∧ Says e.descriptor.kind header nack

/-- **Go-back-N feedback at its sender** is the shared step with the reaction `roceHears`. The flow has no selective record,
    because feedback of a selective flow has no packet edge in its header (`Edges.cumulative_feedback`). -/
theorem roce_feedback {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (includes : ∀ {input a plan timer}, pairReplies fix.content fix.carried roceHears .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (separate : Edges.Separate net) (selecting : SPRAY = true → Selecting net)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Feedback := by
  refine pair_feedback (hears := roceHears) owned ids distinct includes once listed armed run given begin' sized ?_
    (fun heard _ => roce_spared heard) buf held rest'
  intro x y before n a old children there real case own _ ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, nack, stored, said⟩ := case
  have still := run.still there
  have cumulative : Edges.Cumulative net e.descriptor.flow := by
    refine Edges.cumulative_feedback separate (factsOf e.descriptor) ((run.fits there a.payload.val _
      (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)).imp_right (sized _).1) ?_ header.acknowledgment.val ?_ <;>
    · unfold Says at said
      cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at said <;> simp [factsOf, edgeOf, kindOf, said]
  have H := roce_heard (sentBits := sentBits) real own stored said (fun s host => unrecorded_bare (cumulative.unrecorded still
    (by unfold others; rw [List.getElem?_mapIdx, host]; rfl))) (roce_routed real.store stored said ran)
  refine ⟨blank, empty, ?_⟩
  -- A sprayed image has no such sender.
  obtain rfl : SPRAY = false := by
    cases on : SPRAY with
    | false => rfl
    | true =>
      obtain ⟨e', _, _, _, _, s, i, g, position, out, link, cursor, stored', _, R, _, _⟩ := H
      obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
      have flows := R.owns still
      obtain ⟨_, _, _, _, _, _, _, _, _, _, kind, _⟩ := R.step
      exact absurd (flows ▸ cumulative) ((selecting on).recorded still R.host (List.mem_of_getElem? R.generator) kind)
  exact H

end DispatchProof.HostArm
