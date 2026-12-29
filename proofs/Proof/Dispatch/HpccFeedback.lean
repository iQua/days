import Proof.Dispatch.Handover
import Proof.Dispatch.RoceFeedback

/-! # HPCC feedback at its sender, on the shipped code

The feedback packet brings the INT record of the data that it answers. `hpccHears` is HPCC's part of the shared step
`pairReplies`: the host takes the record out of its table, the window moves, the controller reads the hops of the path, and
the pair looks at its next turn. `hpcc_heard` proves that `host_hpcc_feedback_arrival` takes this step, and `hpcc_spared`
what it keeps of the pair. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The table of INT records -/

/-- **`take_int`** gives the record of the packet and keeps those of the others. -/
theorem int_taken {link link' : Option image.HostPfcState} {payload : event.PayloadId} {record : hpcc.HpccPacketInt}
    (run : scalar.host.take_int link payload = ok (some record, link')) :
    recordIn (recordsOf link) payload.val = some record.hops ∧
      (∀ q, q ≠ payload.val → recordIn (recordsOf link') q = recordIn (recordsOf link) q) ∧
      unrecorded link' = unrecorded link ∧ waitingOf link' = waitingOf link ∧ ∀ n, turnsOf n link' = turnsOf n link := by
  unfold scalar.host.take_int at run
  rcases link with _ | ⟨a, b, _ | (_ | _ | _), n⟩
  all_goals simp only [image.HostPfcState.hpcc_state_mut, bind_ok] at run
  all_goals first
    | (cases (Prod.mk.inj (same run)).1)
    | (obtain ⟨⟨o, table⟩, remove, run⟩ := bound run
       cases same run
       obtain ⟨_, mine, others⟩ := removed remove
       exact ⟨mine, others, rfl, rfl, fun _ => rfl⟩)

/-- **The HPCC history of a flow does not depend on the INT records.** To write it back keeps them, and the senders that wait
    at the card. -/
theorem history_plain {link : Option image.HostPfcState} {flow : event.FlowId}
    {history : alloc.vec.Vec hpcc.HpccHistoryEntry} {back} (run : scalar.host.hpcc_history link flow = ok (some history, back)) :
    ∃ back', scalar.host.hpcc_history (unrecorded link) flow = ok (some history, back') ∧
      ∀ h, back' (some h) = unrecorded (back (some h)) ∧ recordsOf (back (some h)) = recordsOf link ∧
        waitingOf (back (some h)) = waitingOf link ∧ ∀ n, turnsOf n (back (some h)) = turnsOf n link := by
  unfold scalar.host.hpcc_history at run ⊢
  rcases link with _ | ⟨a, b, _ | (_ | _ | _), n⟩
  all_goals simp only [image.HostPfcState.hpcc_state_mut, bind_ok, unrecorded] at run ⊢
  all_goals first
    | (cases (Prod.mk.inj (same run)).1)
    | (obtain ⟨o, find, run⟩ := bound run
       cases o with
       | none => cases (Prod.mk.inj (same run)).1
       | some position =>
         obtain ⟨⟨entry, put⟩, take, run⟩ := bound run
         cases same run
         refine ⟨_, by simp only [uncurry, find, take, bind_ok]; rfl, fun h => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩)

/-! ## The step of the protocol -/

/-- The packet is HPCC feedback with this header. -/
def HpccSays (kind : image.PacketKind) (header : image.RoceAckHeader) (nack : Bool) : Prop :=
  kind = if nack then .HpccNack header else .HpccAck header

theorem HpccSays.once {kind : image.PacketKind} {header header' : image.RoceAckHeader} {nack nack' : Bool}
    (one : HpccSays kind header nack) (two : HpccSays kind header' nack') : header = header' ∧ nack = nack' := by
  unfold HpccSays at one two
  rw [one] at two
  cases nack <;> cases nack' <;> simp at two <;> exact ⟨two, rfl⟩

/-- The acknowledgment that ends an HPCC pair. The size of its packet counts the bytes of its INT record. -/
def hpccEnded (header : image.RoceAckHeader) (before : U64) (q : hpcc.HpccGenerator) : Option (U64 × U64 × U64) :=
  if before.val < q.pacer.total_bytes.val ∧ q.pacer.total_bytes.val ≤ q.snd_una.val then
    (U64.checked_add (core.convert.num.FromU64U32.from header.acknowledged_bytes) q.int_wire_bytes).map
      fun bytes => (header.acknowledgment, header.echoed_sent_time_ns, bytes)
  else none

/-- **The reaction of one HPCC pair to its feedback**, with the INT record `hops` that the feedback brought. The shipped code
    returns an error if the bytes of the last acknowledgment do not fit, so a flow that ends has them. -/
def hpccHears : Hears := fun net packet hops sel link _ g a out =>
  ∃ header nack record flow links q g0 history back timers g1 q1 history', HpccSays packet.kind header nack ∧ hops = some record ∧
    scalar.image_flow net packet.flow = ok (.Ok flow) ∧
    scalar.host.switch_links net (alloc.vec.Vec.deref flow.route) = ok (.Ok links) ∧
    g.kind = .Hpcc q ∧ scalar.qp.note_feedback g a.target = ok (.Ok (), g0) ∧
    scalar.host.hpcc_history link packet.flow = ok (some history, back) ∧
    scalar.hpcc.feedback g0 q history (alloc.vec.Vec.deref links) (alloc.vec.Vec.deref record) packet header nack a.key.time_ns
      net.stop_time_ns = ok (.Ok timers, g1, q1, history') ∧
    (timers.snd_una_before.val < q1.pacer.total_bytes.val → q1.pacer.total_bytes.val ≤ q1.snd_una.val →
      hpccEnded header timers.snd_una_before q1 ≠ none) ∧
    out = ⟨⟨g1, sel, timers.tick_ns, timers.timer_ns⟩, back (some history'), q1.pacing_timer_payload, timers.superseded_ns,
      hpccEnded header timers.snd_una_before q1⟩

theorem hpccHears_once {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out out' : Reaction} (one : hpccHears net packet hops sel link position g a out)
    (two : hpccHears net packet hops sel link position g a out') : out = out' := by
  obtain ⟨header, nack, record, flow, links, q, g0, history, back, timers, g1, q1, history1, said, brought, route, wires, kind,
    note, find, step, _, rfl⟩ := one
  obtain ⟨header', nack', record', flow', links', q', g0', history', back', timers', g1', q1', history1', said', brought', route',
    wires', kind', note', find', step', _, rfl⟩ := two
  obtain ⟨rfl, rfl⟩ := said.once said'
  obtain rfl := Option.some.inj (brought.symm.trans brought')
  obtain rfl : flow = flow' := by simpa using same (route.symm.trans route')
  obtain rfl : links = links' := by simpa using same (wires.symm.trans wires')
  obtain rfl : q = q' := by simpa using kind.symm.trans kind'
  cases same (note.symm.trans note')
  cases same (find.symm.trans find')
  cases same (step.symm.trans step')
  rfl

/-! ## The parts of the reaction -/

/-- **The first part of the reaction**: the window and the timer. -/
private theorem advanced {sent ack now : U64} {q : hpcc.HpccGenerator} {flow : event.FlowId} {nack : Bool} :
    Sizes.Holds (scalar.hpcc.feedback_advance sent q flow ack nack now) fun v => ∀ old new, v.1 = .Ok (old, new) →
      (v.2.pacing_timer_payload = q.pacing_timer_payload ∧ v.2.pacer = q.pacer ∧ v.2.int_wire_bytes = q.int_wire_bytes ∧
        v.2.rto_ns = q.rto_ns) ∧ q.snd_una.val ≤ v.2.snd_una.val ∧
      Clock now q.rto_ns (q.snd_una < sent) (v.2.snd_una < sent) q.rto_deadline_ns v.2.rto_deadline_ns old new := by
  have most : ∀ {b c : U64}, lift (core.cmp.impls.OrdU64.max q.snd_una b) = ok c → q.snd_una.val ≤ c.val := by
    intro b c run
    rw [← same run, core.cmp.impls.OrdU64.max_val]
    exact Nat.le_max_left ..
  unfold scalar.hpcc.feedback_advance
  unwind
  all_goals intro old new eq
  all_goals first
    | (cases eq; done)
    | (cases eq; exact ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl _, .inl ⟨rfl, rfl, .rfl, rfl⟩⟩)
    | cases eq
  all_goals refine ⟨⟨rfl, rfl, rfl, rfl⟩, most ‹lift (core.cmp.impls.OrdU64.max q.snd_una _) = ok _›, ?_⟩
  all_goals first
    | exact .inr (.inl ⟨‹q.rto_ns = 0#u64›, rfl, rfl⟩)
    | (have before := branched ‹(if q.snd_una < sent then ok (some q.rto_deadline_ns) else ok none) = ok _›
       first
         | exact .inr (.inr ⟨‹¬ q.rto_ns = 0#u64›, before, .inr ⟨‹¬ _ < sent›, rfl⟩⟩)
         | exact .inr (.inr ⟨‹¬ q.rto_ns = 0#u64›, before, .inl ⟨‹_ < sent›, rfl,
             timer_sum ‹lift (U64.checked_add now q.rto_ns) = ok _› ‹core.option.Option.ok_or _ _ = ok _› ‹_›⟩⟩))

/-- The controller changes only the window and the rate. -/
private theorem steered {q : hpcc.HpccGenerator} {history : alloc.vec.Vec hpcc.HpccHistoryEntry}
    {links : Slice (event.LinkId × U64)} {hops : Slice hpcc.HpccIntHop} {packet : image.PacketDescriptor} {ack una : U64} :
    Sizes.Holds (scalar.hpcc.feedback_control q history links hops packet ack una) fun v =>
      v.2.1.pacing_timer_payload = q.pacing_timer_payload ∧ v.2.1.pacer = q.pacer ∧ v.2.1.rto_ns = q.rto_ns ∧
        v.2.1.rto_deadline_ns = q.rto_deadline_ns ∧ v.2.1.snd_una = q.snd_una := by
  unfold scalar.hpcc.feedback_control
  unwind
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | (have cut := ‹hpcc.HpccGenerator.apply_control_state q _ = ok _›
       unfold hpcc.HpccGenerator.apply_control_state at cut
       cases Completion.same cut
       exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- **What the feedback step keeps of the pair**, and what it does to the window and the timer. -/
private theorem hpcc_parts {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {now stop : U64} {timers : scalar.hpcc.FeedbackTimers}
    {history history' : alloc.vec.Vec hpcc.HpccHistoryEntry} {links : Slice (event.LinkId × U64)} {hops : Slice hpcc.HpccIntHop}
    (run : scalar.hpcc.feedback g q history links hops packet header nack now stop = ok (.Ok timers, g', q', history')) :
    g'.kind = .Hpcc q' ∧ Settles (q.pacer.total_bytes.val ≤ q'.snd_una.val) (q'.next_psn.val < q.pacer.total_bytes.val) g g' ∧
      (q'.pacing_timer_payload = q.pacing_timer_payload ∧ q'.pacer = q.pacer ∧ q'.rto_ns = q.rto_ns) ∧
      q.snd_una.val ≤ q'.snd_una.val ∧
      Clock now q.rto_ns (q.snd_una < g.bytes_emitted) (q'.snd_una < g.bytes_emitted) q.rto_deadline_ns q'.rto_deadline_ns
        timers.superseded_ns timers.timer_ns := by
  unfold scalar.hpcc.feedback at run
  split at run
  · cases same run
  obtain ⟨⟨r, q1⟩, advance, run⟩ := bound run
  simp only [uncurry] at run
  cases r with
  | Err e => simp at run
  | Ok v =>
  obtain ⟨released, fresh⟩ := v
  obtain ⟨⟨token, pacer, _, rto⟩, grows, clock⟩ := advanced _ advance _ _ rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r, q2, h2⟩, control, run⟩ := bound run
  obtain ⟨token2, pacer2, rto2, due2, una2⟩ := steered _ control
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [bind_ok, uncurry] at run
  obtain ⟨⟨r, g3, q3⟩, settle, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok tick =>
  obtain ⟨armed, rfl, kind, S⟩ := hpcc_settles settle
  dsimp only at token pacer rto grows clock token2 pacer2 rto2 due2 una2
  simp only [bind_ok, uncurry] at run
  cases same run
  refine ⟨kind, ⟨S.flow, S.bytes, fun done => S.done ?_, fun idle => (S.just idle).imp_left fun all => ?_, fun waits => ?_⟩,
    ⟨token2.trans token, pacer2.trans pacer, rto2.trans rto⟩, ?_, ?_⟩
  · rw [pacer2, pacer]; exact done
  · rw [pacer2, pacer] at all; exact all
  · have more := S.ready waits; rw [pacer2, pacer] at more; exact more
  · change _ ≤ q2.snd_una.val; rw [una2]; exact grows
  · change Clock _ _ _ (q2.snd_una < _) _ q2.rto_deadline_ns _ _; rw [una2, due2]; exact clock

/-! ## What the reaction keeps -/

/-- **What HPCC's reaction keeps**, for an acknowledgment at a packet edge. -/
theorem hpcc_spared {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out : Reaction} (reacts : hpccHears net packet hops sel link position g a out)
    (_ : g.flow = packet.flow) (counted : Counted sel g)
    (edge : ∀ n size total, (factsOf packet).edge = some n → grid g = some (size, total) → Edge size total n) : Spared sel g a out := by
  obtain ⟨header, nack, record, _, _, q, g0, _, _, timers, g1, q1, _, said, _, _, _, kind, note, _, step, _, rfl⟩ := reacts
  obtain ⟨n, rfl, _⟩ := RoceProof.note_spec note
  have tally := Edges.hpcc_tally counted kind
  have place : (Edges.hpcc q).edge header.acknowledgment.val := by
    refine edge _ _ _ ?_ (by rw [grid, kind]; rfl)
    unfold HpccSays at said
    cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at said <;> simp [factsOf, edgeOf, said]
  have keeps : Edges.Keeps (Edges.hpcc q) (Edges.hpcc q1) := Edges.hpcc_feedback tally.whole place _ step
  obtain ⟨kind1, S, ⟨token, pacer, rto⟩, grows, clock⟩ := hpcc_parts step
  have flow : g1.flow = g.flow := S.flow
  have bytes : g1.bytes_emitted = g.bytes_emitted := S.bytes
  have just : Idle g1 → q.pacer.total_bytes.val ≤ q1.snd_una.val := fun idle => (S.just idle).elim id
    fun old => (tally.counts.all old).trans grows
  have within : g.bytes_emitted.val ≤ q.pacer.total_bytes.val := tally.counts.within
  exact
    { fixed := by
        have fixed := keeps.fixed
        unfold fixedOf
        dsimp only
        rw [kind, kind1, flow]
        exact congrArg _ fixed
      over := fun idle => S.done ((tally.counts.all idle).trans grows)
      pair := fun t tcp => by rw [kind] at tcp; cases tcp
      token := by unfold fixedOf; rw [kind]; exact congrArg some token.symm
      records := rfl
      kept := fun _ _ => rfl
      others := fun _ => id
      counted := Edges.hpcc_counted (tally.keeps keeps ⟨by rw [bytes, keeps.total]; exact within,
        fun idle => by rw [keeps.total]; exact just idle⟩) kind1 (fun waits => by rw [show q1.pacer.total_bytes = q.pacer.total_bytes from keeps.total]; exact S.ready waits)
      swap := fun seq => by
        have rule := clock.swap (seq := seq) (token := q1.pacing_timer_payload) (tick := timers.tick_ns) grows.trans_lt
        unfold armedOf
        dsimp only
        rw [kind, kind1]
        dsimp only
        rw [bytes, rto, ← token]
        exact rule
      quits := fun ends => by
        have all : q.pacer.total_bytes.val ≤ q1.snd_una.val := by
          by_contra not
          refine ends (ite_eq_right fun both => not ?_)
          rw [← pacer]; exact both.2
        refine ⟨S.done all, ?_⟩
        unfold armedOf
        dsimp only
        rw [kind1]
        dsimp only
        rw [bytes]
        exact ite_eq_right (by simp only [decide_eq_true_eq]; omega) }

/-! ## The shipped handler -/

/-- **`host_remote_arrival` sends HPCC feedback to its handler**, in a run with HPCC. -/
theorem hpcc_routed {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceAckHeader}
    {nack : Bool} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (spoken : HpccSays e.descriptor.kind header nack)
    (run : scalar.host.TransitionState.host_remote_arrival true SPRAY x node a blank = ok (.Ok (), y, out)) :
    scalar.host.TransitionState.host_hpcc_feedback_arrival x node a e.descriptor header nack blank =
      ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  unfold HpccSays at spoken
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
      simp only [bind_ok, spoken, ite_true] at run
      obtain ⟨r3, _, run⟩ := bound run
      cases r3 with
      | Err e => simp at run
      | Ok _ => simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using run
  · obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    cases nack <;>
    · simp only [Bool.false_eq_true, ite_false, ite_true] at spoken
      simp only [bind_ok, spoken, ite_true] at run
      obtain ⟨r3, _, run⟩ := bound run
      cases r3 with
      | Err e => simp at run
      | Ok _ => simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using run

/-- **`host_hpcc_feedback_arrival` on the shipped code** is the reaction `hpccHears`, the question to the card, and the end of
    the pair. -/
theorem hpcc_heard {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank out : Children}
    {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool}
    (real : Real (hostStorage sentBits) x) (owner : node.id = a.target) (stored : packets x a.payload.val = some e)
    (said : HpccSays e.descriptor.kind header nack)
    (run : scalar.host.TransitionState.host_hpcc_feedback_arrival x node a e.descriptor header nack blank = ok (.Ok (), y, out)) :
    Heard false hpccHears x y node a blank out := by
  unfold scalar.host.TransitionState.host_hpcc_feedback_arrival at run
  obtain ⟨⟨r, z⟩, deliver, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  have C := consumed real.store deliver
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨r, z1, out1⟩, react, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok val =>
  obtain ⟨settled, wire⟩ := val
  simp only [bind_ok, uncurry] at run
  obtain ⟨z2, replaced, run⟩ := bound run
  obtain ⟨⟨r, w, mid⟩, ask, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [bind_ok, uncurry] at run
  unfold scalar.host.TransitionState.hpcc_feedback at react
  obtain ⟨r, routed, react⟩ := bound react
  cases r with
  | Err e => simp at react
  | Ok flow =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at react
  obtain ⟨r, wires, react⟩ := bound react
  cases r with
  | Err e => simp at react
  | Ok links =>
  simp only [bind_ok] at react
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
  have pfc_eq : (SourceTick.view s g z.packets).pfc = s.pfc := rfl
  rw [g_eq] at react
  cases kind : g.kind <;> simp only [kind] at react
  case Hpcc q =>
    obtain ⟨waited, was, react⟩ := bound react
    obtain ⟨⟨r2, g0⟩, note, react⟩ := bound react
    cases r2 with
    | Err e => simp at react
    | Ok _ =>
    simp only [bind_ok, uncurry] at react
    obtain ⟨⟨o, link⟩, take, react⟩ := bound react
    cases o with
    | none => cases same react
    | some record =>
    rw [pfc_eq] at take
    obtain ⟨mine, others, plain, waits⟩ := int_taken take
    obtain ⟨⟨o, restore⟩, find, react⟩ := bound react
    simp only [uncurry] at react
    cases o with
    | none => cases same react
    | some history =>
    obtain ⟨restore', find', restored⟩ := history_plain find
    rw [plain] at find'
    dsimp only at react
    obtain ⟨⟨r3, g1, q1, history1⟩, step, react⟩ := bound react
    cases r3 with
    | Err e => simp at react
    | Ok timers =>
    simp only [bind_ok, uncurry] at react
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
    obtain ⟨plain1, records, waiting, turns⟩ := restored history1
    -- The result, for a pair that may end here.
    have tail := run
    obtain ⟨rfl, rfl, rfl, rfl⟩ : settled = ⟨q1.pacing_timer_payload, timers.superseded_ns,
          decide (timers.snd_una_before < q1.pacer.total_bytes) && decide (q1.snd_una ≥ q1.pacer.total_bytes)⟩ ∧
        wire = q1.int_wire_bytes ∧
        z1 = back (.Ok (some (position, { SourceTick.view s g z.packets with
          generator := g1, pfc := pfc, port := { (SourceTick.view s g z.packets).port with next_origin_seq := cursor } }))) ∧
        out1 = out2 := by
      split at react <;> cases same react <;> simp [*]
    -- The end of the pair. Its bytes fit, because the call had no error.
    have ends : (timers.snd_una_before.val < q1.pacer.total_bytes.val → q1.pacer.total_bytes.val ≤ q1.snd_una.val →
        hpccEnded header timers.snd_una_before q1 ≠ none) ∧
        AfterPair false w y node a e.descriptor (hpccEnded header timers.snd_una_before q1) mid out := by
      unfold hpccEnded
      by_cases over : timers.snd_una_before.val < q1.pacer.total_bytes.val ∧ q1.pacer.total_bytes.val ≤ q1.snd_una.val
      · rw [ite_eq_left over]
        rw [ite_eq_left (by simpa using over)] at tail
        obtain ⟨bytes, count, tail⟩ := bound tail
        obtain ⟨all, sum, tail⟩ := bound tail
        have sum := same sum
        rw [← same count] at sum
        cases all with
        | none => simp at tail
        | some data =>
        obtain ⟨causes0, start, tail⟩ := bound tail
        obtain ⟨⟨r6, w1, causes⟩, complete, tail⟩ := bound tail
        cases r6 with
        | Err e => simp at tail
        | Ok _ =>
        simp only [uncurry, bind_ok] at tail
        rw [sum]
        exact ⟨fun _ _ => by simp, causes0, w1, causes, start, complete, tail⟩
      · rw [ite_eq_right over]
        rw [ite_eq_right (by simpa using over)] at tail
        cases same tail
        exact ⟨fun one two => absurd ⟨one, two⟩ over, rfl, rfl⟩
    let new : Reaction := ⟨⟨g1, s.roce_selective, timers.tick_ns, timers.timer_ns⟩, restore (some history1), q1.pacing_timer_payload,
      timers.superseded_ns, hpccEnded header timers.snd_una_before q1⟩
    rw [owner] at note
    have R : Reacted hpccHears x _ node a e.descriptor blank out1 s i g position new pfc cursor :=
      L.reacted (transitions := z2.mechanism_transitions) C (out := new)
        ⟨header, nack, record.hops, flow, links, q, g0, history, restore', timers, g1, q1, history1, said, mine, routed, wires, kind, note,
          find', step, ends.1, by simp only [new, Reaction.bare, plain1]⟩
        ⟨waiting.trans waits.1, fun n => (turns n).trans (waits.2 n), fun p other => by rw [records]; exact others p other⟩
        (priority_of routed) was seat sent replaced
    refine ⟨e, _, w, out1, mid, s, i, g, position, new, pfc, cursor, stored, ?_, R, ask, ends.2⟩
    unfold HpccSays at said
    cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] at said <;> rw [said] <;> rfl
  all_goals cases same react

/-! ## The case of the arm -/

/-- The packet of the event is HPCC feedback. -/
def HpccFeedback (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header nack, packets x a.payload.val = some e ∧ HpccSays e.descriptor.kind header nack

/-- **HPCC feedback at its sender** is the shared step with the reaction `hpccHears`, in every run with HPCC. PFC may be on or
    off. -/
theorem hpcc_feedback {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival true SPRAY)) (plain : SPRAY = false)
    (includes : ∀ {input a plan timer}, pairReplies fix.content fix.carried hpccHears .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival HpccFeedback := by
  subst plain
  refine pair_feedback (hears := hpccHears) owned ids distinct includes once listed armed run given begin' sized ?_
    (fun heard _ => hpcc_spared heard) buf held rest'
  intro x y before n a old children _ real case own _ ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, nack, stored, said⟩ := case
  exact ⟨blank, empty, hpcc_heard (sentBits := sentBits) real own stored said (hpcc_routed real.store stored said ran)⟩

end DispatchProof.HostArm
