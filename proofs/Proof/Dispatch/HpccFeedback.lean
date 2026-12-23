import Proof.Dispatch.TimerEffect
import Proof.Dispatch.Sizes
import Proof.Dispatch.Handover
import Proof.Dispatch.HostRecords

/-! # The reaction of an HPCC pair to its feedback

`HpccReacts` is the step on the shipped code. It takes the INT record out of the host's table,
counts the feedback, moves the window, applies the HPCC controller to the hops, and starts the
pacer again. `HpccReacted` says what the pair keeps, how its sequence numbers move, and what
happens to its timer. `hpcc_fed` is the shipped handler. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The table of INT records -/

/-- **`take_int`** gives the record of the packet and keeps those of the others. -/
theorem int_taken {link link' : Option image.HostPfcState} {payload : event.PayloadId} {record : hpcc.HpccPacketInt}
    (run : scalar.host.take_int link payload = ok (some record, link')) :
    recordIn (recordsOf link) payload.val = some record.hops ∧
      (∀ q, q ≠ payload.val → recordIn (recordsOf link') q = recordIn (recordsOf link) q) ∧
      unrecorded link' = unrecorded link := by
  unfold scalar.host.take_int at run
  rcases link with _ | ⟨a, b, _ | (_ | _ | _)⟩
  all_goals simp only [image.HostPfcState.hpcc_state_mut, bind_ok] at run
  all_goals first
    | (cases (Prod.mk.inj (same run)).1; done)
    | (obtain ⟨⟨o, table⟩, remove, run⟩ := bound run
       cases same run
       obtain ⟨_, mine, others⟩ := removed remove
       exact ⟨mine, others, rfl⟩)

/-- **The HPCC history of a flow does not depend on the INT records**, and to write it back
    keeps them. -/
theorem history_plain {link : Option image.HostPfcState} {flow : event.FlowId}
    {history : alloc.vec.Vec hpcc.HpccHistoryEntry} {back} (run : scalar.host.hpcc_history link flow = ok (some history, back)) :
    ∃ back', scalar.host.hpcc_history (unrecorded link) flow = ok (some history, back') ∧
      ∀ h, back' (some h) = unrecorded (back (some h)) ∧ recordsOf (back (some h)) = recordsOf link := by
  unfold scalar.host.hpcc_history at run ⊢
  rcases link with _ | ⟨a, b, _ | (_ | _ | _)⟩
  all_goals simp only [image.HostPfcState.hpcc_state_mut, bind_ok, unrecorded] at run ⊢
  all_goals first
    | (cases (Prod.mk.inj (same run)).1; done)
    | (obtain ⟨o, find, run⟩ := bound run
       cases o with
       | none => cases (Prod.mk.inj (same run)).1
       | some position =>
         obtain ⟨⟨entry, put⟩, take, run⟩ := bound run
         cases same run
         refine ⟨_, by simp only [uncurry, find, take, bind_ok]; rfl, fun h => ⟨rfl, rfl⟩⟩)

/-- To take a pair off the paused ones does not touch the INT records. -/
theorem unpark_plain {link link' : Option image.HostPfcState} {leaves : Bool} {cls : U8} {position : Usize}
    (run : scalar.host.unpark link leaves cls position = ok link') :
    scalar.host.unpark (unrecorded link) leaves cls position = ok (unrecorded link') ∧ recordsOf link' = recordsOf link := by
  unfold scalar.host.unpark at run ⊢
  cases leaves with
  | false => simp only [Bool.false_eq_true, ite_false] at run ⊢; cases same run; exact ⟨rfl, rfl⟩
  | true =>
    simp only [ite_true] at run ⊢
    rcases link with _ | ⟨a, b, _ | (_ | _ | _)⟩
    · cases same run; exact ⟨rfl, rfl⟩
    all_goals
      simp only [unrecorded] at run ⊢
      obtain ⟨i, one, run⟩ := bound run
      obtain ⟨⟨set, put⟩, two, run⟩ := bound run
      obtain ⟨⟨gone, set'⟩, three, run⟩ := bound run
      cases same run
      rw [one, bind_ok, two, bind_ok]
      simp only [uncurry]
      rw [three, bind_ok]
      exact ⟨rfl, rfl⟩

/-! ## The step -/

/-- What the pair and its host have after the reaction. -/
structure HpccReaction where
  generator : image.FlowGeneratorState
  sender : hpcc.HpccGenerator
  pfc : Option image.HostPfcState
  timers : scalar.hpcc.FeedbackTimers
  ended : Option (U64 × U64 × U64)

/-- The pair waits for a paused class: it has data left, its pacer rests, and it was not
    stopped. -/
def parks (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) : Bool :=
  !q.pacer_armed && (match g.next_emission.status with | .Stopped => false | _ => true) &&
    decide (q.next_psn < q.pacer.total_bytes) && decide (q.snd_una < q.pacer.total_bytes)

/-- The acknowledgment that ends an HPCC pair. The size of its packet counts the bytes of its INT record. -/
def hpccEnded (header : image.RoceAckHeader) (before : U64) (q : hpcc.HpccGenerator) : Option (U64 × U64 × U64) :=
  if before.val < q.pacer.total_bytes.val ∧ q.pacer.total_bytes.val ≤ q.snd_una.val then
    (U64.checked_add (core.convert.num.FromU64U32.from header.acknowledged_bytes) q.int_wire_bytes).map
      fun bytes => (header.acknowledgment, header.echoed_sent_time_ns, bytes)
  else none

/-- **The reaction of one HPCC pair to its feedback**, with the INT record `hops` that the
    feedback brought. The shipped code returns an error if the bytes of the last acknowledgment do not fit, so a flow that ends
    has them. -/
def HpccReacts (node : event.NodeId) (net : image.SimulationImage) (packet : image.PacketDescriptor)
    (header : image.RoceAckHeader) (nack : Bool) (hops : Hops) (pfc : Option image.HostPfcState) (position : Usize)
    (g : image.FlowGeneratorState) (a : Raw) (out : HpccReaction) : Prop :=
  ∃ flow links q g1 history back history',
    scalar.image_flow net packet.flow = ok (.Ok flow) ∧
    scalar.host.switch_links net (alloc.vec.Vec.deref flow.route) = ok (.Ok links) ∧
    g.kind = .Hpcc q ∧ scalar.qp.note_feedback g node = ok (.Ok (), g1) ∧
    scalar.host.hpcc_history pfc packet.flow = ok (some history, back) ∧
    scalar.hpcc.feedback g1 q history (alloc.vec.Vec.deref links) (alloc.vec.Vec.deref hops) packet header nack a.key.time_ns
      net.stop_time_ns = ok (.Ok out.timers, out.generator, out.sender, history') ∧
    scalar.host.unpark (back (some history')) (!parks out.generator out.sender) flow.priority position = ok out.pfc ∧
    out.ended = hpccEnded header out.timers.snd_una_before out.sender ∧
    (out.timers.snd_una_before.val < out.sender.pacer.total_bytes.val → out.sender.pacer.total_bytes.val ≤ out.sender.snd_una.val → out.ended ≠ none)

/-! ## What the pair keeps -/

/-- A step that moves neither sequence number and does not touch the timer. -/
structure Stands (q q' : hpcc.HpccGenerator) : Prop where
  token : q'.pacing_timer_payload = q.pacing_timer_payload
  mtu : q'.pacer.mtu_bytes = q.pacer.mtu_bytes
  wire : q'.int_wire_bytes = q.int_wire_bytes
  total : q'.pacer.total_bytes = q.pacer.total_bytes
  rto : q'.rto_ns = q.rto_ns
  due : q'.rto_deadline_ns = q.rto_deadline_ns
  una : q'.snd_una = q.snd_una
  next : q'.next_psn = q.next_psn

theorem Stands.refl (q : hpcc.HpccGenerator) : Stands q q := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Stands.trans {a b c : hpcc.HpccGenerator} (one : Stands a b) (two : Stands b c) : Stands a c :=
  ⟨two.token.trans one.token, two.mtu.trans one.mtu, two.wire.trans one.wire, two.total.trans one.total,
    two.rto.trans one.rto, two.due.trans one.due, two.una.trans one.una, two.next.trans one.next⟩

/-- **The window moves to the acknowledged bytes**, and a NACK sends the pair back there.
    Feedback that is not new moves nothing. -/
def Slides (q q' : hpcc.HpccGenerator) (ack : Nat) (nack : Bool) : Prop :=
  (q'.snd_una = q.snd_una ∧ q'.next_psn = q.next_psn) ∨
    (q'.snd_una.val = max q.snd_una.val ack ∧
      q'.next_psn.val = if nack then q'.snd_una.val else max q.next_psn.val q'.snd_una.val)

private theorem most {a b c : U64} (run : lift (core.cmp.impls.OrdU64.max a b) = ok c) : c.val = max a.val b.val := by
  have run := same run
  rw [← run]
  simp only [core.cmp.impls.OrdU64.max]
  split <;> scalar_tac

private theorem later {now rto d : U64} {o : Option U64} {e : scalar.ExecutionError} {res}
    (sum : lift (U64.checked_add now rto) = ok o) (some' : core.option.Option.ok_or o e = ok res)
    (go : core.result.Result.Insts.CoreOpsTry.branch res = ok (.Continue d)) : d.val = now.val + rto.val := by
  cases res with
  | Err e => simp at go
  | Ok v =>
    cases Completion.same go
    cases o with
    | none => simp [core.option.Option.ok_or] at some'
    | some w => cases Completion.same some'; exact plus (Completion.same sum)

private theorem pick {α : Type} {c : Prop} [Decidable c] {x y z : α} (run : (if c then ok x else ok y) = ok z) :
    z = if c then x else y := by
  split at run <;> (cases Completion.same run; simp [*])

/-- **The first part of the reaction**: the window and the timer. -/
private theorem advanced {sent ack now : U64} {q : hpcc.HpccGenerator} {flow : event.FlowId} {nack : Bool} :
    Holds (scalar.hpcc.feedback_advance sent q flow ack nack now) fun v => ∀ t, v.1 = .Ok t →
      (v.2.pacing_timer_payload = q.pacing_timer_payload ∧ v.2.pacer = q.pacer ∧ v.2.int_wire_bytes = q.int_wire_bytes ∧
        v.2.rto_ns = q.rto_ns) ∧ Slides q v.2 ack.val nack ∧
      Clock sent now q.rto_ns q.snd_una q.rto_deadline_ns v.2.snd_una v.2.rto_deadline_ns t.2.1 t.2.2 := by
  unfold scalar.hpcc.feedback_advance
  unwind
  all_goals intro t eq
  all_goals first
    | (cases eq; done)
    | (cases eq; exact ⟨⟨rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl, rfl, rfl⟩⟩)
    | (cases eq
       have una := most ‹lift (core.cmp.impls.OrdU64.max q.snd_una _) = ok _›
       have next := most ‹lift (core.cmp.impls.OrdU64.max q.next_psn _) = ok _›
       have target := pick ‹(if nack = true then ok _ else ok _) = ok _›
       refine ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨una, ?_⟩, ?_⟩
       · dsimp only
         rw [target]
         cases nack <;> simp [next]
       · first
           | exact .inr (.inl ⟨‹q.rto_ns = 0#u64›, rfl, rfl⟩)
           | (have old := pick ‹(if q.snd_una < sent then ok (some q.rto_deadline_ns) else ok none) = ok _›
              first
                | exact .inr (.inr ⟨‹¬ q.rto_ns = 0#u64›, old, .inr ⟨‹¬ _ < sent›, rfl⟩⟩)
                | exact .inr (.inr ⟨‹¬ q.rto_ns = 0#u64›, old, .inl ⟨‹_ < sent›, rfl,
                    later ‹lift (U64.checked_add now q.rto_ns) = ok _› ‹core.option.Option.ok_or _ _ = ok _› ‹_›⟩⟩)))

/-- The controller changes only the window and the rate. -/
private theorem steered {q : hpcc.HpccGenerator} {history : alloc.vec.Vec hpcc.HpccHistoryEntry}
    {links : Slice (event.LinkId × U64)} {hops : Slice hpcc.HpccIntHop} {packet : image.PacketDescriptor} {ack una : U64} :
    Holds (scalar.hpcc.feedback_control q history links hops packet ack una) fun v => Stands q v.2.1 := by
  unfold scalar.hpcc.feedback_control
  unwind
  all_goals first
    | exact .refl _
    | (have cut := ‹hpcc.HpccGenerator.apply_control_state q _ = ok _›
       unfold hpcc.HpccGenerator.apply_control_state at cut
       cases Completion.same cut
       exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem halted {g g' : image.FlowGeneratorState} (flow : g'.flow = g.flow)
    (bytes : g'.bytes_emitted = g.bytes_emitted) (status : g'.next_emission.status = .Stopped) : Stays g g' :=
  ⟨flow, bytes, fun idle => by unfold Idle at idle; rw [status] at idle; cases idle⟩

private theorem repaced {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now stop : U64} {fed : Bool} :
    Holds (scalar.hpcc.restart_pacer g q now stop fed) fun v => Stays g v.2.1 ∧ Stands q v.2.2 := by
  unfold scalar.hpcc.restart_pacer
  unwind
  all_goals first
    | exact ⟨.refl _, .refl _⟩
    | exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact ⟨⟨rfl, rfl, id⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact ⟨halted rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem resumed {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now stop : U64} {moved : Bool} :
    Holds (scalar.hpcc.feedback_resume g q moved now stop) fun v => Stays g v.2.1 ∧ Stands q v.2.2 := by
  unfold scalar.hpcc.feedback_resume
  unwind
  all_goals first
    | exact repaced
    | exact ⟨.refl _, .refl _⟩
    | exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem armed_busy {q : hpcc.HpccGenerator} : Holds (scalar.hpcc.armed_status q) fun s => s ≠ .Finished := by
  unfold scalar.hpcc.armed_status
  unwind
  all_goals simp

/-- The pair is finished if all its data is acknowledged, and not before. -/
private theorem settles_sender {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {status : image.GeneratorStatus} :
    Holds (scalar.hpcc.settle_sender g q status) fun g' => g'.flow = g.flow ∧ g'.bytes_emitted = g.bytes_emitted ∧
      (q.pacer.total_bytes.val ≤ q.snd_una.val → Idle g') ∧
      (Idle g' → q.pacer.total_bytes.val ≤ q.snd_una.val ∨ status = .Finished) := by
  unfold scalar.hpcc.settle_sender
  refine Holds.bind fun s settled => Holds.bind fun _ _ => Holds.pure ⟨rfl, rfl, ?_⟩
  unfold scalar.hpcc.settled_status at settled
  change (_ → s = .Finished) ∧ (s = .Finished → _)
  split at settled
  · rename_i done
    cases same settled
    exact ⟨fun _ => rfl, fun _ => .inl done⟩
  · rename_i more
    have more : ¬ q.pacer.total_bytes.val ≤ q.snd_una.val := more
    refine ⟨fun done => absurd done more, fun over => .inr ?_⟩
    split at settled
    · exact absurd over (armed_busy _ settled)
    · cases same settled; exact over

/-- **What the whole reaction keeps of the pair**, and how it moves. -/
structure HpccReacted (g g' : image.FlowGeneratorState) (q q' : hpcc.HpccGenerator) (now : U64) (ack : Nat) (nack : Bool)
    (timers : scalar.hpcc.FeedbackTimers) : Prop where
  before : g.kind = .Hpcc q
  after : g'.kind = .Hpcc q'
  flow : g'.flow = g.flow
  bytes : g'.bytes_emitted = g.bytes_emitted
  token : q'.pacing_timer_payload = q.pacing_timer_payload
  mtu : q'.pacer.mtu_bytes = q.pacer.mtu_bytes
  wire : q'.int_wire_bytes = q.int_wire_bytes
  total : q'.pacer.total_bytes = q.pacer.total_bytes
  rto : q'.rto_ns = q.rto_ns
  slides : Slides q q' ack nack
  clock : Clock g.bytes_emitted now q.rto_ns q.snd_una q.rto_deadline_ns q'.snd_una q'.rto_deadline_ns
    timers.superseded_ns timers.timer_ns
  done : q'.pacer.total_bytes.val ≤ q'.snd_una.val → Idle g'
  just : Idle g' → q'.pacer.total_bytes.val ≤ q'.snd_una.val ∨ Idle g

private theorem noted {g g1 : image.FlowGeneratorState} {node : event.NodeId}
    (note : scalar.qp.note_feedback g node = ok (.Ok (), g1)) : Stays g g1 := by
  unfold scalar.qp.note_feedback at note
  obtain ⟨_, _, note⟩ := bound note
  obtain ⟨_, _, note⟩ := bound note
  obtain ⟨cf, _, note⟩ := bound note
  cases cf with
  | Continue _ => cases same note; exact ⟨rfl, rfl, id⟩
  | Break _ => obtain ⟨_, _, note⟩ := bound note; cases same note; exact .refl _

theorem HpccReacts.keeps {node : event.NodeId} {net : image.SimulationImage} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {hops : Hops} {pfc : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out : HpccReaction}
    (run : HpccReacts node net packet header nack hops pfc position g a out) :
    ∃ q, HpccReacted g out.generator q out.sender a.key.time_ns header.acknowledgment.val nack out.timers := by
  obtain ⟨flow, links, q, g1, history, back, history', _, _, kind, note, _, run, _⟩ := run
  have first := noted note
  unfold scalar.hpcc.feedback at run
  split at run
  · cases same run
  obtain ⟨⟨r, q1⟩, advance, run⟩ := bound run
  simp only [uncurry] at run
  cases r with
  | Err e => simp at run
  | Ok v =>
  obtain ⟨moved, released, fresh⟩ := v
  obtain ⟨⟨token, pacer, wire, rto⟩, slides, clock⟩ := advanced _ advance _ rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨r, q2, h2⟩, control, run⟩ := bound run
  have two := steered _ control
  simp only [uncurry] at run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r, g2, q3⟩, resume, run⟩ := bound run
  obtain ⟨stay, three⟩ := resumed _ resume
  simp only [uncurry] at run
  cases r with
  | Err e => simp at run
  | Ok tick =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨g3, settle, run⟩ := bound run
  obtain ⟨flow', bytes', done, just⟩ := settles_sender _ settle
  have keep := two.trans three
  have all := first.trans stay
  dsimp only at token pacer wire rto slides clock keep
  have same := same run
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨timers, generator, sender, -⟩ := same
  rw [← timers, ← generator, ← sender]
  refine ⟨q, kind, rfl, flow'.trans all.flow, bytes'.trans all.bytes, keep.token.trans token, keep.mtu.trans (by rw [pacer]),
    keep.wire.trans wire, keep.total.trans (by rw [pacer]), keep.rto.trans rto, ?_, ?_, done, fun idle => (just idle).imp_right fun over => all.idle over⟩
  · unfold Slides at slides ⊢; rw [keep.una, keep.next]; exact slides
  · rw [first.bytes] at clock; rw [keep.una, keep.due]; exact clock

/-- **The counters after the reaction**, for an acknowledgment at a packet boundary. -/
theorem HpccReacted.renews {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator} {now : U64} {ack : Nat} {nack : Bool}
    {timers : scalar.hpcc.FeedbackTimers} {sel : Option roce_selective.HostSelectiveRoceState}
    (P : HpccReacted g g' q q' now ack nack timers) (edge : Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val ack)
    (counted : Counted sel g) : fixedOf g' = fixedOf g ∧ (Idle g → Idle g') ∧ Counted sel g' := by
  unfold Counted at counted ⊢
  rw [P.before] at counted
  rw [P.after]
  dsimp only at counted ⊢
  obtain ⟨counts, una, next, order⟩ := counted
  have grows : q.snd_una.val ≤ q'.snd_una.val := by rcases P.slides with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have larger : ∀ {m n : Nat}, Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val m →
      Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val n → Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val (max m n) := by
    intro m n one two
    rcases Nat.le_total m n with le | le
    · rwa [max_eq_right le]
    · rwa [max_eq_left le]
  have ends : Idle g → q'.pacer.total_bytes.val ≤ q'.snd_una.val := fun idle => by
    rw [P.total]; exact (counts.all idle).trans grows
  have una' : Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val q'.snd_una.val := by
    rcases P.slides with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact una
    · exact larger una edge
  refine ⟨?_, fun idle => P.done (ends idle), ⟨by rw [P.bytes, P.total]; exact counts.within,
    fun idle => (P.just idle).elim id ends⟩, by rw [P.mtu, P.total]; exact una', ?_, ?_⟩
  · simp only [fixedOf, P.before, P.after, P.flow, P.token, P.mtu, P.wire, P.total]
  · rw [P.mtu, P.total]
    rcases P.slides with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
    · exact next
    · cases nack
      · exact larger next una'
      · exact una'
  · rcases P.slides with ⟨h, h'⟩ | ⟨_, h'⟩
    · rw [h, h']; exact order
    · rw [h']; cases nack <;> simp

/-- **The timer of the pair after its reaction.** -/
theorem HpccReacted.swap {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator} {a : Raw} {ack seq : Nat} {nack : Bool}
    {timers : scalar.hpcc.FeedbackTimers} {sel : Option roce_selective.HostSelectiveRoceState}
    (P : HpccReacted g g' q q' a.key.time_ns ack nack timers) :
    Swap a.target.val a.key.time_ns.val (armedOf sel g) (armedOf sel g')
      (timers.superseded_ns.map fun t => ⟨.roce q'.pacing_timer_payload.val, t.val⟩)
      ((emits a seq (asks a.target q'.pacing_timer_payload timers.tick_ns timers.timer_ns)).filter
        fun child => child.kind == .retransmissionTimeout) := by
  have grows : q.snd_una.val ≤ q'.snd_una.val := by rcases P.slides with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have := P.clock.swap (seq := seq) (token := q'.pacing_timer_payload) (tick := timers.tick_ns) grows
  unfold armedOf
  rw [P.before, P.after]
  dsimp only
  rw [P.bytes, P.rto, ← P.token]
  exact this

/-! ## The shipped handler -/

/-- **What one successful call does to the run**, without its last part (`AfterPair`). `hops` is the record that the feedback
    brought, and `out` is the pair's reaction. -/
structure HpccFeeds (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (packet : image.PacketDescriptor)
    (header : image.RoceAckHeader) (nack : Bool) (blank children : Children) (s s' : image.HostState)
    (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState) (position : Usize) (hops : Hops)
    (cursor : U64) (out : HpccReaction) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  index : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index)
  generator : s.generators.val[position.val]? = some g
  brings : recordIn (recordsOf s.pfc) packet.id.val = some hops
  reacts : HpccReacts node.id x.image packet header nack hops (unrecorded s.pfc) position g a
    { out with pfc := unrecorded out.pfc }
  records : ∀ q, q ≠ packet.id.val → recordIn (recordsOf out.pfc) q = recordIn (recordsOf s.pfc) q
  row : s' = { s with generators := s.generators.set position out.generator, pfc := out.pfc
                      next_origin_seq := cursor }
  hosts : states y.hosts = (states x.hosts).set node.state_slot.val s'
  indices : layout y.hosts = layout x.hosts
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = x.local_node
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  flag : y.has_selective_roce = x.has_selective_roce
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) packet.id.val false = .ok (packets y)
  /-- It records the arrival of the feedback. -/
  wrote : Completion.Wrote [.arrived packet a.key .Feedback] x y
  paths : KeepsPaths x y
  sent : scalar.qp.timers node.id a out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns
    s.next_origin_seq blank = ok (.Ok (), cursor, children)
  released : y.superseded_timers.val = x.superseded_timers.val ++
    (out.timers.superseded_ns.map fun t => (⟨node.id, out.sender.pacing_timer_payload, t⟩ :
      scalar.SupersededTimer)).toList

/-- The word whether the pair stays parked. -/
private theorem parked {α : Type} {g g' : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {h h' : α} {keep : Bool}
    (run : (if q.pacer_armed then ok (g, h, false) else do
      let b ← core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus
        g.next_emission.status image.GeneratorStatus.Stopped
      let (v, b1) ← if b then do
          let b2 ← if q.next_psn < q.pacer.total_bytes then ok (q.snd_una < q.pacer.total_bytes : Bool) else ok false
          ok (h, b2)
        else ok (h, false)
      ok (g, v, b1)) = ok (g', h', keep)) : g' = g ∧ h' = h ∧ keep = parks g q := by
  unfold parks
  cases armed : q.pacer_armed with
  | true =>
    simp only [armed, ite_true] at run
    cases same run
    exact ⟨rfl, rfl, by simp⟩
  | false =>
    simp only [armed, Bool.false_eq_true, ite_false] at run
    by_cases next : q.next_psn < q.pacer.total_bytes <;> by_cases una : q.snd_una < q.pacer.total_bytes <;>
      cases status : g.next_emission.status <;>
      simp [status, next, una, core.cmp.PartialEq.ne.trait_default,
        core.cmp.PartialEq.ne.default, image.GeneratorStatus.read_discriminant,
        image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, uncurry] at run ⊢ <;>
      simp_all

/-- The borrow of the pair and its reaction, inside one host. -/
theorem hpcc_reacted {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {blank children : Children}
    {settled : scalar.host.Settled} {bytes : U64} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.hpcc_feedback x node a packet header nack blank =
      ok (.Ok (settled, bytes), y, children)) :
    ∃ s i g position hops cursor, ∃ out : HpccReaction, (states x.hosts)[node.state_slot.val]? = some s ∧
      (indices x.hosts)[node.state_slot.val]? = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      s.generators.val[position.val]? = some g ∧ recordIn (recordsOf s.pfc) packet.id.val = some hops ∧
      ((settled.completed = true → out.ended ≠ none) → HpccReacts node.id x.image packet header nack hops (unrecorded s.pfc) position g a
        { out with pfc := unrecorded out.pfc }) ∧
      (∀ q, q ≠ packet.id.val → recordIn (recordsOf out.pfc) q = recordIn (recordsOf s.pfc) q) ∧
      (∃ hs, y = { x with hosts := hs } ∧ layout hs = layout x.hosts ∧
        states hs = (states x.hosts).set node.state_slot.val { s with
          generators := s.generators.set position out.generator, pfc := out.pfc, next_origin_seq := cursor }) ∧
      scalar.qp.timers node.id a out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns
        s.next_origin_seq blank = ok (.Ok (), cursor, children) ∧
      settled.token = out.sender.pacing_timer_payload ∧ settled.superseded_ns = out.timers.superseded_ns ∧
      out.ended = (if settled.completed then
        (U64.checked_add (core.convert.num.FromU64U32.from header.acknowledged_bytes) bytes).map fun bytes =>
          (header.acknowledgment, header.echoed_sent_time_ns, bytes) else none) := by
  unfold scalar.host.TransitionState.hpcc_feedback at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok flow =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨r, wires, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok links =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r1, back⟩, borrow, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => cases same run
  | Ok o =>
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨s, i, g, L, rfl⟩ := lent whole borrow
  simp only at run
  have g_eq : (SourceTick.view s g x.packets).generator = g := rfl
  have pfc_eq : (SourceTick.view s g x.packets).pfc = s.pfc := rfl
  rw [g_eq] at run
  cases kind : g.kind <;> simp only [kind] at run
  case Hpcc q =>
    obtain ⟨⟨r2, g1⟩, note, run⟩ := bound run
    simp only [uncurry] at run
    cases r2 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨o, link⟩, take, run⟩ := bound run
    simp only [uncurry] at run
    cases o with
    | none => cases same run
    | some record =>
    rw [pfc_eq] at take
    obtain ⟨mine, others, plain⟩ := int_taken take
    dsimp only at run
    obtain ⟨⟨o, restore⟩, find, run⟩ := bound run
    simp only [uncurry] at run
    cases o with
    | none => cases same run
    | some history =>
    obtain ⟨restore', find', restored⟩ := history_plain find
    rw [plain] at find'
    dsimp only at run
    obtain ⟨⟨r3, g2, q', history1⟩, react, run⟩ := bound run
    simp only [uncurry] at run
    cases r3 with
    | Err e => simp at run
    | Ok timers =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨g2', history2, keep⟩, park, run⟩ := bound run
    obtain ⟨rfl, rfl, rfl⟩ := parked park
    simp only [uncurry] at run
    obtain ⟨pfc, unpark, run⟩ := bound run
    obtain ⟨⟨r5, cursor, kids⟩, sent, run⟩ := bound run
    simp only [uncurry] at run
    cases r5 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    have unpark : scalar.host.unpark (restore (some history2)) (!parks g2' q') flow.priority position = ok pfc := by
      rw [← unpark]; cases parks g2' q' <;> rfl
    obtain ⟨unpark', records⟩ := unpark_plain unpark
    rw [← (restored history2).1] at unpark'
    obtain ⟨hs, put, index, state⟩ := L.back { SourceTick.view s g x.packets with
      generator := g2', pfc := pfc
      port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }
    refine ⟨s, i, g, position, record.hops, cursor, ⟨g2', q', pfc, timers, hpccEnded header timers.snd_una_before q'⟩, L.state, L.index, L.first,
      L.generator, mine, fun grown => ⟨flow, links, q, g1, history, restore', history2, look, wires, kind, note, find', react, unpark', rfl, ?_⟩,
      fun p other => ?_, ?_⟩
    · intro before after
      refine grown ?_
      split at run <;> rename_i less <;> cases same run
      · exact decide_eq_true after
      · exact absurd before less
    · dsimp only
      rw [records, (restored history2).2]; exact others p other
    split at run <;> rename_i less <;> cases same run <;> refine ⟨⟨hs, put, index, state⟩, sent, rfl, rfl, ?_⟩
    · have less : timers.snd_una_before.val < q'.pacer.total_bytes.val := less
      simp only [hpccEnded, less, true_and, decide_eq_true_eq]; rfl
    · have less : ¬timers.snd_una_before.val < q'.pacer.total_bytes.val := less
      simp [hpccEnded, less]
  all_goals cases same run

/-- **`host_hpcc_feedback_arrival` on the shipped code.** -/
theorem hpcc_fed {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_hpcc_feedback_arrival x node a packet header nack blank =
      ok (.Ok (), y, children)) :
    ∃ x1 mid s s' i g position hops cursor out,
      HpccFeeds x x1 node a packet header nack blank mid s s' i g position hops cursor out ∧
      AfterPair false x1 y node a packet out.ended mid children := by
  unfold scalar.host.TransitionState.host_hpcc_feedback_arrival at run
  obtain ⟨⟨r, x1⟩, ends, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨settled, store', drop, paths⟩ := HostReply.delivered (.inr rfl) store ends
  obtain ⟨hosts1, image1, node1, ledger1, timers1, flag1, switches1⟩ : x1.hosts = x.hosts ∧
      x1.image = x.image ∧ x1.local_node = x.local_node ∧ x1.tcp_sent_segments = x.tcp_sent_segments ∧
      x1.superseded_timers = x.superseded_timers ∧ x1.has_selective_roce = x.has_selective_roce ∧ (x1.switch_states = x.switch_states ∧
        x1.switch_queue_bytes = x.switch_queue_bytes ∧ x1.switch_pfc_orders = x.switch_pfc_orders) := by
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨r1, x2, kids⟩, feed, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => simp at run
  | Ok outcome =>
  obtain ⟨outcome, bytes⟩ := outcome
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨s, i, g, position, hops, cursor, out, host, index, first, generator, brings, reacts, records,
    ⟨hs, rfl, kept, state⟩, sent, token, released, over⟩ := hpcc_reacted (node1.trans whole) feed
  obtain ⟨x3, supersede, run⟩ := bound run
  obtain ⟨ts, rfl, asked⟩ := superseded supersede
  rw [token, released] at asked
  refine ⟨{ x1 with hosts := hs, superseded_timers := ts }, kids, s,
    { s with generators := s.generators.set position out.generator, pfc := out.pfc, next_origin_seq := cursor }, i, g, position,
    hops, cursor, out, ?_, ?_⟩
  · rw [hosts1] at host index state kept
    rw [image1] at reacts
    refine ⟨host, index, first, generator, brings, reacts fun done => ?_, records, rfl, state, kept, switches1, node1, image1, ledger1,
      flag1, store', drop, (HostReply.delivered_wrote store (.inr rfl) ends).frame rfl rfl,
      paths.around rfl rfl rfl rfl rfl, sent, by rw [← timers1]; exact asked⟩
    rw [over, done]
    simp only [done, ite_true, lift, bind_ok] at run
    cases sum : U64.checked_add (core.convert.num.FromU64U32.from header.acknowledged_bytes) bytes with
    | none => rw [sum] at run; cases same run
    | some data => simp
  · rw [over]
    cases done : outcome.completed <;> simp only [done, Bool.false_eq_true, ite_true, ite_false] at run ⊢
    · cases same run; exact ⟨rfl, rfl⟩
    · simp only [lift, bind_ok] at run
      cases sum : U64.checked_add (core.convert.num.FromU64U32.from header.acknowledged_bytes) bytes with
      | none => rw [sum] at run; cases same run
      | some data =>
      rw [sum] at run
      dsimp only at run
      obtain ⟨causes, blank', run⟩ := bound run
      obtain ⟨⟨r2, x4, causes'⟩, complete, run⟩ := bound run
      cases r2 with
      | Err e => simp at run
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
      exact ⟨causes, x4, causes', blank', complete, run⟩

end DispatchProof.HostArm
