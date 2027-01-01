import Proof.Dispatch.ArrivalRoute
import Proof.Dispatch.HpccFeedback
import Proof.Dispatch.SelectiveReaction
import Proof.Dispatch.SelectiveSpares

/-! # Feedback of selective repeat at its sender, on the shipped code

`selectiveHears` is the part of selective repeat in the shared step `pairReplies`: `feedback_ack` or `feedback_nack` rewrites the
two records of the pair, one in its generator and one in the host's table of selective senders. `selective_heard` proves that
`host_roce_selective_feedback_arrival` takes this step, and `selective_spared` what it keeps of the pair. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The step of the protocol -/

/-- Selective feedback with its header. -/
inductive SelectiveSaid where
  | ack (header : roce_selective.RoceSelectiveAckHeader)
  | nack (header : image.RoceSelectiveNackHeader)
  | nsccAck (header : nscc.RoceNsccAckHeader)

namespace SelectiveSaid

/-- The packet that carries it. -/
def kind : SelectiveSaid → image.PacketKind
  | .ack header => .RoceSelectiveAck header
  | .nack header => .RoceSelectiveNack header
  | .nsccAck header => .RoceNsccAck header

/-- The shipped reaction of the pair. -/
def feedback (said : SelectiveSaid) (g : image.FlowGeneratorState) (r : image.RoceGenerator)
    (s : roce_selective.RoceSelectiveSenderState) (ctrl : Option nscc.NsccSender) (node : event.NodeId) (a : Raw) (packet : image.PacketDescriptor)
    (cls : U8) (stop : U64) (full : Bool) :=
  match said with
  | .ack _ | .nsccAck _ => scalar.selective.feedback_ack g r s ctrl node a packet cls stop true full
  | .nack header => scalar.selective.feedback_nack g r s ctrl node a packet header cls stop full

/-- **What it does to the pair.** The request for a trace changes only the records of the trace. -/
theorem parts {said : SelectiveSaid} {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {s s' : roce_selective.RoceSelectiveSenderState} {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor}
    {cls : U8} {stop : U64} {full : Bool} {res : scalar.selective.SelectiveFeedbackResult}
    {ctrl ctrl' : Option nscc.NsccSender} (spoken : packet.kind = said.kind)
    (run : said.feedback g r s ctrl node a packet cls stop full = ok (.Ok res, g', r', s', ctrl')) :
    said.feedback g r s ctrl node a packet cls stop false = ok (.Ok { res with dcqcn := none, record := none }, g', r', s', ctrl') ∧
      ctrl'.isSome = ctrl.isSome ∧ Fed a.key.time_ns g r s res g' r' s' := by
  cases said
  · exact ack_parts (.inl ⟨_, spoken⟩) run
  · exact nack_parts run
  · exact ack_parts (.inr ⟨_, spoken⟩) run

end SelectiveSaid

/-- **The reaction of one selective pair to its feedback.** The records of the trace are no part of it. -/
def selectiveHears : Hears := fun net packet _ sel link _ g a out =>
  ∃ said flow r pair back res g1 r1 s1 c1, packet.kind = SelectiveSaid.kind said ∧ scalar.image_flow net packet.flow = ok (.Ok flow) ∧
    g.kind = .Roce r ∧ scalar.selective.find_sender_mut sel packet.flow = ok (some pair, back) ∧
    said.feedback g r pair.1 pair.2 a.target a packet flow.priority net.stop_time_ns false = ok (.Ok res, g1, r1, s1, c1) ∧
    out = ⟨⟨g1, back (some (s1, c1)), res.timers.tick_ns, res.timers.timer_ns⟩, link, r1.pacing_timer_payload, res.timers.superseded_ns,
      res.completed_stage⟩

theorem selectiveHears_once {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out out' : Reaction} (one : selectiveHears net packet hops sel link position g a out)
    (two : selectiveHears net packet hops sel link position g a out') : out = out' := by
  obtain ⟨said, flow, r, s, back, res, g1, r1, s1, c1, spoken, route, kind, find, step, rfl⟩ := one
  obtain ⟨said', flow', r', s', back', res', g1', r1', s1', c1', spoken', route', kind', find', step', rfl⟩ := two
  obtain rfl : said = said' := by
    have := spoken.symm.trans spoken'
    cases said <;> cases said' <;> simp [SelectiveSaid.kind] at this <;> rw [this]
  obtain rfl : flow = flow' := by simpa using same (route.symm.trans route')
  obtain rfl : r = r' := by simpa using kind.symm.trans kind'
  cases same (find.symm.trans find')
  cases same (step.symm.trans step')
  rfl

/-- Only a host with selective records reacts. -/
theorem selectiveHears_has {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out : Reaction} (run : selectiveHears net packet hops sel link position g a out) :
    sel ≠ none := by
  rintro rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, find, _⟩ := run
  simp [scalar.selective.find_sender_mut] at find

/-! ## What the reaction keeps -/

/-- The three cases of a timer are those of the model. -/
private theorem Turns.swap {a : Raw} {seq : Nat} {token : event.PayloadId} {r r' : image.RoceGenerator} {s s' : Record}
    {released fresh tick : Option U64} (turns : Turns a.key.time_ns r r' s s' released fresh) (rto : 0 < r.rto_ns.val)
    (before : a.key.time_ns.val < U64.max) :
    Swap a.target.val a.key.time_ns.val (pinned token r.rto_deadline_ns (decide (s.active_timer_generation.val ≠ 0)))
      (pinned token r'.rto_deadline_ns (decide (s'.active_timer_generation.val ≠ 0)))
      (released.map fun t => ⟨.roce token.val, t.val⟩)
      ((emits a seq (asks a.target token tick fresh)).filter fun child => child.kind == .retransmissionTimeout) := by
  rw [asked_timer]
  have off : ∀ {d g : U64}, g.val = 0 → pinned token d (decide (g.val ≠ 0)) = none := fun h => by simp [pinned, h]
  have on : ∀ {d g : U64}, g.val ≠ 0 → pinned token d (decide (g.val ≠ 0)) = some ⟨.roce token.val, d.val⟩ :=
    fun h => by simp [pinned, h]
  rcases turns with ⟨rfl, rfl, active, due⟩ | ⟨was, rfl, now', rfl, due⟩ | ⟨rfl, none', rfl⟩
  · rw [active, due]; exact .keep
  · rw [on was, on now']
    refine .renew (child := ⟨⟨r'.rto_deadline_ns.val, eventPhase .retransmissionTimeout, a.target.val, seq + tick.toList.length⟩,
      a.target.val, .retransmissionTimeout, token.val, false⟩) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    change a.key.time_ns.val < r'.rto_deadline_ns.val
    rw [due]
    exact lt_min (Nat.lt_add_of_pos_right (Nat.mul_pos rto (by positivity))) before
  · rw [off none']
    by_cases was : s.active_timer_generation.val = 0
    · rw [off was, ite_eq_right (not_not.mpr was)]; exact .keep
    · rw [on was, ite_eq_left was]; exact .stop

/-- **What the reaction of a selective pair keeps.** It counts packets, so it needs no packet edge. -/
theorem selective_spared {net : image.SimulationImage} {packet : image.PacketDescriptor} {hops : Option Hops}
    {sel : Option roce_selective.HostSelectiveRoceState} {link : Option image.HostPfcState} {position : Usize}
    {g : image.FlowGeneratorState} {a : Raw} {out : Reaction} (reacts : selectiveHears net packet hops sel link position g a out)
    (before : a.key.time_ns.val < U64.max) (own : g.flow = packet.flow) (counted : Counted sel g)
    (_ : ∀ n size total, (factsOf packet).edge = some n → grid g = some (size, total) → Edge size total n) : Spared sel g a out := by
  obtain ⟨said, flow, r, ⟨s, c⟩, back, res, g1, r1, s1, c1, spoken, _, kind, found, react, rfl⟩ := reacts
  obtain ⟨shape, kind1, S, steps, ends⟩ := said.parts spoken react |>.2
  rw [← own] at found
  have wrote := found_before found (s' := s1) steps.flow shape
  have counted0 := counted
  unfold Counted at counted0
  rw [kind] at counted0
  obtain ⟨total, count, C, _, timed⟩ := counted0.2 _ _ found
  obtain ⟨timed1, turns⟩ := steps.timer timed
  have K : Spares sel g ⟨g1, back (some (s1, c1)), res.timers.tick_ns, none⟩ := selective_kept counted kind found shape
    ⟨steps.token, steps.mtu, steps.total, steps.flow, steps.una, steps.order, fun old => (steps.timer old).1⟩ steps.high kind1 S rfl id
  exact
    { fixed := K.fixed
      over := K.rests
      pair := fun t tcp => by rw [kind] at tcp; cases tcp
      ordinary := by simp [fixedOf, kind, Transport.isFalcon]
      token := by unfold fixedOf; rw [kind]; exact congrArg some steps.token.symm
      records := K.records
      kept := wrote.others
      others := K.others
      counted := K.counted
      swap := fun seq => by
        have rule := turns.swap (seq := seq) (token := r1.pacing_timer_payload) (tick := res.timers.tick_ns) timed.1 before
        unfold armedOf
        dsimp only
        rw [kind, kind1, S.flow]
        dsimp only
        rw [recordFor_some found, wrote.record, ← steps.token]
        exact rule
      quits := fun ended => by
        obtain ⟨all, left⟩ := ends ended
        refine ⟨S.done all, ?_⟩
        have rests := timed1.2 left
        obtain ⟨total1, count1, all⟩ := received_iff.mp all
        rw [steps.mtu, steps.total] at count1
        obtain rfl := same (count.symm.trans count1)
        have within : s1.high_ord.val ≤ total.val := by rw [steps.high]; exact C.within
        unfold armedOf
        dsimp only
        rw [kind1, S.flow]
        dsimp only
        rw [wrote.record]
        exact ite_eq_right (by rw [decide_eq_true_eq, rests]; omega) }

/-! ## The shipped handler -/

/-- A store of hosts is its host states and its layout. -/
private theorem store_same {a b : scalar.HostStore} (lay : layout a = layout b) (held : states a = states b) : a = b := by
  have one := congrArg Prod.fst lay
  have form := congrArg Prod.snd lay
  clear lay
  dsimp only [layout, tabled] at one form
  cases a <;> cases b <;> simp only [states, indices, swiftTables, Prod.mk.injEq, reduceCtorEq, and_true, and_false, false_and, List.cons.injEq,
    Option.some.injEq, List.nil_eq, List.cons_ne_nil, List.ne_cons_self, true_and] at one form held <;> try trivial
  · rename_i e e'; cases e; cases e'; simp_all
  · rename_i t t'; cases t; cases t'
    simp only [scalar.HostStore.Table.injEq, scalar.HostTables.mk.injEq]
    exact ⟨alloc.vec.Vec.ext _ _ held, alloc.vec.Vec.ext _ _ one⟩
  · rename_i e e'; obtain ⟨⟨_, _⟩, _⟩ := e; obtain ⟨⟨_, _⟩, _⟩ := e'; simp_all
  · rename_i t t'; obtain ⟨⟨_, _⟩, _⟩ := t; obtain ⟨⟨_, _⟩, _⟩ := t'
    simp only [scalar.HostStore.TableSwift.injEq, scalar.SwiftHostTables.mk.injEq, scalar.HostTables.mk.injEq]
    exact ⟨⟨alloc.vec.Vec.ext _ _ held, alloc.vec.Vec.ext _ _ one⟩, alloc.vec.Vec.ext _ _ form⟩

/-- **The rule for the NACK of a cut packet** (`trim_blame`) reads the pair of the flow and changes nothing. -/
theorem blame_still {x y : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {header : image.RoceSelectiveNackHeader} {b : Bool}
    (whole : x.local_node = none) (run : scalar.host.TransitionState.trim_blame x node flow header = ok (.Ok b, y)) : y = x := by
  unfold scalar.host.TransitionState.trim_blame at run
  obtain ⟨⟨r, back⟩, borrow, run⟩ := bound run
  dsimp only [uncurry] at run
  rcases r with (_ | ⟨position, v⟩) | err
  · cases same run
  · obtain ⟨s, i, g, L, rfl⟩ := lent whole borrow
    have still : back (.Ok (some (position, SourceTick.view s g x.packets))) = x := by
      obtain ⟨hs, eq, lay, held⟩ := L.back (SourceTick.view s g x.packets)
      have back' : written s position (SourceTick.view s g x.packets) = s := by
        have : s.generators.set position g = s.generators := alloc.vec.Vec.ext _ _ (by
          obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp L.generator
          rw [alloc.vec.Vec.set_val_eq]
          exact (congrArg _ at'.symm).trans (List.set_getElem_self fits))
        unfold written SourceTick.view
        dsimp only
        rw [this]
      have : hs = x.hosts := store_same lay (by
        rw [held, back']
        obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp L.state
        exact (congrArg _ at'.symm).trans (List.set_getElem_self fits))
      rw [eq, this]
    dsimp only at run
    split at run
    case h_3 =>
      obtain ⟨o1, _, run⟩ := bound run
      obtain ⟨r1, _, run⟩ := bound run
      cases r1 with
      | Err e => simp at run
      | Ok w =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨_, _, run⟩ := bound run
      cases same run
      exact still
    all_goals cases same run
  · cases same run

/-- **`host_remote_arrival` gives selective feedback to its handler**, in a run with selective repeat. `echo` says whether the feedback
    blames its path: the echo in its header, or for a NACK in a run with trimming the rule of the trimmed packets. -/
theorem selective_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {said : SelectiveSaid} (whole : x.local_node = none)
    (flag : x.has_selective_roce = true) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (spoken : e.descriptor.kind = said.kind)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY true x node a blank = ok (.Ok (), y, out)) :
    ∃ echo, scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY x node a e.descriptor echo blank =
      ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  arrival_read packet read at run
  obtain ⟨entry, stored', got⟩ := packet_read store read
  subst packet
  have eq := Option.some.inj (stored'.symm.trans stored)
  subst entry
  -- The check of selective RoCE handles the packet.
  have handled : ∀ {hit w mid}, scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY x node a e.descriptor blank =
      ok (.Ok hit, w, mid) → hit = true ∧
        ∃ echo, scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY x node a e.descriptor echo blank = ok (.Ok (), w, mid) := by
    intro hit w mid selective
    have last : ∀ {z : Rust} {echo : Bool}, z = x → (do
        let (r1, self2, children1) ← scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY z node a e.descriptor echo blank
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ => ok (core.result.Result.Ok true, self2, children1)
        | .Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame scalar.ExecutionError) residual
          ok (r2, self2, children1)) = ok (.Ok hit, w, mid) → hit = true ∧
        ∃ echo, scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY x node a e.descriptor echo blank = ok (.Ok (), w, mid) := by
      rintro z echo rfl run
      obtain ⟨⟨r, x2, out2⟩, call, run⟩ := bound run
      cases r with
      | Err e => simp [uncurry] at run
      | Ok _ =>
        simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        cases same run; exact ⟨rfl, echo, call⟩
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [spoken] at selective
    cases said with
    | ack header => exact last rfl selective
    | nsccAck header =>
      dsimp only [SelectiveSaid.kind] at selective
      obtain ⟨_, _, selective⟩ := bound selective
      exact last rfl selective
    | nack header =>
      dsimp only [SelectiveSaid.kind] at selective
      split at selective
      · obtain ⟨o, _, selective⟩ := bound selective
        split at selective
        · obtain ⟨⟨r, z⟩, blames, selective⟩ := bound selective
          cases r with
          | Err e => simp [uncurry] at selective
          | Ok b =>
            simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at selective
            exact last (blame_still whole blames) selective
        · exact last rfl selective
      · exact last rfl selective
  obtain hit | ⟨w, mid, tested, more⟩ := probe run
  · exact (handled hit.2).2
  · rcases tested with ⟨off, _⟩ | ⟨_, tested⟩
    · rw [flag] at off; cases off
    · exact nomatch (handled tested).1

/-- The end of a packet after its congested path was noted. -/
private theorem Consumed.noted {x y : Rust} {sp : Option scalar.SprayRuntime} {a : Raw} {packet : image.PacketDescriptor}
    (C : Consumed { x with spray := sp } y a packet) (keeps : KeepsPaths x { x with spray := sp }) : Consumed x y a packet :=
  ⟨C.hosts, C.net, C.whole, C.segments, C.timers, C.flag, C.switches, C.store, C.ends,
    (keeps.trans C.paths fun _ _ was => was).weaken fun _ who => who.elim id id, C.lengths, C.wrote.frame rfl rfl⟩

/-- The handler after the note of a congested path. It is the handler for feedback without an echo. -/
private theorem heard_settled {SPRAY : Bool} {x y : Rust} {sp : Option scalar.SprayRuntime} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {said : SelectiveSaid}
    (real : Real (hostStorage sentBits) x) (owner : node.id = a.target) (stored : packets x a.payload.val = some e)
    (spoken : e.descriptor.kind = said.kind) (keeps : KeepsPaths x { x with spray := sp })
    (run : scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY { x with spray := sp } node a e.descriptor false
      blank = ok (.Ok (), y, out)) : Heard SPRAY selectiveHears x y node a blank out := by
  unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival at run
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨r, z⟩, deliver, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  have C := (consumed (x := { x with spray := sp }) real.store deliver).noted keeps
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨r, z1, out1⟩, react, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok val =>
  obtain ⟨outcome, wire⟩ := val
  simp only [bind_ok, uncurry] at run
  obtain ⟨z2, replaced, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨rows, _, run⟩ := bound run
  obtain ⟨⟨r, w, mid⟩, ask, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [bind_ok, uncurry] at run
  have follow : AfterPair SPRAY w y node a e.descriptor outcome.completed_stage mid out := by
    cases done : outcome.completed_stage with
    | none =>
      rw [done] at run
      cases same run
      exact ⟨rfl, rfl⟩
    | some t =>
      rw [done] at run
      obtain ⟨ack, origin, data⟩ := t
      dsimp only at run
      obtain ⟨causes, start, run⟩ := bound run
      obtain ⟨⟨r2, w1, causes'⟩, complete, run⟩ := bound run
      cases r2 with
      | Err e => simp at run
      | Ok _ =>
      simp only [bind_ok, uncurry] at run
      exact ⟨causes, w1, causes', start, complete, run⟩
  clear run
  unfold scalar.host.TransitionState.selective_feedback at react
  obtain ⟨r, routed, react⟩ := bound react
  cases r with
  | Err e => simp at react
  | Ok flow =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at react
  obtain ⟨b, _, react⟩ := bound react
  cases b with
  | true => cases same react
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
  have sel_eq : (SourceTick.view s g z.packets).selective = s.roce_selective := rfl
  rw [g_eq] at react
  cases kind : g.kind <;> simp only [kind] at react
  case Roce q =>
    obtain ⟨⟨o, put⟩, found, react⟩ := bound react
    rw [sel_eq] at found
    simp only [uncurry] at react
    cases o with
    | none => cases same react
    | some w0 =>
    obtain ⟨w0, ctrl⟩ := w0
    dsimp only at react
    obtain ⟨waited, was, react⟩ := bound react
    rw [spoken] at react
    cases said
    case' ack header =>
      simp only [SelectiveSaid.kind] at react
      obtain ⟨⟨r2, g1, q1, w1, ctrl1⟩, step, react⟩ := bound react
      have step : (SelectiveSaid.ack header).feedback g q w0 ctrl node.id a e.descriptor flow.priority z.image.stop_time_ns full =
        ok (r2, g1, q1, w1, ctrl1) := step
    case' nsccAck header =>
      simp only [SelectiveSaid.kind] at react
      obtain ⟨⟨r2, g1, q1, w1, ctrl1⟩, step, react⟩ := bound react
      have step : (SelectiveSaid.nsccAck header).feedback g q w0 ctrl node.id a e.descriptor flow.priority z.image.stop_time_ns full =
        ok (r2, g1, q1, w1, ctrl1) := step
    case' nack header =>
      simp only [SelectiveSaid.kind] at react
      obtain ⟨⟨r2, g1, q1, w1, ctrl1⟩, step, react⟩ := bound react
      have step : (SelectiveSaid.nack header).feedback g q w0 ctrl node.id a e.descriptor flow.priority z.image.stop_time_ns full =
        ok (r2, g1, q1, w1, ctrl1) := step
    all_goals
      cases r2 with
      | Err e => simp at react
      | Ok res =>
      have quiet := (SelectiveSaid.parts spoken step).1
      rw [owner] at quiet
      simp only [bind_ok, uncurry] at react
      obtain ⟨⟨r3, pfc⟩, seat, react⟩ := bound react
      cases r3 with
      | Err e => simp at react
      | Ok _ =>
      simp only [bind_ok, uncurry] at react
      obtain ⟨⟨r4, cursor, out2⟩, sent, react⟩ := bound react
      cases r4 with
      | Err e => simp at react
      | Ok _ =>
      simp only [bind_ok, uncurry] at react
      obtain ⟨rfl, rfl, rfl, rfl⟩ : outcome = res ∧ wire = q1.pacing_timer_payload ∧
          z1 = back (.Ok (some (position, { SourceTick.view s g z.packets with
            generator := g1, pfc := pfc, selective := put (some (w1, ctrl1))
            port := { (SourceTick.view s g z.packets).port with next_origin_seq := cursor } }))) ∧ out1 = out2 := by
        cases same react; exact ⟨rfl, rfl, rfl, rfl⟩
      let new : Reaction := ⟨⟨g1, put (some (w1, ctrl1)), outcome.timers.tick_ns, outcome.timers.timer_ns⟩, s.pfc, q1.pacing_timer_payload,
        outcome.timers.superseded_ns, outcome.completed_stage⟩
      have R : Reacted selectiveHears x _ node a e.descriptor blank out1 s i g position new pfc cursor :=
        L.reacted (transitions := rows) C (out := new)
          ⟨_, flow, q, (w0, ctrl), put, _, g1, q1, w1, ctrl1, spoken, routed, kind, found, quiet, rfl⟩
          (Linked.refl _ _) (priority_of routed) was seat sent replaced
      exact ⟨e, _, w, out1, mid, s, i, g, position, new, pfc, cursor, stored, by rw [spoken]; rfl, R, ask, follow⟩
  all_goals cases same react

/-- **`host_roce_selective_feedback_arrival` on the shipped code** is the reaction `selectiveHears`, the question to the card,
    and the end of the pair. With an echo, it notes a congested path first. -/
theorem selective_heard {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {blank out : Children}
    {e : StoreSpec.Entry image.PacketDescriptor} {said : SelectiveSaid} (real : Real (hostStorage sentBits) x)
    (owner : node.id = a.target) (stored : packets x a.payload.val = some e) (spoken : e.descriptor.kind = said.kind)
    {echo : Bool} (run : scalar.host.TransitionState.host_roce_selective_feedback_arrival SPRAY x node a e.descriptor echo blank =
      ok (.Ok (), y, out)) : Heard SPRAY selectiveHears x y node a blank out := by
  cases echo with
  | false =>
    exact heard_settled (sp := x.spray) real owner stored spoken (.of rfl rfl) run
  | true =>
    unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival at run
    simp only [ite_true] at run
    obtain ⟨⟨r, x0⟩, note, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨⟨sp, rfl⟩, keeps⟩ := path_noted note
    refine heard_settled real owner stored spoken keeps ?_
    unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival
    simp only [Bool.false_eq_true, ite_false, core.result.Result.Insts.CoreOpsTry.branch, uncurry]
    exact run

/-! ## The case of the arm -/

/-- The packet of the event is selective feedback, at a host with selective records. -/
def SelectiveFeedback (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e said s, packets x a.payload.val = some e ∧ e.descriptor.kind = SelectiveSaid.kind said ∧
    (states x.hosts)[n.state_slot.val]? = some s ∧ s.roce_selective ≠ none

/-- **Selective feedback at its sender** is the shared step with the reaction `selectiveHears`. -/
theorem selective_feedback {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (finite : image.stopTimeNs < U64.max)
    (routes : ArrivalRoutes d HPCC SPRAY reached)
    (includes : ∀ {input a plan timer}, pairReplies fix.content fix.carried selectiveHears .host input a plan timer →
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
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival SelectiveFeedback := by
  refine pair_feedback (hears := selectiveHears) owned ids distinct includes once listed armed run given begin' sized ?_
    (fun heard within => selective_spared heard (Nat.lt_of_le_of_lt within finite)) buf held rest'
  intro x y before n a old children sync mem case own role ran
  have real := sync.valid.2.2.1
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨blank, empty, ran⟩ := routes sync mem role ran
  obtain ⟨e, said, s, stored, spoken, host, has⟩ := case
  have flag : x.has_selective_roce = true := by
    by_contra off
    exact has ((run.still there).plain (by simpa using off) s (List.mem_of_getElem? host))
  obtain ⟨_, ran⟩ := selective_routed real.whole flag real.store stored spoken ran
  exact ⟨_, blank, .inl rfl, empty, selective_heard (sentBits := sentBits) real own stored spoken ran⟩

/-- The packet of the event is feedback that this host only counts. -/
def TalliedFeedback (HPCC : Bool) (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s, packets x a.payload.val = some e ∧ (states x.hosts)[n.state_slot.val]? = some s ∧
    Tallied HPCC s.roce_selective.isSome (sacked s.tcp_receivers e.descriptor.flow true) e.descriptor.kind

/-- **Feedback that a host only counts** is the step `feedbackReplies`. If another host of the run
    has selective records, the handler refuses a selective ACK or NACK at a host without them. -/
theorem tallied_feedback {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : ArrivalRoutes d HPCC SPRAY reached)
    (includes : ∀ {input a plan timer}, feedbackReplies HPCC fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (owners : TimerOwners image net) (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival (TalliedFeedback HPCC) := by
  intro x shown before n h a old children slot this case sync wf live mem owner role ready quiet' ran
  have ordinary : ∀ {p : RustTime.image.PacketDescriptor} {sel row},
      Tallied HPCC sel row p.kind → (Given net (factsOf p) ∨ fits (factsOf p)) → OrdinaryTimer image p.flow.val := by
    intro p sel row counted known
    refine owners.feedback (known.imp_right (sized _).mp) counted.feedback.1 ?_
    change falconPacket p.kind = false
    cases k : p.kind <;> rw [k] at counted <;> first | rfl | exact False.elim counted
  have plain := fun case => plain_feedback owned ids distinct routes includes run given once listed armed ordinary buf held rest' this
    case sync wf live mem owner role ready quiet' ran
  obtain ⟨e, s, stored, host, feedback⟩ := case
  by_cases selective : ∃ said : SelectiveSaid, e.descriptor.kind = said.kind
  · obtain ⟨said, spoken⟩ := selective
    have none' : s.roce_selective.isSome = false := by rw [spoken] at feedback; cases said <;> exact feedback
    cases flag : x.has_selective_roce with
    | false => exact plain ⟨e, s, stored, host, by rw [spoken]; cases said <;> exact flag⟩
    | true =>
      exfalso
      have there := sync.valid.2.2.2.2.2.2.2.2.2
      have real := sync.valid.2.2.1
      subst this
      obtain ⟨blank, _, ran⟩ := routes sync mem role ran
      obtain ⟨_, ran⟩ := selective_routed real.whole flag real.store stored spoken ran
      obtain ⟨_, _, _, _, _, s1, _, _, _, _, _, _, _, _, R, _, _⟩ := selective_heard (sentBits := sentBits) real
        (UScalar.eq_of_val_eq owner) stored spoken ran
      obtain rfl := Option.some.inj (host.symm.trans R.host)
      exact selectiveHears_has R.step (Option.isSome_eq_false_iff.mp none' |> Option.isNone_iff_eq_none.mp)
  · refine plain ⟨e, s, stored, host, ?_⟩
    cases kind : e.descriptor.kind with
    | RoceSelectiveAck header => exact absurd ⟨.ack header, kind⟩ selective
    | RoceNsccAck header => exact absurd ⟨.nsccAck header, kind⟩ selective
    | RoceSelectiveNack header => exact absurd ⟨.nack header, kind⟩ selective
    | _ => rw [kind] at feedback; exact feedback

end DispatchProof.HostArm
