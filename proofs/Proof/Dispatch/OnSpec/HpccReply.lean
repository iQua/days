import Proof.Dispatch.OnSpec.StageRoce

/-! # HPCC acknowledgments and NACKs at their sender

`staged_hpcc_ack` is the step of an acknowledgment or a NACK of HPCC, with or without stages. The step of the sender is
`HpccSpec.Sender.reply`: it covers new bytes, a duplicate, a NACK, the acknowledgment that ends the flow and a late one after that. The
host keeps the telemetry that the sender read last, one entry for each flow, and gives it to the step (`Remembers`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open HpccProof (SenderHolds SenderStill senderOf samplesOf)

variable {net : image.SimulationImage} {s₀ : image.HostState} {id slot : Nat} {input : RoleState Rows .host} {a : Raw} {seq : Nat}

/-! ## What the host keeps for the sender -/

/-- **The host keeps `old` as the last telemetry of the flow**, and `link'` is its link with `new` in the place of `old`. -/
def Remembers (link : Option image.HostPfcState) (flow : event.FlowId) (old new : alloc.vec.Vec hpcc.HpccHistoryEntry)
    (link' : Option image.HostPfcState) : Prop :=
  ∃ (l : image.HostPfcState) (extra : image.HostLinkExtra) (s : hpcc.HostHpccState) (i : Usize) (e : hpcc.HpccSenderHistory),
    let s' := { s with histories := s.histories.set i { e with entries := new } }
    link = some l ∧ link' = some { l with extra := some extra } ∧
    (l.extra = some (.Hpcc s) ∧ extra = .Hpcc s' ∨ ∃ c, l.extra = some (.CreditHpcc c s) ∧ extra = .CreditHpcc c s') ∧
    s.histories.val[i.val]? = some e ∧ e.flow = flow ∧ e.entries = old

/-- The search for the entry of a flow finds an entry of this flow. -/
theorem history_found {histories : Slice hpcc.HpccSenderHistory} {flow : event.FlowId} :
    ∀ (n : Nat) (i : Usize), histories.val.length - i.val = n → ∀ j, hpcc.history_index_loop histories flow i = ok (some j) →
      ∃ e, histories.val[j.val]? = some e ∧ e.flow = flow := by
  intro n
  induction n with
  | zero =>
    intro i left j run
    rw [hpcc.history_index_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
    rw [ite_eq_right (by omega)] at run
    cases same run
  | succ n ih =>
    intro i left j run
    rw [hpcc.history_index_loop] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
    rw [ite_eq_left (by omega)] at run
    obtain ⟨e, read, run⟩ := bound run
    have at' : histories.val[i.val]? = some e := by
      unfold Slice.index_usize at read
      rw [Slice.getElem?_Usize_eq] at read
      split at read
      · simp at read
      · rename_i x here; rw [same read] at here; exact here
    split at run
    · rename_i mine; cases same run; exact ⟨e, at', mine⟩
    · split at run
      · cases same run
      · obtain ⟨k, next, run⟩ := bound run
        have value : k.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize
          rw [next] at this
          simpa using this.2.1
        exact ih k (by omega) j run

/-- **The shipped look-up** reads this entry, and what it gives back writes it. -/
theorem remembered {link : Option image.HostPfcState} {flow : event.FlowId} {old new : alloc.vec.Vec hpcc.HpccHistoryEntry}
    {back} (run : scalar.host.hpcc_history link flow = ok (some old, back)) : Remembers link flow old new (back (some new)) := by
  unfold scalar.host.hpcc_history at run
  rcases link with _ | ⟨x, y, _ | (_ | s | ⟨c, s⟩)⟩
  all_goals simp only [image.HostPfcState.hpcc_state_mut, bind_ok] at run
  all_goals try cases (Prod.mk.inj (same run)).1
  all_goals
    obtain ⟨o, find, run⟩ := bound run
    cases o with
    | none => cases (Prod.mk.inj (same run)).1
    | some position =>
    obtain ⟨⟨entry, put⟩, take, run⟩ := bound run
    unfold hpcc.history_index at find
    obtain ⟨e, at', mine⟩ := history_found _ 0#usize rfl position find
    rw [show s.histories.deref.val = s.histories.val from by simp [alloc.vec.Vec.deref]] at at'
    have ⟨here, write⟩ : entry = e ∧ ∀ v, put v = s.histories.set position v := by
      obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'
      have this := same (take.symm.trans (StoreProof.vindex_mut s.histories position inside))
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1.trans value, fun v => congrFun this.2 v⟩
    have done := same run
    simp only [Prod.mk.injEq, Option.some.injEq] at done
    obtain ⟨kept, given⟩ := done
    subst here
    rw [← given]
    first
      | exact ⟨_, _, s, position, entry, rfl, by simp only [write], .inl ⟨rfl, rfl⟩, at', mine, kept⟩
      | exact ⟨_, _, s, position, entry, rfl, by simp only [write], .inr ⟨c, rfl, rfl⟩, at', mine, kept⟩

/-! ## The step of the sender -/

/-- **The sender has data to send and no tick**, so it waits for a restart of the link. -/
def Pending (f : HpccSpec.Flow) (s : HpccSpec.Sender) : Bool :=
  (match s.pacer with | .idle | .held _ => true | .armed _ | .stopped _ => false) && s.waits f

/-- The shipped code decides it the same way. -/
theorem parks_pending {n : Nat} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}
    (holds : SenderHolds n g q history) : parks g q = Pending (HpccProof.flowOf q) (senderOf g q history) := by
  have status := holds.status
  unfold parks Pending HpccSpec.Sender.waits
  simp only [senderOf, HpccProof.flowOf, HpccProof.pacerOf, HpccSpec.Sender.status, UScalar.lt_equiv] at status ⊢
  cases armed : q.pacer_armed <;> cases held : q.window_parked <;> cases st : g.next_emission.status <;>
    simp only [armed, held, st, HpccProof.statusOf, Bool.false_eq_true, ite_false, ite_true] at status ⊢ <;> simp_all
  all_goals first | rfl | (split at status <;> simp_all)

/-- The flow of the specification is a constant. -/
theorem _root_.HpccProof.SenderStill.same {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator} (still : SenderStill g q g' q') :
    HpccProof.flowOf q' = HpccProof.flowOf q := by
  unfold HpccProof.flowOf
  rw [still.config, still.mtu, still.total, still.interval, still.overhead, still.rto]

/-- **An acknowledgment or a NACK is a step of the HPCC specification** (`HpccSpec.Sender.reply`). The sender reads the telemetry `hops` with the links
    of its route, unless the flow is finished. The new state of the controller includes the telemetry that the host keeps from now on. The timers of
    the host are those of the step. The host has the position of the pair in the set of its class only as long as the pair needs a restart. -/
def HpccAckedOnSpec (net : image.SimulationImage) (header : image.RoceAckHeader) (nack : Bool) (hops : Hops) (link : Option image.HostPfcState)
    (position : Usize) (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (a : Raw) (out : HpccReaction) : Prop :=
  ∃ (flow : image.FlowDescriptor) (links : alloc.vec.Vec (event.LinkId × U64)) (old new : alloc.vec.Vec hpcc.HpccHistoryEntry)
    (link' : Option image.HostPfcState) (samples : List HpccSpec.LinkSample) (r : HpccSpec.Reply) (count : U64),
    scalar.image_flow net g.flow = ok (.Ok flow) ∧ scalar.host.switch_links net flow.route.deref = ok (.Ok links) ∧
    Remembers link g.flow old new link' ∧
    (¬(HpccProof.flowOf q).total ≤ max q.snd_una.val header.acknowledgment.val → samplesOf links.deref hops.deref = some samples) ∧
    (senderOf g q old.val).reply (HpccProof.flowOf q) a.key.time_ns.val net.stop_time_ns.val header.acknowledgment.val nack samples = some r ∧
    senderOf out.generator out.sender new.val = r.sender ∧ out.generator.kind = .Hpcc out.sender ∧
    out.timers.superseded_ns.map (·.val) = r.cancelled ∧ out.timers.timer_ns.map (·.val) = r.timer ∧ out.timers.tick_ns.map (·.val) = r.tick ∧
    count.val = g.feedback.arrivals.val + 1 ∧
    SenderStill { g with feedback := { g.feedback with arrivals := count } } q out.generator out.sender ∧
    scalar.host.unpark link' (!Pending (HpccProof.flowOf q) r.sender) flow.priority position = ok out.pfc

/-- **The acknowledgment ends the flow**: the window reaches the last byte, and it was not there before. -/
def HpccEnds (q q' : hpcc.HpccGenerator) : Prop := q.snd_una.val < q.pacer.total_bytes.val ∧ q.pacer.total_bytes.val ≤ q'.snd_una.val

theorem Holding.reacts {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {hops : Hops} {link : Option image.HostPfcState}
    {position : Usize} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {out : HpccReaction} (holding : Holding g q) (kind : g.kind = .Hpcc q)
    (own : g.flow = packet.flow) (run : HpccReacts a.target net packet header nack hops link position g a out) :
    HpccAckedOnSpec net header nack hops link position g q a out ∧ (out.ended ≠ none ↔ HpccEnds q out.sender) := by
  obtain ⟨flow, links, q0, g1, old, back, new, look, wires, kind', note, find, fed, unpark, ended, room⟩ := run
  cases kind.symm.trans kind'
  have noted := RoceProof.note_refines g a.target
  split at noted
  case isFalse => rw [noted] at note; simp at note
  obtain ⟨count, noted, more⟩ := noted
  have eq := same (note.symm.trans noted)
  simp only [Prod.mk.injEq, true_and] at eq
  subst eq
  obtain ⟨samples, r, reads, reply, state, cancelled, timer, tick, before, _, ⟨n, holds, _⟩, is, still⟩ :=
    HpccProof.feedback_refines ((holding.noted count).with old.val) fed
  refine ⟨⟨flow, links, old, new, back (some new), samples, r, count, own ▸ look, wires, own ▸ remembered find, reads, reply, state, is, cancelled,
    timer, tick, more, still, ?_⟩, ?_⟩
  · rw [← state, ← still.same, ← parks_pending holds]; exact unpark
  · rw [before, still.total] at room
    refine ⟨fun some' => ?_, fun ends => room ends.1 ends.2⟩
    rw [ended] at some'
    unfold hpccEnded at some'
    split at some'
    · rename_i ends; rw [before, still.total] at ends; exact ends
    · exact absurd rfl some'

/-! ## The row -/

/-- **An acknowledgment or a NACK at an HPCC sender**, with the telemetry `hops` that it brought. `HpccAckedOnSpec` is the step of the sender. If the
    acknowledgment ends the flow, the end counts at each stage of the host that lists it, and the stages that are ready start. -/
def StagedHpccAck (net : image.SimulationImage) (content : Nat → Nat → Option Content) (carried : Nat → Nat → Option Hops) (a : Raw) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ (packet : image.PacketDescriptor) (header : image.RoceAckHeader) (nack : Bool) (hops : Hops) (position : Usize)
    (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) (out : HpccReaction) (first : Plan HostArm.Kept),
    Brings content a packet ∧ HpccSays packet.kind header nack ∧ carried a.payload.val a.target.val = some hops ∧
    input.privateState.rest.state.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧ g.kind = .Hpcc q ∧
    HpccAckedOnSpec net header nack hops input.privateState.rest.state.pfc position g q a out ∧
    first = { rest := { input.privateState.rest with state := { input.privateState.rest.state with
                generators := input.privateState.rest.state.generators.set position out.generator, pfc := out.pfc } }
              wake := input.privateState.wake, waiting := input.privateState.waiting, join := ⟨false, [], [], [], input.serviceQueue⟩
              ops := asks a.target out.sender.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns, ends := some .Feedback } ∧
    (¬HpccEnds q out.sender ∧ Follows a seq first res ∨
      HpccEnds q out.sender ∧ ∃ (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun), input.privateState.rest.index = some i ∧
        Feeds net a.target a.key.time_ns input.privateState.rest.state.roce_selective (·.local) packet.flow .completed
          (tablesOf (boardAfter input first i)) ms (tablesOf c) ∧
        Follows a seq (withStarts first i c ms) res)

/-- **Each acknowledgment and each NACK at an HPCC sender is a step of the specification**, with or without stages. -/
theorem staged_hpcc_ack {content : Nat → Nat → Option Content} {carried : Nat → Nat → Option Hops} {plan : Plan HostArm.Kept}
    {timer : Option ArmedTimer} {res : TransitionResult Rows .host} (one : OneSender net) (joined : Joined net)
    (now : OccursAt net slot input.privateState.rest) (first' : net.host_states.val[slot]? = some s₀) (all : Sided net s₀ input.privateState.rest)
    (does : hpccReplies content carried .host input a plan timer) (follows : Follows a seq plan res) :
    StagedHpccAck net content carried a seq input res := by
  obtain ⟨packet, header, nack, hops, position, i, g, out, c, ms, first, brought, spoken, record, index, finds, at', step, made, starts,
    rfl, _⟩ := does
  have own := now.occurs.image
  have flow : g.flow = packet.flow := now.occurs.named index finds at'
  have ⟨_, _, q, _, _, _, _, _, _, kind, _⟩ := step
  have good := Senders.window (id := 0) (all.senders first') now (List.mem_of_getElem? at') kind
  rw [own] at step starts
  obtain ⟨spec, ends⟩ := good.reacts kind flow step
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, kind', _, _, _, _, still, _⟩ := spec
  refine ⟨packet, header, nack, hops, position, g, q, out, first, brought, spoken, record, at', flow, kind, spec, made, ?_⟩
  rcases follows_feeds now one joined index finds at' still.flow (fun t is => by cases kind'.symm.trans is) (by rw [made]) all.2 (by rw [made]) starts
    with ⟨none', rfl, rfl⟩ | ⟨some', feeds⟩
  · refine .inl ⟨fun e => ends.mpr e none', ?_⟩
    rw [show withStarts first i (boardAfter input first i) [] = first by subst made; exact withStarts_quiet index rfl] at follows
    exact follows
  · exact .inr ⟨ends.mp some', i, c, ms, index, feeds, follows⟩

end DispatchProof.OnSpec
