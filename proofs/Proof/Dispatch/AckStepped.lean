import Proof.Dispatch.SackAcked
import Proof.Dispatch.BbrBoards

/-! # What an acknowledgment changes at a sender with a scoreboard

A TCP sender with a scoreboard runs `sack::step`, or `bbr::step` if it has a row of BBR. A run needs the same facts of both steps. `Stepped`
holds them, `fed_stepped` reads them from `sack::step` and `went_stepped` from `bbr::step`. -/

namespace DispatchProof.AckStep

open Aeneas Aeneas.Std Result RustTime
open HostArm TcpTimeout

/-- **What the step of an acknowledgment changes.** `g` and `t` are the sender before the step, `g'` and `t'` after it. `kept` is the old
    timer if the step keeps it. `ended` is the end of the flow, as the stages read it. -/
structure Stepped (src : scalar.tcp.Source) (h h' : image.HostState) (pos : Usize) (p : image.PacketDescriptor) (g g' : image.FlowGeneratorState)
    (t t' : image.TcpGenerator) (kept : Option image.TcpTimerState) (plan : scalar.TcpSendPlan) (superseded : Option scalar.SupersededTimer)
    (ended : Option (U64 × U64 × U64)) : Prop where
  kind : g'.kind = .Tcp t'
  flow : g'.flow = g.flow
  /-- Nothing else in the host changes. Only the option of the packet goes. -/
  frame : ∃ table table', h.tcp_receivers = .WithSack table ∧ table'.rows = table.rows ∧ table'.receivers = table.receivers ∧
    (∀ q, q ≠ p.id.val → SwitchArm.replyIn table'.live q = SwitchArm.replyIn table.live q) ∧
    h' = { h with generators := h.generators.set pos g', tcp_receivers := .WithSack table', next_payload_seq := h'.next_payload_seq
                  sourced_packets := h'.sourced_packets }
  grows : h.next_payload_seq.val ≤ h'.next_payload_seq.val
  counted : Counted h.roce_selective g'
  fixed : fixedOf g' = fixedOf g
  each : ∀ q ∈ plan.packets.val, q.flow = src.flow ∧ (∃ d, q.kind = .TcpData d) ∧ q.ecn_marked = false ∧ TcpLedger.Inside t.total_bytes q ∧
    q.id.val % src.nodes.val = src.node.val ∧ h.next_payload_seq.val ≤ q.id.val / src.nodes.val ∧ q.id.val / src.nodes.val < h'.next_payload_seq.val
  idle : Idle g → plan.packets.val = [] ∧ Idle g'
  rest : AtRest (scores h.tcp_receivers) g → AtRest (scores h'.tcp_receivers) g'
  tickers : tickersOf (scores h'.tcp_receivers) = tickersOf (scores h.tcp_receivers)
  issued : IdsIssued src.nodes.val h.next_payload_seq.val g → IdsIssued src.nodes.val h'.next_payload_seq.val g'
  boards : ∀ (l : List image.FlowGeneratorState) (i : ℕ), Boarded l (scores h.tcp_receivers) → l[i]? = some g →
    (∀ j g1, l[j]? = some g1 → g1.flow = src.flow → j = i) → Boarded (l.set i g') (scores h'.tcp_receivers)
  /-- The old timer stays or is released. -/
  releases : (kept = t.active_timer ∧ superseded = none) ∨
    (kept = none ∧ superseded = t.active_timer.map fun e => ⟨src.node, e.attempt, e.deadline_ns⟩)
  arms : (plan.timer = none ∧ t'.active_timer = kept) ∨
    ∃ e, plan.timer = some e ∧ kept = none ∧ t'.active_timer = some e ∧ src.now.val < e.deadline_ns.val
  /-- After the end of the flow no stage starts the sender again, and it has no timer. -/
  done : ended ≠ none → (Idle g' ∨ t'.next_sequence.val ≠ 0 ∧ ¬ WithBbr (scores h'.tcp_receivers) g'.flow) ∧ t'.active_timer = none

variable {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {p : image.PacketDescriptor}

/-! ## The sender without BBR -/

section
open OnSpec.Sack

variable {rows : StepRows} {tm : Option Nat} {step : scalar.sack.Step} {o : Output} {kept : Option image.TcpTimerState}

theorem fed_stepped (pre : StepInputs src h pos (.Feedback p) rows tm) (W : Written src h pos (.Feedback p) rows tm step h' o kept)
    (counts : Counted h.roce_selective rows.gen) (small : src.node.val < src.nodes.val) (positive : 0 < rows.tcp.total_bytes.val)
    (free : ¬ WithBbr (scores h.tcp_receivers) rows.gen.flow) :
    Stepped src h h' pos p rows.gen o.gen rows.tcp o.tcp kept step.plan step.superseded (endedBy step) := by
  have T := (TcpCounts.counted_tcp pre.kind).mp counts
  have kindO : o.gen.kind = .Tcp o.tcp := by rw [W.generator]; rfl
  obtain ⟨counted2, fixed2⟩ := fed_counted pre W counts
  have T2 := (TcpCounts.counted_tcp kindO).mp counted2
  have same' : tickersOf (scores h'.tcp_receivers) = tickersOf (scores h.tcp_receivers) := by rw [W.frame, pre.mode]; rfl
  have quiet (idle : Idle rows.gen) := fed_quiet pre W counts (T.1.within.trans (T.2 idle))
  refine ⟨kindO, by rw [W.generator]; rfl, ⟨_, { rows.table with senders := ⟨rows.before ++ (rows.gen.flow, o.board) :: rows.after⟩, live := o.live },
      pre.mode, rfl, rfl, fun q other => fed_live W q other, W.frame⟩, by have := W.advance; omega, counted2, fixed2,
    fun q mem => fed_each pre W T.1.valid small mem, fun idle => ⟨(quiet idle).1, (quiet idle).2.2.1 idle⟩, ?_, same', fed_issued pre W small counts,
    fun l i old at' lone => old.stepped pre W rfl at' lone (by rw [← pre.flow]; exact free), (fed_timer W).1, ?_, fun some' => ?_⟩
  · exact .plain free (by rw [W.generator]; rfl) (fun unsent => (fed_quiet pre W counts (by have := unsent.2 _ pre.kind; omega)).2.2.2 positive unsent)
      (same := same')
  · rcases (fed_timer W).2 with same' | ⟨e, a1, a2, a3, _, _, _, _, deadline⟩
    · exact .inl same'
    · have := T2.1.rto
      exact .inr ⟨e, a1, a2, a3, by omega⟩
  · unfold endedBy at some'
    cases is : step.completed with
    | none => rw [is] at some'; exact absurd rfl some'
    | some hd =>
      obtain ⟨_, all, none'⟩ := fed_done W is
      refine ⟨.inr ⟨by omega, fun on => free ?_⟩, none'⟩
      obtain ⟨e, inside, eq⟩ := on
      exact ⟨e, same' ▸ inside, eq.trans (by rw [W.generator]; rfl)⟩

end

/-! ## The sender with BBR -/

section
open BbrProof.Host BbrCall
open RustTime.scalar.host.bbr (Step)

variable {a o : Rows} {live : OnSpec.Sack.Replies} {completed : Option image.TcpAckHeader} {step : Step} {out : List sack.Segment}
  {header : image.TcpAckHeader} {blocks : sack.SackBlocks}

theorem went_stepped (W : Went src h pos a a.tcp.active_timer live 1 completed step h' o out) (read : BbrProof.Host.Decoded p a.table.live live header blocks)
    (counts : Counted h.roce_selective a.gen) (small : src.node.val < src.nodes.val)
    (first : a.gen.next_emission.status = .Scheduled → a.tcp.bytes_in_flight.val = 0)
    (over : completed ≠ none → a.tcp.total_bytes.val ≤ o.tcp.highest_ack.val) :
    Stepped src h h' pos p a.gen o.gen a.tcp o.tcp (if step.superseded = none then a.tcp.active_timer else none) step.plan step.superseded (bbrEnded step) := by
  have T := (TcpCounts.counted_tcp W.rows.kind).mp counts
  have una := W.held.una
  have top : o.tcp.next_sequence.val ≤ a.tcp.total_bytes.val := by
    have := (W.held.kept.rep none).sound.nxt
    rw [← W.left.tcp.1]; exact this
  have flight : a.tcp.bytes_in_flight.val = a.tcp.next_sequence.val - a.tcp.highest_ack.val := by have := T.1.flight; omega
  obtain ⟨counted2, fixed2⟩ := W.counted counts
  have rests : a.tcp.total_bytes.val ≤ o.tcp.highest_ack.val → o.tcp.active_timer = none := fun all => W.held.timer.mpr (top.trans all)
  refine ⟨W.kind, W.flow, ⟨_, o.table, W.rows.mode, by rw [W.left.table]; rfl, by rw [W.left.table]; rfl, fun q other => ?_, ?_⟩, ?_, counted2, fixed2,
    fun q mem => ?_, fun idle => ?_, fun old => ?_, W.tickers, W.issued small flight first, fun l i old at' lone => boarded old W at' lone, ?_, ?_,
    fun some' => ?_⟩
  · rw [W.left.table]
    rcases read with ⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩
    · rw [e]; rfl
    · rw [e]; exact consumed _ _ _ other
  · rw [W.left.table]; exact W.left.frame
  · have := W.used; omega
  · obtain ⟨a1, a2, a3, a4⟩ := W.each mem
    exact ⟨a1, a2, a3, a4, W.numbered small mem⟩
  · exact W.rests counts idle
  · have on := W.paced
    refine ⟨fun off => absurd ?_ off, fun _ t kind rests => ?_⟩
    · unfold WithBbr; rw [W.tickers, W.flow, W.rows.flow]; exact on
    · obtain rfl := image.FlowGeneratorKind.Tcp.inj (W.kind.symm.trans kind)
      have := W.held.flight
      have := W.held.timer.mp rests
      omega
  · split
    · rename_i none'; exact .inl ⟨rfl, none'⟩
    · rename_i some'
      rcases W.left.timer with ⟨_, _, none'⟩ | ⟨_, sup⟩
      · exact absurd none' some'
      · exact .inr ⟨rfl, sup⟩
  · cases is : step.plan.timer with
    | none =>
      refine .inl ⟨rfl, ?_⟩
      rcases W.left.timer with ⟨same', _, none'⟩ | ⟨same', sup⟩
      · rw [ite_eq_left none']; exact same'
      · rw [is] at same'
        rw [← same']
        split
        · rename_i none'
          rw [none'] at sup
          exact (Option.map_eq_none_iff.mp sup.symm).symm
        · rfl
    | some e =>
      refine .inr ⟨e, rfl, ?_, (W.starts is).1, W.due T.1.rto is⟩
      split
      · rename_i none'; exact W.fresh none' is
      · rfl
  · unfold bbrEnded at some'
    rw [W.left.completed] at some'
    have all := over fun none' => some' (by rw [none']; rfl)
    exact ⟨.inl (W.finished all), rests all⟩

end

/-! ## Both senders -/

/-- A step ran, so there is a TCP sender at the place. -/
theorem _root_.DispatchProof.HostArm.AckHeard.sender {o : Scores} {plan : scalar.TcpSendPlan} {superseded : Option scalar.SupersededTimer}
    {ended : Option (U64 × U64 × U64)} {events : List scalar.ChildEmission} (H : AckHeard o src h pos p h' plan superseded ended events) :
    ∃ g t, h.generators.val[pos.val]? = some g ∧ g.kind = .Tcp t := by
  cases H with
  | plain _ run => exact fed_sender run
  | paced _ run => exact BbrCall.ran_sender run

variable {g : image.FlowGeneratorState} {t : image.TcpGenerator}

/-- A sender with BBR, its rows and its step. -/
theorem paced_went {step : scalar.host.bbr.Step} (position : h.generators.val[pos.val]? = some g) (kind : g.kind = .Tcp t) (flow : g.flow = src.flow)
    (counts : Counted h.roce_selective g) (boards : Boarded h.generators.val (scores h.tcp_receivers))
    (run : scalar.host.bbr.step src h pos (.Feedback p) = ok (.Ok step, h')) :
    ∃ a o out header blocks live completed, a.gen = g ∧ a.tcp = t ∧ (a.gen.next_emission.status = .Scheduled → a.tcp.bytes_in_flight.val = 0) ∧
      BbrProof.Host.Decoded p a.table.live live header blocks ∧ BbrCall.Went src h pos a a.tcp.active_timer live 1 completed step h' o out ∧
      (completed ≠ none → a.tcp.total_bytes.val ≤ o.tcp.highest_ack.val) := by
  have T := ((TcpCounts.counted_tcp kind).mp counts).1
  obtain ⟨a, o, out, header, blocks, live, e1, e2, steady, decoded, W, _⟩ := BbrCall.feedback_went position flow kind T.valid
    (fun e is => (T.timer e is).1) (BbrCall.lone_boarded boards (List.mem_of_getElem? position)) run
  refine ⟨a, o, out, header, blocks, live, _, e1, e2, steady.first, decoded, W, fun some' => ?_⟩
  split at some'
  · rename_i both; rw [both.2]
  · exact absurd rfl some'

/-- **The step of an acknowledgment, whichever it is.** The events beside those of the timer and of the transmitter are departures of the
    flow, which name its packet. -/
theorem _root_.DispatchProof.HostArm.AckHeard.stepped {plan : scalar.TcpSendPlan} {superseded : Option scalar.SupersededTimer}
    {ended : Option (U64 × U64 × U64)} {events : List scalar.ChildEmission}
    (H : AckHeard (scores h.tcp_receivers) src h pos p h' plan superseded ended events) (position : h.generators.val[pos.val]? = some g)
    (kind : g.kind = .Tcp t) (flow : g.flow = src.flow) (same : p.flow = src.flow) (role : sackRole p.kind = some true)
    (hit : sacked h.tcp_receivers p.flow true = true) (counts : Counted h.roce_selective g)
    (boards : Boarded h.generators.val (scores h.tcp_receivers)) (small : src.node.val < src.nodes.val) (positive : 0 < t.total_bytes.val) :
    (∃ g' t' kept, Stepped src h h' pos p g g' t t' kept plan superseded ended) ∧
      ∀ c ∈ events, c.target = src.node ∧ c.kind = .PacingTimer ∧ (g.flow, c.payload) ∈ tickersOf (scores h.tcp_receivers) := by
  cases H with
  | plain free run =>
    have valid := ((TcpCounts.counted_tcp kind).mp counts).1.valid
    obtain ⟨rows, rfl, rfl, pre⟩ := (Boards.boarded boards).takes (src := src) (input := .Feedback p) (same ▸ hit) position flow kind valid
      ⟨same, by cases k : p.kind <;> rw [k] at role <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | cases role⟩
    obtain ⟨o, kept, W⟩ := OnSpec.Sack.feedback_spec pre run
    exact ⟨⟨_, _, _, fed_stepped pre W counts small positive (by rw [flow, ← same]; exact free)⟩, by simp⟩
  | paced on run =>
    obtain ⟨a, o, out, header, blocks, live, completed, rfl, rfl, first, decoded, W, over⟩ := paced_went position kind flow counts boards run
    refine ⟨⟨_, _, _, went_stepped W decoded counts small first over⟩, fun c is => ?_⟩
    obtain ⟨eq, mem⟩ := W.departs (Option.mem_toList.mp is)
    rw [eq, W.rows.flow]
    exact ⟨rfl, rfl, mem⟩

/-- **The step reads only one option.** `k` is the host with other options in flight. -/
theorem _root_.DispatchProof.HostArm.AckHeard.framed {plan : scalar.TcpSendPlan} {superseded : Option scalar.SupersededTimer}
    {ended : Option (U64 × U64 × U64)} {events : List scalar.ChildEmission} {k : image.HostState} {table : image.SackHost} {live : OnSpec.Sack.Replies}
    (H : AckHeard (scores h.tcp_receivers) src h pos p h' plan superseded ended events) (position : h.generators.val[pos.val]? = some g)
    (kind : g.kind = .Tcp t) (flow : g.flow = src.flow) (same : p.flow = src.flow) (role : sackRole p.kind = some true)
    (hit : sacked h.tcp_receivers p.flow true = true) (counts : Counted h.roce_selective g)
    (boards : Boarded h.generators.val (scores h.tcp_receivers))
    (generators : k.generators = h.generators) (cursor : k.next_payload_seq = h.next_payload_seq) (sourced : k.sourced_packets = h.sourced_packets)
    (mode : h.tcp_receivers = .WithSack table) (other : k.tcp_receivers = .WithSack { table with live := live })
    (reply : SwitchArm.replyIn live p.id.val = SwitchArm.replyIn table.live p.id.val) :
    ∃ k', AckHeard (scores h.tcp_receivers) src k pos p k' plan superseded ended events ∧ k'.generators = h'.generators ∧
      k'.next_payload_seq = h'.next_payload_seq ∧ k'.sourced_packets = h'.sourced_packets ∧
      withoutOptions k'.tcp_receivers = withoutOptions h'.tcp_receivers := by
  cases H with
  | plain free run =>
    have valid := ((TcpCounts.counted_tcp kind).mp counts).1.valid
    obtain ⟨rows, rfl, rfl, pre⟩ := (Boards.boarded boards).takes (src := src) (input := .Feedback p) (same ▸ hit) position flow kind valid
      ⟨same, by cases k : p.kind <;> rw [k] at role <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | cases role⟩
    obtain rfl := image.TcpReceivers.WithSack.inj (pre.mode.symm.trans mode)
    obtain ⟨k', ran, rest⟩ := fed_framed pre generators cursor sourced other (by rw [reads_reply, reads_reply]; exact reply) run
    exact ⟨k', .plain free ran, rest⟩
  | paced on run =>
    obtain ⟨a, o, out, header, blocks, live', completed, rfl, rfl, _, _, W, _⟩ := paced_went position kind flow counts boards run
    obtain rfl := image.TcpReceivers.WithSack.inj (W.rows.mode.symm.trans mode)
    obtain ⟨k', ran, rest⟩ := BbrCall.feedback_framed W.rows generators cursor sourced other
      (by have e := reply; rw [← reads_reply, ← reads_reply] at e; exact e) run
    exact ⟨k', .paced on ran, rest⟩

end DispatchProof.AckStep
