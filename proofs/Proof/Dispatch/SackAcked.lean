import Proof.Dispatch.SackBegin
import Proof.Dispatch.SackBoards
import Proof.Dispatch.SackSent
import Proof.Dispatch.SackReplies

/-! # An acknowledgment at a SACK sender

`Written` (`OnSpec/SackStep.lean`) says which step of the specification `sack::step` takes for an acknowledgment. Here are the facts that a
run needs from it: the counters and the ids of the sender, its segments and its timer, and that the step reads of the replies of the host
only the one that the packet carries (`fed_framed`). -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open OnSpec.Sack

/-- The timer fields that a retained timer keeps. -/
private theorem kept_or {old : Option image.TcpTimerState} {action : sack.TimerAction} {src : scalar.tcp.Source} :
    (retained old action = old ∧ cancelled src old action = none) ∨
      (retained old action = none ∧ cancelled src old action = old.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩) := by
  cases action
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩

section
variable {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {p : image.PacketDescriptor} {rows : StepRows} {tm : Option Nat}
  {step : scalar.sack.Step} {o : Output} {kept : Option image.TcpTimerState} {sel : Option roce_selective.HostSelectiveRoceState}

/-- `sack::step` ran, so there is a TCP sender at the place. -/
theorem fed_sender {input : scalar.sack.Input} (run : scalar.sack.step src h pos input = ok (.Ok step, h')) :
    ∃ g s, h.generators.val[pos.val]? = some g ∧ g.kind = .Tcp s := by
  unfold scalar.sack.step at run
  obtain ⟨⟨g, put⟩, read, run⟩ := TcpProof.stepped run
  have lt : pos.val < h.generators.val.length := by
    by_contra off
    simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      List.getElem?_eq_none (Nat.le_of_not_lt off)] at read
  rw [StoreProof.vindex_mut h.generators pos lt] at read
  simp only [ok.injEq, Prod.mk.injEq] at read
  obtain ⟨at', _⟩ := read
  cases kind : g.kind with
  | Tcp s => exact ⟨g, s, at' ▸ List.getElem?_eq_getElem lt, kind⟩
  | _ => simp only [uncurry, kind] at run; simp at run

/-- What the acknowledgment sent, in the fields of the generated sender. -/
theorem fed_sends (pre : StepInputs src h pos (.Feedback p) rows tm) (W : Written src h pos (.Feedback p) rows tm step h' o kept)
    (valid : TcpProof.Host.Valid rows.tcp) :
    rows.tcp.highest_ack.val ≤ o.tcp.highest_ack.val ∧ o.tcp.next_sequence.val = rows.tcp.next_sequence.val + freshBytes o.ss ∧
      (∀ g ∈ o.ss, 1 ≤ g.size ∧ g.start + g.size ≤ rows.tcp.total_bytes.val) ∧
      (TcpProof.controlOf o.tcp.control).Valid rows.tcp.mss_bytes.val o.tcp.next_sequence.val ∧
      TcpProof.mode o.tcp.control = TcpProof.mode rows.tcp.control ∧ (0 < rows.tcp.rto_ns.val → 0 < o.tcp.rto_ns.val) ∧
      (rows.tcp.next_sequence.val ≤ rows.tcp.highest_ack.val → o.ss = [] ∧ o.tcp.highest_ack.val = rows.tcp.highest_ack.val) := by
  obtain ⟨_, ack, _, did, _⟩ := W.rule
  have R := pre.valid
  have point : (SackProof.senderOf rows.tcp rows.board tm).control.recover ≤ (SackProof.senderOf rows.tcp rows.board tm).nxt := by
    refine le_of_eq_of_le ?_ valid.control.2.2
    change (SackProof.controlOf rows.tcp.control).recover = (TcpProof.controlOf rows.tcp.control).recover
    cases rows.tcp.control <;> rfl
  obtain ⟨una, sent, each, top, marks, rto⟩ := SackSpec.Sender.onAck_sends R.sound point (SackProof.ackOf ack) src.now.val
  have quiet := SackSpec.Sender.onAck_quiet R.sound point (ack := SackProof.ackOf ack) (now := src.now.val)
  rw [did] at una sent each top marks rto quiet
  refine ⟨una, sent, each, ⟨?_, ?_, ?_⟩, ?_, fun old => ?_, quiet⟩
  · have := W.rep.ready
    cases c : o.tcp.control <;> rw [c] at this <;> exact this
  · have mss := W.rep.mss
    rw [W.mss] at mss
    rw [mss]
    cases o.tcp.control <;> rfl
  · refine le_of_eq_of_le ?_ top
    change _ = (SackProof.controlOf o.tcp.control).recover
    cases o.tcp.control <;> rfl
  · have marks : (SackProof.controlOf o.tcp.control).marks = (SackProof.controlOf rows.tcp.control).marks := marks
    cases c : o.tcp.control <;> cases d : rows.tcp.control <;> rw [c, d] at marks <;> first | rfl | cases marks
  · rcases rto with same' | ⟨e, new⟩
    · exact old.trans_eq (Eq.symm same')
    · have new : o.tcp.rto_ns.val = e.rto := new
      rw [new]; unfold TcpSpec.Estimator.rto TcpSpec.minRto TcpSpec.maxRto; omega

/-- **The timer of the sender.** The acknowledgment keeps it or releases it, and then the plan may arm a new one. -/
theorem fed_timer (W : Written src h pos (.Feedback p) rows tm step h' o kept) :
    ((kept = rows.tcp.active_timer ∧ step.superseded = none) ∨
      (kept = none ∧ step.superseded = rows.tcp.active_timer.map fun t => ⟨src.node, t.attempt, t.deadline_ns⟩)) ∧
    ((step.plan.timer = none ∧ o.tcp.active_timer = kept) ∨ ∃ e, step.plan.timer = some e ∧ kept = none ∧ o.tcp.active_timer = some e ∧
      reserved rows.gen = false ∧ o.tcp.highest_ack.val < o.tcp.next_sequence.val ∧ e.attempt = o.tcp.last_attempt ∧
      e.rto_ns = o.tcp.rto_ns ∧ e.deadline_ns.val = src.now.val + o.tcp.rto_ns.val) := by
  obtain ⟨_, _, _, _, keeps, cancels, _⟩ := W.rule
  refine ⟨by rw [keeps, cancels]; exact kept_or, ?_⟩
  have row := W.armedRow
  cases is : step.plan.timer with
  | none => rw [is] at row; exact .inl ⟨rfl, congrArg (·.active_timer) row⟩
  | some e =>
    have timer := W.timer
    rw [is, Option.map_some] at timer
    have can := (TcpProof.Host.installs_iff _ _ _).mp (by rw [← timer]; rfl)
    rw [TcpProof.Host.install_eq _ _ _ can] at timer
    have eq := Option.some.inj timer
    rw [is] at row
    refine .inr ⟨e, rfl, can.2.1, congrArg (·.active_timer) row, can.1, can.2.2, ?_, ?_, congrArg TcpHost.Timer.deadline eq⟩
    · exact UScalar.eq_of_val_eq (congrArg TcpHost.Timer.attempt eq)
    · exact UScalar.eq_of_val_eq (congrArg TcpHost.Timer.rto eq)

/-- A timer that the acknowledgment keeps still waits for data. -/
theorem fed_waits (W : Written src h pos (.Feedback p) rows tm step h' o kept) (some' : kept ≠ none) :
    o.tcp.highest_ack.val < o.tcp.next_sequence.val := by
  obtain ⟨_, _, _, _, keeps, _⟩ := W.rule
  by_contra over
  refine some' (keeps.trans ?_)
  unfold ackAction
  rw [ite_eq_left (show o.tcp.next_sequence ≤ o.tcp.highest_ack from Nat.le_of_not_lt over)]
  rfl

private theorem status_of (W : Written src h pos (.Feedback p) rows tm step h' o kept) :
    o.gen.next_emission.status = finalStatus rows.gen o.tcp ∧ o.gen.flow = rows.gen.flow ∧ o.gen.kind = .Tcp o.tcp ∧
      o.gen.next_emission.payload = rows.gen.next_emission.payload := by
  rw [W.generator]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem reserved_iff {g : image.FlowGeneratorState} : reserved g = true ↔ g.next_emission.status = .Scheduled := by
  unfold reserved; cases g.next_emission.status <;> simp [TcpProof.Admit.scheduled]

/-- **The counters of the sender** stay right, and so does its fixed part. -/
theorem fed_counted (pre : StepInputs src h pos (.Feedback p) rows tm) (W : Written src h pos (.Feedback p) rows tm step h' o kept)
    (counted : HostArm.Counted sel rows.gen) : HostArm.Counted sel o.gen ∧ HostArm.fixedOf o.gen = HostArm.fixedOf rows.gen := by
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp pre.kind).mp counted
  obtain ⟨status, flow, kind, _⟩ := status_of W
  obtain ⟨una, sent, _, control, mode, rto, _⟩ := fed_sends pre W T.valid
  have sound := W.rep.sound
  have low : o.tcp.highest_ack.val ≤ o.tcp.next_sequence.val := sound.una
  have within : o.tcp.next_sequence.val ≤ o.tcp.total_bytes.val := sound.nxt
  have flight := W.flight
  refine ⟨(TcpCounts.counted_tcp kind).mpr ⟨⟨within, UScalar.eq_of_val_eq ?_, by omega, rto T.rto, fun timer is => ?_,
    ⟨low, within, flight, by rw [W.mss]; exact T.valid.mss, by rw [W.mss]; exact control⟩⟩, fun over => ?_⟩, ?_⟩
  · rw [W.bytes, sent, T.sent]
  · obtain ⟨old, new⟩ := fed_timer W
    rcases new with ⟨_, same'⟩ | ⟨e, _, _, is', _, busy, _, rto', _⟩
    · have was : kept = some timer := same'.symm.trans is
      refine ⟨fed_waits W (by rw [was]; simp), ?_⟩
      rcases old with ⟨eq, _⟩ | ⟨none', _⟩
      · exact (T.timer timer (eq.symm.trans was)).2
      · rw [was] at none'; cases none'
    · obtain rfl := Option.some.inj (is'.symm.trans is)
      exact ⟨busy, by rw [rto']; exact rto T.rto⟩
  · have over : o.gen.next_emission.status = .Finished := over
    rw [status] at over
    unfold finalStatus at over
    split at over
    · rename_i held; rw [reserved_iff.mp held] at over; cases over
    · split at over
      · assumption
      · cases over
  · unfold HostArm.fixedOf
    simp only [pre.kind, kind, flow, mode, W.mss, W.total]

/-- **A sender that is done, or that has sent nothing, stays so**, and sends nothing. The size of an accepted flow is not 0. -/
theorem fed_quiet (pre : StepInputs src h pos (.Feedback p) rows tm) (W : Written src h pos (.Feedback p) rows tm step h' o kept)
    (counted : HostArm.Counted sel rows.gen) (idle : rows.tcp.next_sequence.val ≤ rows.tcp.highest_ack.val) :
    step.plan.packets.val = [] ∧ step.plan.timer = none ∧ (HostArm.Idle rows.gen → HostArm.Idle o.gen) ∧
      (0 < rows.tcp.total_bytes.val → HostArm.Unsent rows.gen → HostArm.Unsent o.gen) := by
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp pre.kind).mp counted
  obtain ⟨status, _, kind, _⟩ := status_of W
  obtain ⟨_, sent, _, _, _, _, quiet⟩ := fed_sends pre W T.valid
  obtain ⟨none', una⟩ := quiet idle
  rw [none'] at sent
  have sent : o.tcp.next_sequence.val = rows.tcp.next_sequence.val := sent
  refine ⟨List.length_eq_zero_iff.mp (by rw [W.length, none']; rfl), ?_, fun over => ?_, fun some' unsent => ⟨?_, fun u is => ?_⟩⟩
  · rcases (fed_timer W).2 with ⟨is, _⟩ | ⟨_, _, _, _, _, busy, _⟩
    · exact is
    · omega
  · have over' : rows.gen.next_emission.status = .Finished := over
    change o.gen.next_emission.status = .Finished
    rw [status]; unfold finalStatus
    rw [ite_eq_right (by rw [reserved_iff, over']; simp), ite_eq_left]
    change o.tcp.total_bytes.val ≤ o.tcp.highest_ack.val
    rw [W.total, una]; exact done over
  · rw [status]; unfold finalStatus
    rw [ite_eq_right (by rw [reserved_iff, unsent.1]; simp), ite_eq_right]
    change ¬ o.tcp.total_bytes.val ≤ o.tcp.highest_ack.val
    have := unsent.2 _ pre.kind
    have := T.flight
    rw [W.total, una]; omega
  · obtain rfl := image.FlowGeneratorKind.Tcp.inj (kind.symm.trans is)
    rw [sent]; exact unsent.2 _ pre.kind

/-- Each packet of the step is a segment of the flow. -/
theorem fed_each (pre : StepInputs src h pos (.Feedback p) rows tm) (W : Written src h pos (.Feedback p) rows tm step h' o kept)
    (valid : TcpProof.Host.Valid rows.tcp) (small : src.node.val < src.nodes.val) {q : image.PacketDescriptor} (mem : q ∈ step.plan.packets.val) :
    q.flow = src.flow ∧ (∃ d, q.kind = .TcpData d) ∧ q.ecn_marked = false ∧ TcpLedger.Inside rows.tcp.total_bytes q ∧
      q.id.val % src.nodes.val = src.node.val ∧ h.next_payload_seq.val ≤ q.id.val / src.nodes.val ∧
      q.id.val / src.nodes.val < h'.next_payload_seq.val := by
  obtain ⟨_, _, each, _⟩ := fed_sends pre W valid
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  have fits := (List.getElem?_eq_some_iff.mp at').1
  rw [W.length] at fits
  obtain ⟨r, here, carries⟩ := W.packet i _ (List.getElem?_eq_getElem fits)
  obtain rfl := Option.some.inj (at'.symm.trans here)
  obtain ⟨id, flow, plain, size, d, kind, first, _⟩ := carries
  obtain ⟨some', inside⟩ := each _ (List.getElem_mem fits)
  have used := W.advance
  have quotient : q.id.val / src.nodes.val = h.next_payload_seq.val + i := by
    rw [id, Nat.mul_comm, Nat.add_comm]; exact idOf_div small
  refine ⟨flow, ⟨d, kind⟩, plain, ⟨by omega, d, kind, by omega⟩, ?_, by omega, by omega⟩
  rw [id, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt small

/-- **The host issued the last attempt and the timer of the sender.** -/
theorem fed_issued (pre : StepInputs src h pos (.Feedback p) rows tm) (W : Written src h pos (.Feedback p) rows tm step h' o kept)
    (small : src.node.val < src.nodes.val) (counted : HostArm.Counted sel rows.gen)
    (old : HostArm.IdsIssued src.nodes.val h.next_payload_seq.val rows.gen) :
    HostArm.IdsIssued src.nodes.val h'.next_payload_seq.val o.gen := by
  obtain ⟨T, _⟩ := (TcpCounts.counted_tcp pre.kind).mp counted
  obtain ⟨status, _, kind, payload⟩ := status_of W
  obtain ⟨una, sent, _⟩ := fed_sends pre W T.valid
  have grows : h.next_payload_seq.val ≤ h'.next_payload_seq.val := by have := W.advance; omega
  obtain ⟨reserve, last, timer⟩ := old _ pre.kind
  have flightT := T.flight
  have flight := W.flight
  have final : o.gen.next_emission.status = .Scheduled ↔ rows.gen.next_emission.status = .Scheduled := by
    rw [status]; unfold finalStatus
    by_cases held : reserved rows.gen = true
    · rw [ite_eq_left held]
    · rw [ite_eq_right held]
      refine iff_of_false (by split <;> simp) fun is => held (reserved_iff.mpr is)
  -- The last attempt after the step.
  have now : rows.gen.next_emission.status ≠ .Scheduled → o.tcp.bytes_in_flight.val ≠ 0 →
      o.tcp.last_attempt.val / src.nodes.val < h'.next_payload_seq.val := by
    intro free some'
    rw [W.last]
    unfold lastAttempt
    cases top : step.plan.packets.val.getLast? with
    | some q => exact (fed_each pre W T.valid small (List.mem_of_getLast? top)).2.2.2.2.2.2
    | none =>
      have empty : o.ss = [] := List.length_eq_zero_iff.mp (by rw [← W.length, List.getLast?_eq_none_iff.mp top]; rfl)
      rw [empty] at sent
      have sent : o.tcp.next_sequence.val = rows.tcp.next_sequence.val := sent
      exact (last free (by omega)).trans_le grows
  intro t kind'
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (kind.symm.trans kind')
  refine ⟨fun is => ?_, fun ne some' => now (fun is => ne (final.mpr is)) some', fun e is => ?_⟩
  · rw [payload]; exact (reserve (final.mp is)).trans_le grows
  · obtain ⟨was, new⟩ := fed_timer W
    rcases new with ⟨_, same'⟩ | ⟨e1, _, _, is', free, busy, tag, _⟩
    · have was' : kept = some e := same'.symm.trans is
      rcases was with ⟨eq, _⟩ | ⟨none', _⟩
      · obtain ⟨ne, id'⟩ := timer e (eq.symm.trans was')
        exact ⟨fun is => ne (final.mp is), id'.trans_le grows⟩
      · rw [was'] at none'; cases none'
    · obtain rfl := Option.some.inj (is'.symm.trans is)
      have free : rows.gen.next_emission.status ≠ .Scheduled := fun is => by rw [reserved_iff.mpr is] at free; cases free
      exact ⟨fun is => free (final.mp is), by rw [tag]; exact now free (by omega)⟩

/-- **An acknowledgment that ends the flow** leaves nothing outstanding, and no timer. -/
theorem fed_done (W : Written src h pos (.Feedback p) rows tm step h' o kept) {hd : image.TcpAckHeader} (done : step.completed = some hd) :
    rows.tcp.highest_ack.val < rows.tcp.total_bytes.val ∧ o.tcp.next_sequence.val = rows.tcp.total_bytes.val ∧ o.tcp.active_timer = none := by
  obtain ⟨_, _, _, _, _, _, all⟩ := W.rule
  rw [done] at all
  unfold completion at all
  have sound := W.rep.sound
  have low : o.tcp.highest_ack.val ≤ o.tcp.next_sequence.val := sound.una
  have within : o.tcp.next_sequence.val ≤ o.tcp.total_bytes.val := sound.nxt
  split at all
  · rename_i before
    split at all
    · rename_i eq
      have eq := congrArg UScalar.val eq
      have total := congrArg UScalar.val W.total
      refine ⟨by rw [← total]; exact before, by omega, ?_⟩
      rcases (fed_timer W).2 with ⟨_, same'⟩ | ⟨_, _, _, _, _, busy, _⟩
      · by_contra some'
        have := fed_waits W (fun is => some' (same'.trans is))
        omega
      · omega
    · cases all
  · cases all

end

/-! ## Which replies the step reads -/

theorem reads_reply (live : Replies) (id : event.PayloadId) : readOption live id = SwitchArm.replyIn live id.val := by
  unfold readOption SwitchArm.replyIn
  congr 2

open private feedbackPlan sendPlan storedOut load_generator load_board plain_blocks completed_header remove_reply try_present status3 count_cast
  in OnSpec.Sack.feedback_spec from Proof.Dispatch.OnSpec.SackStep

/-- A host with other replies in flight, and with the sender rows `b` in place of `a`. -/
private structure Frames (h k : image.HostState) (a b : StepRows) : Prop where
  generators : k.generators = h.generators
  cursor : k.next_payload_seq = h.next_payload_seq
  sourced : k.sourced_packets = h.sourced_packets
  rows : b = { a with table := { a.table with live := b.table.live } }

/-- What two hosts have in common after a step that both take. -/
private def Alike (h k : image.HostState) : Prop :=
  k.generators = h.generators ∧ k.next_payload_seq = h.next_payload_seq ∧ k.sourced_packets = h.sourced_packets ∧
    HostArm.withoutOptions k.tcp_receivers = HostArm.withoutOptions h.tcp_receivers

private theorem Frames.write {h k : image.HostState} {a b : StepRows} (F : Frames h k a b) {pos : Usize} {o u : Output} {cursor sourced : U64}
    (gen : u.gen = o.gen) (board : u.board = o.board) :
    Alike (writeRows h pos a o cursor sourced) (writeRows k pos b u cursor sourced) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp only [writeRows, F.generators, gen]
  · rw [F.rows]; simp only [writeRows, HostArm.withoutOptions, board]

private theorem send_framed {src : scalar.tcp.Source} {h k h' : image.HostState} {pos : Usize} {a b : StepRows} (F : Frames h k a b) {o u : Output}
    (same : u = { o with live := u.live }) {out : alloc.vec.Vec sack.Segment} {cancel : Option scalar.SupersededTimer}
    {done : Option image.TcpAckHeader} {step : scalar.sack.Step} (run : sendPlan src h pos a o out cancel done = ok (.Ok step, h')) :
    ∃ k', sendPlan src k pos b u out cancel done = ok (.Ok step, k') ∧ Alike h' k' := by
  have gen : u.gen = o.gen := by rw [same]
  have tcp : u.tcp = o.tcp := by rw [same]
  have board : u.board = o.board := by rw [same]
  unfold sendPlan at run ⊢
  rw [F.cursor, F.sourced, gen, tcp]
  obtain ⟨⟨result, g, t, cursor⟩, call, run⟩ := TcpProof.stepped run
  rw [call]
  cases result with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok ps =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    obtain ⟨⟨result, g'⟩, arm, run⟩ := TcpProof.stepped run
    rw [arm]
    cases result with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok timer =>
      simp only [uncurry, bind_ok] at run ⊢
      obtain ⟨result, count, run⟩ := TcpProof.stepped run
      rw [count]
      cases result with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok sourced =>
        simp only [bind_ok, ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run ⊢
        obtain ⟨rfl, rfl⟩ := run
        exact ⟨_, ⟨rfl, rfl⟩, F.write (by rfl) (by exact board)⟩

private theorem feedback_framed {src : scalar.tcp.Source} {h k h' : image.HostState} {pos : Usize} {a b : StepRows} (F : Frames h k a b)
    {hd : image.TcpAckHeader} {ack : sack.SackAck} {live live' : Replies} {step : scalar.sack.Step}
    (run : feedbackPlan src h pos a hd ack live = ok (.Ok step, h')) :
    ∃ k', feedbackPlan src k pos b hd ack live' = ok (.Ok step, k') ∧ Alike h' k' := by
  have gen : b.gen = a.gen := by rw [F.rows]
  have tcp : b.tcp = a.tcp := by rw [F.rows]
  have board : b.board = a.board := by rw [F.rows]
  unfold feedbackPlan at run ⊢
  rw [gen, tcp, board]
  obtain ⟨⟨result, mid⟩, add, run⟩ := TcpProof.stepped run
  rw [add]
  cases result with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run ⊢
    obtain ⟨⟨action, g, b', out⟩, call, run⟩ := TcpProof.stepped run
    rw [call]
    simp only [uncurry, bind_ok] at run ⊢
    obtain ⟨keep, flag, run⟩ := TcpProof.stepped run
    rw [flag]
    simp only [bind_ok] at run ⊢
    obtain ⟨⟨next, cancel⟩, split', run⟩ := TcpProof.stepped run
    rw [split']
    simp only [uncurry, bind_ok] at run ⊢
    exact send_framed F rfl run

/-- **The step reads of the replies in flight only the one of its packet.** Two hosts with the same senders, the same cursors and the same reply
    for `p` take the same step, and differ after it only in their replies. -/
theorem fed_framed {src : scalar.tcp.Source} {h k h' : image.HostState} {pos : Usize} {p : image.PacketDescriptor} {rows : StepRows}
    {tm : Option Nat} {step : scalar.sack.Step} {live : Replies} (pre : StepInputs src h pos (.Feedback p) rows tm)
    (generators : k.generators = h.generators) (cursor : k.next_payload_seq = h.next_payload_seq) (sourced : k.sourced_packets = h.sourced_packets)
    (table : k.tcp_receivers = .WithSack { rows.table with live := live }) (reply : readOption live p.id = readOption rows.table.live p.id)
    (run : scalar.sack.step src h pos (.Feedback p) = ok (.Ok step, h')) :
    ∃ k', scalar.sack.step src k pos (.Feedback p) = ok (.Ok step, k') ∧ k'.generators = h'.generators ∧
      k'.next_payload_seq = h'.next_payload_seq ∧ k'.sourced_packets = h'.sourced_packets ∧
      HostArm.withoutOptions k'.tcp_receivers = HostArm.withoutOptions h'.tcp_receivers := by
  let b : StepRows := { rows with table := { rows.table with live := live } }
  have pre' : StepInputs src k pos (.Feedback p) b tm :=
    { pre with position := by rw [generators]; exact pre.position
               mode := table
               entries := pre.entries }
  have F : Frames h k rows b := ⟨generators, cursor, sourced, rfl⟩
  have casesOf : (∃ h, p.kind = .TcpAck h) ∨ ∃ h, p.kind = .TcpSackAck h := pre.branch.2
  rcases casesOf with ⟨hd, kind⟩ | ⟨hd, kind⟩
  · let ack : sack.SackAck := ⟨hd.acknowledgment, hd.echoed_sent_time_ns, p.ecn_marked, emptyBlocks⟩
    have one (z rows tm) (pre : StepInputs src z pos (.Feedback p) rows tm) :
        scalar.sack.step src z pos (.Feedback p) = feedbackPlan src z pos rows hd ack rows.table.live := by
      simp only [scalar.sack.step, load_generator pre, bind_ok, uncurry, pre.kind, pre.mode,
        image.TcpReceivers.sack_mut, alloc.collections.btree.map.BTreeMap.get_mut, load_board pre,
        kind, plain_blocks, completed_header,
        TcpProof.Admit.scheduled_eq, status3, scalar.tcp.store, lift]
      rfl
    rw [one h rows tm pre] at run
    rw [one k b tm pre']
    exact feedback_framed F run
  · cases found : readOption rows.table.live p.id with
    | none =>
      simp [scalar.sack.step, load_generator pre, pre.kind, pre.mode,
        image.TcpReceivers.sack_mut, alloc.collections.btree.map.BTreeMap.get_mut, load_board pre,
        kind, remove_reply, found, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some row =>
      let header : image.TcpAckHeader := ⟨hd.acknowledgment, row.acknowledged_bytes, hd.echoed_sent_time_ns⟩
      let ack : sack.SackAck := ⟨hd.acknowledgment, hd.echoed_sent_time_ns, p.ecn_marked,
        ⟨UScalar.cast .Usize hd.block_count, row.ranges⟩⟩
      have one (z rows tm) (pre : StepInputs src z pos (.Feedback p) rows tm) (found : readOption rows.table.live p.id = some row) :
          scalar.sack.step src z pos (.Feedback p) = feedbackPlan src z pos rows header ack (consume rows.table.live p.id) := by
        simp only [scalar.sack.step, load_generator pre, bind_ok, uncurry, pre.kind, pre.mode,
          image.TcpReceivers.sack_mut, alloc.collections.btree.map.BTreeMap.get_mut, load_board pre,
          kind, remove_reply, found, core.option.Option.ok_or, try_present, lift, completed_header,
          TcpProof.Admit.scheduled_eq, status3, scalar.tcp.store]
        rfl
      rw [one h rows tm pre found] at run
      rw [one k b tm pre' (reply.trans found)]
      exact feedback_framed F run

/-- Only the reply of the packet leaves. -/
theorem consumed (live : Replies) (id : event.PayloadId) (q : Nat) (other : q ≠ id.val) :
    SwitchArm.replyIn (consume live id) q = SwitchArm.replyIn live q := by
  unfold SwitchArm.replyIn consume
  rw [List.find?_filter]
  congr 2
  funext row
  by_cases hit : row.1.val = q
  · have ne : (row.1 == id) = false := beq_eq_false_iff_ne.mpr fun eq => other (by rw [← hit, eq])
    simp [hit, ne]
  · simp [hit]

/-- **The step consumes at most the reply of its packet.** -/
theorem fed_live {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {p : image.PacketDescriptor} {rows : StepRows}
    {tm : Option Nat} {step : scalar.sack.Step} {o : Output} {kept : Option image.TcpTimerState}
    (W : Written src h pos (.Feedback p) rows tm step h' o kept) (q : Nat) (other : q ≠ p.id.val) :
    SwitchArm.replyIn o.live q = SwitchArm.replyIn rows.table.live q := by
  obtain ⟨_, _, read, _⟩ := W.rule
  rcases read with ⟨_, live, _⟩ | ⟨_, _, _, _, live, _⟩
  · rw [live]
  · rw [live]; exact consumed _ _ _ other

end DispatchProof.TcpTimeout
