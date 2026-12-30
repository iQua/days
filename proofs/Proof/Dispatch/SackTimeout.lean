import Proof.Dispatch.TcpPlan
import Proof.Dispatch.TcpIssued
import Proof.Dispatch.OnSpec.SackStep
import Proof.Dispatch.OnSpec.SackExpired

/-! # The timeout of a sender with a SACK row

`scalar.sack.step` takes the expiry of a sender with a scoreboard. This file reads the call once: the sender at the position, the one segment
that it sends again, its timer, and the host after the call. It needs no premise about the scoreboard. That the step is the timeout of the SACK
specification is `Sack.step_spec` (`OnSpec/SackStep.lean`). -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick TcpSend
open HostArm (Kept)

/-! ## The sender -/

/-- What `sack::on_timeout` does to the sender `s`: a longer timeout, another controller of the same kind, and one segment from the oldest byte
    that is not acknowledged. -/
structure Lapses (s s' : image.TcpGenerator) (z : sack.Segment) : Prop where
  kept : s' = { s with
    rto_ns := s'.rto_ns, control := s'.control, bytes_in_flight := s'.bytes_in_flight, duplicate_acks := s'.duplicate_acks
    recovery_high_sequence := s'.recovery_high_sequence }
  flight : s'.bytes_in_flight.val = s.next_sequence.val - s.highest_ack.val
  rto : s'.rto_ns.val = TcpSpec.backoff s.rto_ns.val
  control : (TcpProof.controlOf s'.control).Valid s.mss_bytes.val s.next_sequence.val
  mode : TcpProof.mode s'.control = TcpProof.mode s.control
  start : z.start = s.highest_ack
  size : z.size.val = min s.mss_bytes.val (s.next_sequence.val - s.highest_ack.val)
  again : z.again = true

/-- A difference that is a number. -/
private theorem taken {a b c : U64} (run : a - b = ok c) : a.val = c.val + b.val := by
  have h := UScalar.sub_equiv a b
  rw [run] at h
  exact h.2.1

open SackProof in
theorem lapses {s s' : image.TcpGenerator} {b b' : sack.SackSender} {z : sack.Segment}
    (valid : (TcpProof.controlOf s.control).Valid s.mss_bytes.val s.next_sequence.val)
    (run : sack.on_timeout s b = ok (z, s', b')) : Lapses s s' z := by
  unfold sack.on_timeout at run
  obtain ⟨m, _, run⟩ := bound run
  obtain ⟨o, _, run⟩ := bound run
  obtain ⟨flight, sub, run⟩ := bound run
  obtain ⟨th, _, run⟩ := bound run
  obtain ⟨c, expire, run⟩ := bound run
  obtain ⟨q, _, run⟩ := bound run
  obtain ⟨⟨z1, b1⟩, resend, run⟩ := bound run
  obtain ⟨i, sum, run⟩ := bound run
  obtain ⟨rto, least, run⟩ := bound run
  obtain ⟨s1, settle, run⟩ := bound run
  cases same run
  cases same sum
  cases same least
  have outstanding := taken sub
  have ready : Ready (SackProof.controlOf s.control) := by rw [← Controller.same_of, Controller.ready_of]; exact valid.1
  obtain ⟨c', expire', eq, ready'⟩ := expire_spec s.control flight s.next_sequence th ready
  cases same (expire.symm.trans expire')
  obtain ⟨-, recover, smss⟩ := SackSpec.Sender.timeout_control (SackProof.controlOf s.control) flight.val s.next_sequence.val (choice th)
  have kind : TcpProof.mode c = TcpProof.mode s.control := by
    revert eq
    cases c <;> cases s.control <;> intro eq <;> first | rfl | cases eq
  rw [← eq] at recover smss
  have control : (TcpProof.controlOf c).Valid s.mss_bytes.val s.next_sequence.val := by
    refine ⟨by rw [← Controller.ready_of, Controller.same_of]; exact ready', ?_, ?_⟩
    · have old := valid.2.1
      rw [← old]
      cases c <;> cases h : s.control <;> rw [h] at smss <;> exact smss
    · refine Nat.le_of_eq ?_
      cases c <;> exact recover
  unfold sack.settle at settle
  obtain ⟨f, left, settle⟩ := bound settle
  obtain ⟨d, _, settle⟩ := bound settle
  obtain ⟨r, _, settle⟩ := bound settle
  cases same settle
  have left := taken left
  unfold sack.SackSender.resend at resend
  obtain ⟨i, room, resend⟩ := bound resend
  obtain ⟨n, least, resend⟩ := bound resend
  obtain ⟨_, _, resend⟩ := bound resend
  obtain ⟨_, _, resend⟩ := bound resend
  cases same resend
  cases same least
  have room := taken room
  refine ⟨rfl, ?_, ?_, control, kind, rfl, ?_, rfl⟩
  · simp only at left ⊢; omega
  · have x : tcp.MAX_RTO_NS.val = 60000000000 := by simp only [tcp.MAX_RTO_NS]; rfl
    dsimp only
    rw [core.cmp.impls.OrdU64.min_val, sat_add_val, x]
    simp only [TcpSpec.backoff, TcpSpec.sat, word_val, maxRto_val]; omega
  · dsimp only
    rw [core.cmp.impls.OrdU64.min_val]
    simp only at room
    omega

/-- `tcp::arm` leaves the sender alone, or it starts the timer of the last attempt for the data in flight. -/
theorem arms {src : scalar.tcp.Source} {m s' : image.TcpGenerator} {r : Bool} {o : Option image.TcpTimerState}
    (run : scalar.tcp.arm src m r = ok (.Ok o, s')) :
    s' = m ∧ o = none ∨ r = false ∧ m.bytes_in_flight.val ≠ 0 ∧ ∃ e gen, o = some e ∧ e.attempt = m.last_attempt ∧ e.rto_ns = m.rto_ns ∧
      s' = { m with timer_generation := gen, active_timer := some e } := by
  unfold scalar.tcp.arm at run
  split at run
  · cases same run; exact .inl ⟨rfl, rfl⟩
  · rename_i off
    dsimp only at run
    split at run
    · cases same run; exact .inl ⟨rfl, rfl⟩
    · split at run
      · cases same run; exact .inl ⟨rfl, rfl⟩
      · rename_i some'
        obtain ⟨n, _, run⟩ := bound run
        cases n with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
        | Ok gen =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        obtain ⟨c, _, run⟩ := bound run
        cases c with
        | none =>
          simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
        | some time =>
        simp only [core.option.Option.ok_or, bind_ok] at run
        cases same run
        exact .inr ⟨by simpa using off, fun none' => some' (UScalar.eq_of_val_eq none'), _, gen, rfl, rfl, rfl, rfl⟩

/-- **The step of a due timer, read once.** `p` is the segment that is sent again, and `g'` the sender after it. -/
structure Lapsed (src : scalar.tcp.Source) (h h' : image.HostState) (pos : Usize) (step : scalar.sack.Step) (g g' : image.FlowGeneratorState)
    (s m s' : image.TcpGenerator) (z : sack.Segment) (p : image.PacketDescriptor) : Prop where
  sender : h.generators.val[pos.val]? = some g
  kind : g.kind = .Tcp s
  lapses : Lapses { s with active_timer := none } m z
  one : step.plan.packets.val = [p]
  carries : OnSpec.Sack.Carries src (src.node.val + src.nodes.val * h.next_payload_seq.val) (SackProof.segmentOf z) p
  used : h'.next_payload_seq.val = h.next_payload_seq.val + 1
  arms : s' = { m with last_attempt := p.id } ∧ step.plan.timer = none ∨
    g.next_emission.status ≠ .Scheduled ∧ m.bytes_in_flight.val ≠ 0 ∧ ∃ e gen, step.plan.timer = some e ∧ e.attempt = p.id ∧ e.rto_ns = m.rto_ns ∧
      s' = { m with last_attempt := p.id, timer_generation := gen, active_timer := some e }
  kind' : g'.kind = .Tcp s'
  bytes : g'.bytes_emitted = g.bytes_emitted
  flow : g'.flow = g.flow
  status : g.next_emission.status = .Scheduled ∧ g'.next_emission = g.next_emission ∨
    g.next_emission.status ≠ .Scheduled ∧ g'.next_emission.status = if s'.highest_ack ≥ s'.total_bytes then .Finished else .Blocked
  frame : ∃ table senders gens cursor sourced, h.tcp_receivers = .WithSack table ∧ gens.val = h.generators.val.set pos.val g' ∧
    h' = { h with generators := gens, tcp_receivers := .WithSack { table with senders := senders }, next_payload_seq := cursor, sourced_packets := sourced }
  /-- The step reads neither the queue of the host nor the options of its packets. -/
  erased : scalar.sack.step src (HostArm.erase h) pos .Expiry = ok (.Ok step, HostArm.erase h')

theorem lapsed {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {step : scalar.sack.Step}
    (valid : ∀ g s, h.generators.val[pos.val]? = some g → g.kind = .Tcp s →
      (TcpProof.controlOf s.control).Valid s.mss_bytes.val s.next_sequence.val)
    (run : scalar.sack.step src h pos .Expiry = ok (.Ok step, h')) : ∃ g g' s m s' z p, Lapsed src h h' pos step g g' s m s' z p := by
  unfold scalar.sack.step at run
  obtain ⟨⟨g, put⟩, read, run⟩ := bound run
  have lt : pos.val < h.generators.val.length := by
    by_contra off
    simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      List.getElem?_eq_none (Nat.le_of_not_lt off)] at read
  have read' := StoreProof.vindex_mut h.generators pos lt
  obtain ⟨at', rfl⟩ := Prod.mk.inj (same (read.symm.trans read'))
  have sender : h.generators.val[pos.val]? = some g := by rw [at']; exact List.getElem?_eq_getElem lt
  cases kind : g.kind with
  | Tcp s =>
    simp only [uncurry, kind] at run
    cases rows : h.tcp_receivers with
    | Plain => rw [rows] at run; simp [image.TcpReceivers.sack_mut] at run
    | WithSack host =>
    rw [rows] at run
    simp only [image.TcpReceivers.sack_mut, bind_ok] at run
    obtain ⟨⟨o, back⟩, lend, run⟩ := bound run
    cases o with
    | none => simp at run
    | some board =>
    obtain ⟨⟨z, m, board'⟩, expire, run⟩ := bound run
    obtain ⟨out, push, run⟩ := bound run
    dsimp only at run
    obtain ⟨⟨r, g1, t1, next⟩, attempts, run⟩ := bound run
    simp only [uncurry] at run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    | Ok ps =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    rw [TcpProof.Admit.scheduled_eq, bind_ok] at run
    obtain ⟨⟨r, t2⟩, arm, run⟩ := bound run
    simp only [uncurry] at run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    | Ok timer =>
    simp only [bind_ok] at run
    obtain ⟨⟨next', gs, t3, board3⟩, close, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨g2, store, run⟩ := bound run
    obtain ⟨len, count, run⟩ := bound run
    obtain ⟨r, sum, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    | Ok sourced =>
    simp only [bind_ok] at run
    cases same run
    have L := lapses (s := { s with active_timer := none }) (valid g s sender kind) expire
    have filled : out.val = [z] := by simpa [alloc.vec.Vec.new] using CollectiveProof.push_inv _ _ _ push
    have A := OnSpec.Sack.attempts_spec attempts
    simp only [alloc.vec.Vec.deref, filled] at A
    obtain ⟨p, one⟩ := List.length_eq_one_iff.mp A.length
    obtain ⟨p', first, carries⟩ := A.packet 0 _ rfl
    rw [one] at first
    obtain rfl := Option.some.inj first
    have last : t1 = { m with last_attempt := p.id } := by rw [A.transport, one]; rfl
    have again : (SackProof.segmentOf z).again = true := L.again
    have bytes : g1.bytes_emitted = g.bytes_emitted := UScalar.eq_of_val_eq (by
      rw [A.bytes]; simp [OnSpec.Sack.freshBytes, again])
    have gen : g1.next_emission = g.next_emission ∧ g1.flow = g.flow := by rw [A.generator]; exact ⟨rfl, rfl⟩
    unfold scalar.tcp.store at store
    have stored := same store
    have now : g2.kind = .Tcp t3 ∧ g2.bytes_emitted = g1.bytes_emitted ∧ g2.flow = g1.flow ∧ g2.next_emission = { g1.next_emission with status := gs } := by
      rw [← stored]; exact ⟨rfl, rfl, rfl, rfl⟩
    have closed : next' = next ∧ t3 = t2 ∧ board3 = board' ∧ (TcpProof.Admit.scheduled g1.next_emission.status = true ∧ gs = g1.next_emission.status ∨
        TcpProof.Admit.scheduled g1.next_emission.status = false ∧ gs = if t2.highest_ack ≥ t2.total_bytes then .Finished else .Blocked) := by
      split at close
      · rename_i on; cases same close; exact ⟨rfl, rfl, rfl, .inl ⟨on, rfl⟩⟩
      · rename_i off
        obtain ⟨st, pick, close⟩ := bound close
        cases same close
        refine ⟨rfl, rfl, rfl, .inr ⟨by simpa using off, ?_⟩⟩
        by_cases c : t2.highest_ack ≥ t2.total_bytes
        · rw [ite_eq_left c] at pick ⊢; exact (same pick).symm
        · rw [ite_eq_right c] at pick ⊢; exact (same pick).symm
    obtain ⟨rfl, rfl, rfl, ended⟩ := closed
    have scheduled : ∀ st : image.GeneratorStatus, TcpProof.Admit.scheduled st = true ↔ st = .Scheduled := by intro st; cases st <;> simp [TcpProof.Admit.scheduled]
    refine ⟨g, g2, s, m, t3, z, p, ⟨sender, kind, L, one, by simpa using carries, by simpa using A.advance, ?_, now.1, now.2.1.trans bytes, now.2.2.1.trans gen.2, ?_,
      ⟨host, _, _, _, _, rows, alloc.vec.Vec.set_val_eq .., rfl⟩, ?_⟩⟩
    · have := arms arm
      rw [gen.1, last] at this
      rcases this with ⟨eq, none'⟩ | ⟨off, some', e, tag, eqT, id', rto, eq⟩
      · exact .inl ⟨eq, none'⟩
      · exact .inr ⟨(fun is => by rw [(scheduled _).mpr is] at off; cases off), some', e, tag, eqT, id', rto, eq⟩
    · rw [now.2.2.2]
      rw [gen.1] at ended ⊢
      rcases ended with ⟨on, eq⟩ | ⟨off, eq⟩
      · exact .inl ⟨(scheduled _).mp on, by rw [eq]⟩
      · exact .inr ⟨(fun is => by rw [(scheduled _).mpr is] at off; cases off), eq⟩
    · have rows' : (HostArm.erase h).tcp_receivers = .WithSack { host with live := ⟨[]⟩ } := by simp only [HostArm.erase, rows]; rfl
      have readE : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.FlowGeneratorState) (HostArm.erase h).generators pos = _ := read
      unfold scalar.sack.step
      rw [readE, bind_ok]
      simp only [uncurry, kind, rows', image.TcpReceivers.sack_mut, bind_ok]
      rw [lend, bind_ok]
      simp only [uncurry, expire, push, bind_ok]
      rw [show (HostArm.erase h).next_payload_seq = h.next_payload_seq from rfl, attempts, bind_ok]
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [TcpProof.Admit.scheduled_eq, bind_ok, arm, bind_ok]
      simp only [uncurry, bind_ok]
      rw [close, bind_ok]
      simp only [uncurry, scalar.tcp.store, bind_ok, count]
      rw [show (HostArm.erase h).sourced_packets = h.sourced_packets from rfl, sum, bind_ok, ← stored]
      simp only [bind_ok]
      rfl
  | _ => simp only [uncurry, kind] at run; simp at run

/-! ## What the step keeps -/

section
variable {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {step : scalar.sack.Step} {g g' : image.FlowGeneratorState}
  {s m s' : image.TcpGenerator} {z : sack.Segment} {p : image.PacketDescriptor} {sel : Option roce_selective.HostSelectiveRoceState}

/-- The counters of the sender and its status. `armed` says that its timer ran, so it has data in flight. -/
theorem Lapsed.counted (L : Lapsed src h h' pos step g g' s m s' z p) (counted : HostArm.Counted sel g) :
    HostArm.Counted sel g' ∧ HostArm.fixedOf g' = HostArm.fixedOf g := by
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp L.kind).mp counted
  have M := L.lapses
  have next : m.next_sequence = s.next_sequence := by rw [M.kept]
  have acked : m.highest_ack = s.highest_ack := by rw [M.kept]
  have total : m.total_bytes = s.total_bytes := by rw [M.kept]
  have mss : m.mss_bytes = s.mss_bytes := by rw [M.kept]
  have idle : m.active_timer = none := by rw [M.kept]
  have flight : m.bytes_in_flight.val = s.next_sequence.val - s.highest_ack.val := M.flight
  have rto : 0 < m.rto_ns.val := by
    have := T.rto
    rw [M.rto]; unfold TcpSpec.backoff TcpSpec.maxRto; dsimp only; omega
  have control : (TcpProof.controlOf m.control).Valid s.mss_bytes.val s.next_sequence.val := M.control
  have low := T.flight
  have valid := T.valid
  -- Both ways of `arm` keep the counters.
  obtain ⟨a, b, c, d, e, f, k, o⟩ : s'.next_sequence = m.next_sequence ∧ s'.highest_ack = m.highest_ack ∧ s'.total_bytes = m.total_bytes ∧
      s'.mss_bytes = m.mss_bytes ∧ s'.bytes_in_flight = m.bytes_in_flight ∧ s'.rto_ns = m.rto_ns ∧ s'.control = m.control ∧
      ∀ e, s'.active_timer = some e → m.bytes_in_flight.val ≠ 0 ∧ e.rto_ns = m.rto_ns := by
    rcases L.arms with ⟨rfl, _⟩ | ⟨_, some', e, gen, _, _, same', rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun e is => by dsimp only at is; rw [idle] at is; cases is⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun e' is => by cases is; exact ⟨some', same'⟩⟩
  rw [next] at a; rw [acked] at b; rw [total] at c; rw [mss] at d
  refine ⟨(TcpCounts.counted_tcp L.kind').mpr ⟨⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, fun over => ?_⟩, ?_⟩
  · rw [a, c]; exact T.within
  · rw [a, L.bytes]; exact T.sent
  · rw [a, b, e, flight]; omega
  · rw [f]; exact rto
  · intro timer is
    obtain ⟨some', same'⟩ := o timer is
    rw [a, b, same']; exact ⟨by omega, rto⟩
  · rw [a, b]; exact valid.ack
  · rw [a, c]; exact valid.sent
  · rw [a, b, e]; exact flight
  · rw [d]; exact valid.mss
  · rw [k, a, d]; exact control
  · have over : g'.next_emission.status = .Finished := over
    rcases L.status with ⟨is, same'⟩ | ⟨_, is⟩
    · rw [same', is] at over; cases over
    · rw [is] at over
      split at over
      · assumption
      · cases over
  · unfold HostArm.fixedOf
    simp only [L.kind, L.kind', L.flow, c, d, k, M.mode]

/-- The timer ran, so the first packet of the sender has left, and the host issued the id of the segment. -/
theorem Lapsed.issued {next : Nat} (L : Lapsed src h h' pos step g g' s m s' z p) (small : src.node.val < src.nodes.val)
    (armed : ∃ e, s.active_timer = some e) (now : h.next_payload_seq.val < next)
    (old : HostArm.IdsIssued src.nodes.val h.next_payload_seq.val g) : HostArm.IdsIssued src.nodes.val next g' := by
  obtain ⟨e, armed⟩ := armed
  have over := ((old s L.kind).2.2 e armed).1
  have id' : p.id.val / src.nodes.val = h.next_payload_seq.val := by
    rw [L.carries.1, Nat.mul_comm, Nat.add_comm]
    exact idOf_div small
  have status : g'.next_emission.status ≠ .Scheduled := by
    rcases L.status with ⟨is, _⟩ | ⟨_, is⟩
    · exact absurd is over
    · rw [is]; split <;> simp
  intro t kind
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (L.kind'.symm.trans kind)
  have last : s'.last_attempt = p.id := by rcases L.arms with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> rfl
  refine ⟨fun is => absurd is status, fun _ _ => by rw [last, id']; exact now, fun e' is => ⟨status, ?_⟩⟩
  rcases L.arms with ⟨rfl, _⟩ | ⟨_, _, e1, _, _, tag, _, rfl⟩
  · dsimp only at is; rw [L.lapses.kept] at is; cases is
  · cases is; rw [tag, id']; exact now

/-- The segment starts at the oldest byte that is not acknowledged, and it is not empty. -/
theorem Lapsed.inside (L : Lapsed src h h' pos step g g' s m s' z p) (valid : TcpProof.Host.Valid s) (busy : s.highest_ack.val < s.next_sequence.val) :
    TcpLedger.Inside s.total_bytes p := by
  obtain ⟨_, _, _, size, d, kind, first, _⟩ := L.carries
  have start : z.start = s.highest_ack := L.lapses.start
  have long : z.size.val = min s.mss_bytes.val (s.next_sequence.val - s.highest_ack.val) := L.lapses.size
  have size : p.size_bytes.val = z.size.val := size
  have first : d.sequence.val = z.start.val := first
  have mss := valid.mss
  have sent := valid.sent
  refine ⟨by omega, d, kind, ?_⟩
  rw [first, start]; omega

end

/-! ## The call on the state of the run -/

/-- `source_position` finds the sender in the index of its host and changes nothing. -/
theorem position_viewed {x w : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {o : Option Usize} {t : scalar.HostTables}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.TransitionState.source_position x node flow = ok (.Ok o, w)) :
    w = x ∧ ∀ position, o = some position → Finds t node.state_slot.val flow position := by
  unfold scalar.TransitionState.source_position at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => simp at run
  | some p =>
  obtain ⟨h, i⟩ := p
  obtain ⟨-, indexAt, back, -⟩ := table_entry table read
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨o1, index'⟩, first, run⟩ := bound run
  have still : index' = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  subst still
  cases same run
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  rw [at'] at indexAt
  refine ⟨?_, fun position is => ⟨i, indexAt, is ▸ first⟩⟩
  change { x with hosts := entry (some (h, i)) } = x
  rw [back]

/-- **`sack_step` runs `step` on the host of the sender**, at the position that the index of the host gives. -/
theorem stepped {x w : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {now : U64} {input : scalar.sack.Input} {step : scalar.sack.Step}
    {t : scalar.HostTables} {h : image.HostState} (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (hostAt : t.states.val[node.state_slot.val]? = some h)
    (run : scalar.sack.TransitionState.sack_step x node flow now input = ok (.Ok step, w)) :
    ∃ position h' nodes, nodes.val = x.image.nodes.val.length ∧ Finds t node.state_slot.val flow position ∧
      scalar.sack.step { node := node.id, nodes := nodes, flow := flow, now := now } h position input = ok (.Ok step, h') ∧
      Rehosted x w t node.state_slot.val h' := by
  unfold scalar.sack.TransitionState.sack_step at run
  dsimp only at run
  obtain ⟨nodes, count, run⟩ := bound run
  obtain ⟨⟨r, x1⟩, place, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
  | Ok o =>
  obtain ⟨still, finds⟩ := position_viewed whole table place
  rw [still] at run
  obtain ⟨cf, branch, run⟩ := bound run
  cases same branch
  obtain ⟨r, named, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  cases o with
  | none =>
    cases same named; cases same branch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
  | some position =>
  cases same named
  cases same branch
  obtain ⟨⟨r, back⟩, borrow, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok h0 =>
  obtain ⟨at0, put⟩ := host_viewed whole table borrow
  obtain rfl := Option.some.inj (at0.symm.trans hostAt)
  simp only [uncurry] at run
  obtain ⟨⟨r, h'⟩, step', run⟩ := bound run
  cases same run
  refine ⟨position, h', nodes, ?_, finds position rfl, step', put h'⟩
  simp only [lift] at count
  cases same count
  simp

/-- `expired` finds a sender whose timer is due and that has a scoreboard. -/
theorem found {h : image.HostState} {a : event.Event} {flow : event.FlowId} (run : scalar.sack.expired h a = ok (some flow)) :
    ∃ table, ∃ g ∈ h.generators.val, ∃ b, h.tcp_receivers = .WithSack table ∧ g.flow = flow ∧ TcpProof.Host.fires a g = true ∧
      (flow, b) ∈ table.senders.entries := by
  have eq := OnSpec.Sack.expired_spec run
  unfold OnSpec.Sack.expiryOf at eq
  cases rows : h.tcp_receivers with
  | Plain => rw [rows] at eq; cases eq
  | WithSack table =>
    rw [rows] at eq
    obtain ⟨g, first, rfl⟩ := Option.map_eq_some_iff.mp eq.symm
    have hit := List.find?_some first
    simp only [OnSpec.Sack.expiryMatch, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hit
    obtain ⟨due, ⟨f, b⟩, inside, same'⟩ := hit
    exact ⟨table, g, List.mem_of_find?_eq_some first, b, rfl, rfl, due, by rw [← same']; exact inside⟩

/-- The search reads neither the queue of the host nor the options of its packets. -/
theorem expired_erase {h : image.HostState} {a : event.Event} {o : Option event.FlowId} (run : scalar.sack.expired h a = ok o) :
    scalar.sack.expired (HostArm.erase h) a = ok o := by
  rw [OnSpec.Sack.expired_spec run, OnSpec.Sack.expired_total]
  unfold OnSpec.Sack.expiryOf
  cases rows : h.tcp_receivers <;> simp only [HostArm.erase, rows, HostArm.withoutOptions]

/-- A timer that is due is armed. -/
theorem armed_of {a : event.Event} {g : image.FlowGeneratorState} {s : image.TcpGenerator} (kind : g.kind = .Tcp s)
    (due : TcpProof.Host.fires a g = true) : ∃ e, s.active_timer = some e ∧ e.deadline_ns = a.key.time_ns := by
  unfold TcpProof.Host.fires at due
  rw [kind] at due
  cases armed : s.active_timer with
  | none => simp [armed] at due
  | some e =>
    simp only [armed, Option.any_some, TcpProof.Host.match_eq] at due
    exact ⟨e, rfl, due.2⟩

/-- **The timeout of a sender with a SACK row, on the state of the run.** The step runs at the place of the sender whose timer is due. -/
theorem SackDue.lapsed {x w : Rust} {node : image.NodeDescriptor} {a : event.Event} {t : scalar.HostTables} {h : image.HostState}
    {flow : event.FlowId} {plan : scalar.TcpSendPlan} (D : SackDue x w node a h flow plan) (whole : x.local_node = none)
    (table : tableOf x.hosts = some t) (hostAt : t.states.val[node.state_slot.val]? = some h)
    (single : ∀ (position q : Usize) g k, h.generators.val[position.val]? = some g →
      Finds t node.state_slot.val g.flow q → h.generators.val[q.val]? = some k → q = position)
    (good : ∀ g ∈ h.generators.val, TcpProof.Host.Good g) :
    ∃ position h' nodes step g g' s m s' z p, step.plan = plan ∧ nodes.val = x.image.nodes.val.length ∧
      Lapsed { node := node.id, nodes := nodes, flow := flow, now := a.key.time_ns } h h' position step g g' s m s' z p ∧
      g.flow = flow ∧ TcpProof.Host.fires a g = true ∧ Finds t node.state_slot.val flow position ∧ Rehosted x w t node.state_slot.val h' := by
  obtain ⟨step, run, rfl⟩ := D.steps
  obtain ⟨position, h', nodes, count, finds, one, put⟩ := stepped whole table hostAt run
  obtain ⟨g, g', s, m, s', z, p, L⟩ := TcpTimeout.lapsed (fun g s at' kind => (good g (List.mem_of_getElem? at') s kind).control) one
  obtain ⟨_, g0, inside, _, _, same', due, _⟩ := TcpTimeout.found D.found
  obtain ⟨j, fits, at'⟩ := List.getElem_of_mem inside
  have small : j ≤ Usize.max := by have := h.generators.property; omega
  have : position = Usize.ofNatCore j (by scalar_tac) := single (Usize.ofNatCore j (by scalar_tac)) position g0 g (by rw [Usize.ofNatCore_val_eq, List.getElem?_eq_getElem fits, at']) (same' ▸ finds) L.sender
  subst this
  have sender := L.sender
  simp only [Usize.ofNatCore_val_eq, List.getElem?_eq_getElem fits, at', Option.some.injEq] at sender
  subst sender
  exact ⟨_, h', nodes, step, g0, g', s, m, s', z, p, rfl, count, L, same', due, finds, put⟩

/-! ## The timeout as a function of the host's row -/

/-- **The timeout of a sender with a SACK row, on the host's row.** Every line is one call of a shipped function. `next` is the state of the
    host after the step. -/
structure Repairs (k : Kept) (node : event.NodeId) (a : event.Event) (flow : event.FlowId) (i : stage_index.HostStageSlot) (position : Usize)
    (nodes : U64) (step : scalar.sack.Step) (next : image.HostState) (packet : image.PacketDescriptor) : Prop where
  expires : scalar.sack.expired k.state a = ok (some flow)
  index : k.index = some i
  finds : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)
  counts : nodes.val = k.net.nodes.val.length
  steps : scalar.sack.step { node := node, nodes := nodes, flow := flow, now := a.key.time_ns } k.state position .Expiry = ok (.Ok step, next)
  one : step.plan.packets.val = [packet]

/-- **The row determines the computation.** -/
theorem Repairs.unique {k : Kept} {node : event.NodeId} {a : event.Event} {flow flow' i i' position position' nodes nodes' step step' next next' p p'}
    (one : Repairs k node a flow i position nodes step next p) (two : Repairs k node a flow' i' position' nodes' step' next' p') :
    step = step' ∧ next = next' ∧ p = p' := by
  obtain rfl := Option.some.inj (same (one.expires.symm.trans two.expires))
  obtain rfl := Option.some.inj (one.index.symm.trans two.index)
  have e := same (one.finds.symm.trans two.finds)
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at e
  subst e
  obtain rfl : nodes = nodes' := UScalar.eq_of_val_eq (one.counts.trans two.counts.symm)
  have e := same (one.steps.symm.trans two.steps)
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rfl, rfl, by simpa using one.one.symm.trans two.one⟩

/-! ## The scoreboards of a host -/

open OnSpec.Sack in
/-- **Each sender with a SACK row agrees with its scoreboard.** The specification of a step asks for this (`Sack.StepInputs`). A flow has one
    row, and the validator bounds the bytes of the flow. -/
def Boards (h : image.HostState) : Prop := ∀ table, h.tcp_receivers = .WithSack table →
  (table.senders.entries.map Prod.fst).Nodup ∧ ∀ g ∈ h.generators.val, ∀ s b, g.kind = .Tcp s → (g.flow, b) ∈ table.senders.entries →
    SackProof.Rep s b (deadline s) ∧ 2 * s.total_bytes.val + 3 ≤ Usize.max

/-- A host without SACK rows owes nothing. -/
theorem Boards.plain {h : image.HostState} {rows} (plain : h.tcp_receivers = .Plain rows) : Boards h := fun table is => by rw [plain] at is; cases is

/-- The row of the host shows the scoreboards. -/
theorem Boards.erase {h : image.HostState} (B : Boards h) : Boards (HostArm.erase h) := by
  intro table mode
  cases rows : h.tcp_receivers with
  | Plain => simp only [HostArm.erase, rows, HostArm.withoutOptions] at mode; cases mode
  | WithSack host =>
    simp only [HostArm.erase, rows, HostArm.withoutOptions] at mode
    obtain rfl := image.TcpReceivers.WithSack.inj mode
    exact B host rows

open OnSpec.Sack in
/-- What a due timer needs for the specification of its step. -/
theorem Boards.inputs {h : image.HostState} (B : Boards h) {a : event.Event} {src : scalar.tcp.Source} {position : Usize} {g : image.FlowGeneratorState}
    (run : scalar.sack.expired h a = ok (some src.flow)) (now : src.now = a.key.time_ns) (at' : h.generators.val[position.val]? = some g)
    (flow : g.flow = src.flow) (due : TcpProof.Host.fires a g = true) (good : TcpProof.Host.Good g) :
    ∃ rows, StepInputs src h position .Expiry rows (some src.now.val) := by
  obtain ⟨table, _, _, b, mode, _, _, row⟩ := found run
  obtain ⟨s, kind⟩ : ∃ s, g.kind = .Tcp s := by
    unfold TcpProof.Host.fires at due
    split at due
    · exact ⟨_, by assumption⟩
    · cases due
  obtain ⟨e, armed, time⟩ := armed_of kind due
  obtain ⟨alone, agree⟩ := B table mode
  obtain ⟨rep, room⟩ := agree g (List.mem_of_getElem? at') s b kind (flow ▸ row)
  obtain ⟨before, after, eq⟩ := List.append_of_mem row
  have timer : deadline s = some src.now.val := by simp [deadline, armed, time, now]
  refine ⟨⟨g, s, b, table, before, after⟩, at', flow, kind, mode, eq, fun row inside same' => ?_, timer ▸ rep, timer, (good s kind).flight, room, rfl⟩
  rw [eq, List.map_append, List.map_cons, List.nodup_append] at alone
  exact alone.2.2 _ (List.mem_map_of_mem inside) _ List.mem_cons_self same'

open OnSpec.Sack in
/-- **A step keeps the scoreboards**: the start, an acknowledgment and a timeout. `lone` says that the flow has one sender at the host. -/
theorem Boards.stepped {h h' : image.HostState} (B : Boards h) {src : scalar.tcp.Source} {position : Usize} {input : scalar.sack.Input} {rows : StepRows}
    {tm : Option Nat} {step : scalar.sack.Step} {o : Output} {kept : Option image.TcpTimerState} (pre : StepInputs src h position input rows tm)
    (W : Written src h position input rows tm step h' o kept)
    (lone : ∀ i g, h.generators.val[i]? = some g → g.flow = src.flow → i = position.val) : Boards h' := by
  intro table mode
  obtain ⟨alone, agree⟩ := B rows.table pre.mode
  have eq : table = { rows.table with senders := ⟨rows.before ++ (rows.gen.flow, o.board) :: rows.after⟩, live := o.live } := by
    rw [W.frame] at mode
    exact (image.TcpReceivers.WithSack.inj mode).symm
  subst eq
  have gens : h'.generators.val = h.generators.val.set position.val o.gen := by rw [W.frame]; exact alloc.vec.Vec.set_val_eq ..
  have flow : o.gen.flow = src.flow := by rw [W.generator]; exact pre.flow
  have kindO : o.gen.kind = .Tcp o.tcp := by rw [W.generator]; rfl
  rw [pre.entries] at alone agree
  have alone' : ((rows.before ++ (rows.gen.flow, o.board) :: rows.after).map Prod.fst).Nodup := by
    simpa [List.map_append, pre.flow] using alone
  refine ⟨alone', fun g inside s b kind row => ?_⟩
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inside
  rw [gens] at at'
  by_cases here : position.val = i
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp pre.position).1] at at'
    obtain rfl := Option.some.inj at'
    obtain rfl := image.FlowGeneratorKind.Tcp.inj (kindO.symm.trans kind)
    have : b = o.board := by
      rw [flow, ← pre.flow] at row
      rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at alone'
      rcases List.mem_append.mp row with old | row
      · exact absurd rfl (alone'.2.2 _ (List.mem_map_of_mem old) _ List.mem_cons_self)
      · rcases List.mem_cons.mp row with eq | old
        · exact congrArg Prod.snd eq
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) old) alone'.2.1.1
    subst this
    refine ⟨W.rep, ?_⟩
    rw [W.total]; exact pre.capacity
  · rw [List.getElem?_set_ne here] at at'
    have other : g.flow ≠ src.flow := fun same' => here (lone i g at' same').symm
    refine agree g (List.mem_of_getElem? at') s b kind ?_
    rcases List.mem_append.mp row with old | row
    · exact List.mem_append_left _ old
    · rcases List.mem_cons.mp row with eq | old
      · exact absurd ((congrArg Prod.fst eq).trans pre.flow) other
      · exact List.mem_append_right _ (.tail _ old)

end DispatchProof.TcpTimeout
