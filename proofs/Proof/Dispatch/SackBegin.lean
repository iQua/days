import Proof.Dispatch.SackTimeout
import Proof.Dispatch.SackRow

/-! # The first window of a sender with a SACK row

`scalar.sack.step` fills the window of a sender with a scoreboard when its first segment leaves. This file reads the call once, as
[SackTimeout.lean](SackTimeout.lean) does it for the timeout: the segments, the timer, and the host after the call. It needs no premise about
the scoreboard. That the step is the start of the SACK specification is `Sack.step_spec` (`OnSpec/SackStep.lean`). -/

namespace DispatchProof.TcpTimeout

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick TcpSend
open HostArm (Kept)

/-! ## The sender -/

/-- **What `sack::fill` does to the sender `s`**: new segments `zs`, one after the other, and none ends behind the last byte of the flow. -/
structure Fills (s m : image.TcpGenerator) (zs : List sack.Segment) : Prop where
  kept : m = { s with next_sequence := m.next_sequence, bytes_in_flight := m.bytes_in_flight }
  flight : s.highest_ack.val + m.bytes_in_flight.val = m.next_sequence.val
  within : m.next_sequence.val ≤ s.total_bytes.val
  sent : m.next_sequence.val = s.next_sequence.val + (zs.map (·.size.val)).sum
  each : ∀ z ∈ zs, z.again = false ∧ 1 ≤ z.size.val ∧ z.start.val + z.size.val ≤ s.total_bytes.val

private theorem minus {x y z : U64} (run : x - y = ok z) : z.val + y.val = x.val := by
  have h := UScalar.sub_equiv x y
  rw [run] at h
  exact h.2.1.symm

private theorem plus {x y z : U64} (run : x + y = ok z) : z.val = x.val + y.val := by
  have h := UScalar.add_equiv x y
  rw [run] at h
  exact h.2.1

private theorem fill_rows (total mss : U64) (cubic : Bool) (pos : 0 < mss.val) :
    ∀ (n : Nat) (start room e : U64) (out out' : alloc.vec.Vec sack.Segment), total.val - start.val ≤ n → start.val ≤ total.val →
      sack.fill_loop total start out mss cubic room = ok (e, out') →
      ∃ zs, out'.val = out.val ++ zs ∧ e.val ≤ total.val ∧ e.val = start.val + (zs.map (·.size.val)).sum ∧
        ∀ z ∈ zs, z.again = false ∧ 1 ≤ z.size.val ∧ z.start.val + z.size.val ≤ total.val := by
  intro n
  induction n with
  | zero =>
    intro start room e out out' fuel le run
    have no : ¬ start < total := fun h => by have : start.val < total.val := h; omega
    rw [sack.fill_loop] at run
    simp only [no, ite_false, ite_self] at run
    cases same run
    exact ⟨[], by simp, le, by simp, by simp⟩
  | succ n more =>
    intro start room e out out' fuel le run
    have stop : ok (start, out) = ok (e, out') → ∃ zs, out'.val = out.val ++ zs ∧ e.val ≤ total.val ∧ e.val = start.val + (zs.map (·.size.val)).sum ∧
        ∀ z ∈ zs, z.again = false ∧ 1 ≤ z.size.val ∧ z.start.val + z.size.val ≤ total.val := fun run => by
      cases same run; exact ⟨[], by simp, le, by simp, by simp⟩
    rw [sack.fill_loop] at run
    split at run
    swap
    · exact stop run
    rename_i open'
    split at run
    swap
    · exact stop run
    rename_i below
    have open' : 0 < room.val := open'
    have below : start.val < total.val := below
    obtain ⟨i, rest, run⟩ := bound run
    have rest := minus rest
    simp only [lift, bind_ok] at run
    have one : (do
        let i2 ← start + core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min mss i) room
        let room1 ← room - core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min mss i) room
        let out1 ← alloc.vec.Vec.push out { start, size := core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min mss i) room, again := false }
        sack.fill_loop total i2 out1 mss cubic room1) = ok (e, out') → ∃ zs, out'.val = out.val ++ zs ∧ e.val ≤ total.val ∧
          e.val = start.val + (zs.map (·.size.val)).sum ∧ ∀ z ∈ zs, z.again = false ∧ 1 ≤ z.size.val ∧ z.start.val + z.size.val ≤ total.val := by
      intro run
      have size : (core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min mss i) room).val = min (min mss.val i.val) room.val := by
        rw [core.cmp.impls.OrdU64.min_val, core.cmp.impls.OrdU64.min_val]
      generalize core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min mss i) room = z at run size
      obtain ⟨i2, sum, run⟩ := bound run
      obtain ⟨room1, _, run⟩ := bound run
      obtain ⟨out1, push, run⟩ := bound run
      have sum := plus sum
      obtain ⟨zs, rows, inside, count, each⟩ := more i2 room1 e out1 out' (by omega) (by omega) run
      refine ⟨⟨start, z, false⟩ :: zs, ?_, inside, ?_, fun w mem => ?_⟩
      · rw [rows, CollectiveProof.push_inv _ _ _ push, List.append_assoc]; rfl
      · simp only [List.map_cons, List.sum_cons]; omega
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨rfl, by change 1 ≤ z.val; omega, by change start.val + z.val ≤ _; omega⟩
        · exact each w mem
    split at run
    · split at run
      · exact stop run
      · exact one run
    · exact one run

theorem fills {s m : image.TcpGenerator} {out : alloc.vec.Vec sack.Segment} (within : s.next_sequence.val ≤ s.total_bytes.val)
    (pos : 0 < s.mss_bytes.val) (run : sack.fill s (alloc.vec.Vec.new sack.Segment) = ok (m, out)) : Fills s m out.val := by
  unfold sack.fill at run
  obtain ⟨⟨tcc, cubic⟩, pick, run⟩ := bound run
  have control : tcc = s.control := by
    split at pick <;> (cases same pick; rfl)
  simp only [uncurry] at run
  obtain ⟨flight, _, run⟩ := bound run
  obtain ⟨window, _, run⟩ := bound run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨e, out1⟩, loop, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨sent, rest, run⟩ := bound run
  have rest := minus rest
  cases same run
  obtain ⟨zs, rows, inside, count, each⟩ := fill_rows _ _ _ pos _ _ _ _ _ _ (Nat.le_refl _) within loop
  obtain rfl : out.val = zs := by simpa [alloc.vec.Vec.new] using rows
  exact ⟨by rw [control], by dsimp only; omega, inside, count, each⟩

/-- New segments count as new bytes. -/
private theorem fresh_bytes : ∀ {zs : List sack.Segment}, (∀ z ∈ zs, z.again = false) →
    OnSpec.Sack.freshBytes (zs.map SackProof.segmentOf) = (zs.map (·.size.val)).sum
  | [], _ => rfl
  | z :: zs, new => by
    have first : (SackProof.segmentOf z).again = false := new z List.mem_cons_self
    simp only [List.map_cons, OnSpec.Sack.freshBytes, first, Bool.false_eq_true, ite_false, List.sum_cons,
      fresh_bytes fun w mem => new w (List.mem_cons_of_mem _ mem)]
    rfl

/-- **A host with one sender and nothing else**: the part of a host that the start of the sender `g` reads. `next` is the next packet
    number, `sourced` the count of packets that left, and `o` holds the scoreboards. -/
def lone (g : image.FlowGeneratorState) (next sourced : U64) (o : HostArm.Scores) : image.HostState where
  egress_link := 0#u64
  queue := ⟨[], 0⟩
  in_service := none
  tx_ready_pending := false
  generators := alloc.vec.Vec.from [g] (by scalar_tac)
  stages := alloc.vec.Vec.from [] (by scalar_tac)
  tcp_receivers := HostArm.scored o
  roce_receivers := none
  roce_selective := none
  swift_receivers := none
  pfc := none
  next_origin_seq := 0#u64
  next_payload_seq := next
  sourced_packets := sourced
  departed_packets := 0#u64
  received_packets := 0#u64

/-- Such a host fixes its sender, its two counters and its scoreboards. -/
theorem lone_same {g g' : image.FlowGeneratorState} {next next' sourced sourced' : U64} {o o' : HostArm.Scores}
    (eq : lone g next sourced o = lone g' next' sourced' o') : g = g' ∧ next = next' ∧ sourced = sourced' ∧ o = o' := by
  have gens := congrArg (fun h => h.generators.val) eq
  have board := congrArg (fun h => HostArm.scores h.tcp_receivers) eq
  exact ⟨by simpa [lone] using gens, congrArg image.HostState.next_payload_seq eq, congrArg image.HostState.sourced_packets eq,
    by simpa [lone] using board⟩

/-- A timer that `tcp::arm` starts is the only one, and it is due one timeout from now. -/
theorem arms_clock {src : scalar.tcp.Source} {m s' : image.TcpGenerator} {r : Bool} {e : image.TcpTimerState}
    (run : scalar.tcp.arm src m r = ok (.Ok (some e), s')) : m.active_timer = none ∧ e.deadline_ns.val = src.now.val + m.rto_ns.val := by
  unfold scalar.tcp.arm at run
  split at run
  · cases same run
  dsimp only at run
  split at run
  · cases same run
  rename_i off
  split at run
  · cases same run
  obtain ⟨n, _, run⟩ := bound run
  cases n with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
  | Ok gen =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨c, sum, run⟩ := bound run
  cases c with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
  | some time =>
  simp only [core.option.Option.ok_or, bind_ok] at run
  cases same run
  refine ⟨by simpa using off, ?_⟩
  have spec := U64.checked_add_bv_spec src.now m.rto_ns
  rw [show U64.checked_add src.now m.rto_ns = some time from same sum] at spec
  exact spec.2.1

/-- **The step of a first window, read once.** `zs` are the segments that leave, and `g'` is the sender after them. -/
structure Begun (src : scalar.tcp.Source) (h h' : image.HostState) (pos : Usize) (step : scalar.sack.Step) (g g' : image.FlowGeneratorState)
    (s m s' : image.TcpGenerator) (zs : List sack.Segment) : Prop where
  sender : h.generators.val[pos.val]? = some g
  kind : g.kind = .Tcp s
  fills : Fills s m zs
  length : step.plan.packets.val.length = zs.length
  packet : ∀ i z, zs[i]? = some z → ∃ p, step.plan.packets.val[i]? = some p ∧
    OnSpec.Sack.Carries src (src.node.val + src.nodes.val * (h.next_payload_seq.val + i)) (SackProof.segmentOf z) p
  used : h'.next_payload_seq.val = h.next_payload_seq.val + zs.length
  arms : s' = { m with last_attempt := OnSpec.Sack.lastAttempt m.last_attempt step.plan.packets.val } ∧ step.plan.timer = none ∨
    g.next_emission.status ≠ .Scheduled ∧ m.bytes_in_flight.val ≠ 0 ∧ ∃ e gen, step.plan.timer = some e ∧
      e.attempt = OnSpec.Sack.lastAttempt m.last_attempt step.plan.packets.val ∧ e.rto_ns = m.rto_ns ∧
      s' = { m with
        last_attempt := OnSpec.Sack.lastAttempt m.last_attempt step.plan.packets.val, timer_generation := gen, active_timer := some e }
  kind' : g'.kind = .Tcp s'
  bytes : g'.bytes_emitted.val = g.bytes_emitted.val + (zs.map (·.size.val)).sum
  flow : g'.flow = g.flow
  status : g.next_emission.status = .Scheduled ∧ g'.next_emission = g.next_emission ∨
    g.next_emission.status ≠ .Scheduled ∧ g'.next_emission.status = if s'.highest_ack ≥ s'.total_bytes then .Finished else .Blocked
  frame : ∃ table senders gens cursor sourced, h.tcp_receivers = .WithSack table ∧ gens.val = h.generators.val.set pos.val g' ∧
    h' = { h with generators := gens, tcp_receivers := .WithSack { table with senders := senders }, next_payload_seq := cursor, sourced_packets := sourced }
  clock : ∀ e, step.plan.timer = some e → s.active_timer = none ∧ e.deadline_ns.val = src.now.val + s.rto_ns.val
  /-- The step reads one sender, two counters and the scoreboards. -/
  alone : scalar.sack.step src (lone g h.next_payload_seq h.sourced_packets (HostArm.scores h.tcp_receivers)) 0#usize .Start =
    ok (.Ok step, lone g' h'.next_payload_seq h'.sourced_packets (HostArm.scores h'.tcp_receivers))
  /-- The step reads neither the queue of the host nor the options of its packets. -/
  erased : scalar.sack.step src (HostArm.erase h) pos .Start = ok (.Ok step, HostArm.erase h')

theorem first_window {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {step : scalar.sack.Step}
    (valid : ∀ g s, h.generators.val[pos.val]? = some g → g.kind = .Tcp s → s.next_sequence.val ≤ s.total_bytes.val ∧ 0 < s.mss_bytes.val)
    (run : scalar.sack.step src h pos .Start = ok (.Ok step, h')) : ∃ g g' s m s' zs, Begun src h h' pos step g g' s m s' zs := by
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
    obtain ⟨⟨m, out⟩, fill, run⟩ := bound run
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
    obtain ⟨⟨next', gs, t3⟩, close, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨g2, store, run⟩ := bound run
    obtain ⟨len, count, run⟩ := bound run
    obtain ⟨r, sum, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    | Ok sourced =>
    simp only [bind_ok] at run
    cases same run
    have F := fills (valid g s sender kind).1 (valid g s sender kind).2 fill
    have A := OnSpec.Sack.attempts_spec attempts
    simp only [alloc.vec.Vec.deref, Slice.from_val] at A
    have last := A.transport
    have bytes : g1.bytes_emitted.val = g.bytes_emitted.val + (out.val.map (·.size.val)).sum := by
      rw [A.bytes]; exact congrArg (_ + ·) (fresh_bytes fun z mem => (F.each z mem).1)
    have gen : g1.next_emission = g.next_emission ∧ g1.flow = g.flow := by rw [A.generator]; exact ⟨rfl, rfl⟩
    unfold scalar.tcp.store at store
    have stored := same store
    have now : g2.kind = .Tcp t3 ∧ g2.bytes_emitted = g1.bytes_emitted ∧ g2.flow = g1.flow ∧ g2.next_emission = { g1.next_emission with status := gs } := by
      rw [← stored]; exact ⟨rfl, rfl, rfl, rfl⟩
    have closed : next' = next ∧ t3 = t2 ∧ (TcpProof.Admit.scheduled g1.next_emission.status = true ∧ gs = g1.next_emission.status ∨
        TcpProof.Admit.scheduled g1.next_emission.status = false ∧ gs = if t2.highest_ack ≥ t2.total_bytes then .Finished else .Blocked) := by
      split at close
      · rename_i on; cases same close; exact ⟨rfl, rfl, .inl ⟨on, rfl⟩⟩
      · rename_i off
        obtain ⟨st, pick, close⟩ := bound close
        cases same close
        refine ⟨rfl, rfl, .inr ⟨by simpa using off, ?_⟩⟩
        by_cases c : t2.highest_ack ≥ t2.total_bytes
        · rw [ite_eq_left c] at pick ⊢; exact (same pick).symm
        · rw [ite_eq_right c] at pick ⊢; exact (same pick).symm
    obtain ⟨rfl, rfl, ended⟩ := closed
    have scheduled : ∀ st : image.GeneratorStatus, TcpProof.Admit.scheduled st = true ↔ st = .Scheduled := by intro st; cases st <;> simp [TcpProof.Admit.scheduled]
    refine ⟨g, g2, s, m, t3, out.val, ⟨sender, kind, F, by simpa using A.length, fun i z here => ?_, by simpa using A.advance, ?_, now.1,
      (congrArg UScalar.val now.2.1).trans bytes, now.2.2.1.trans gen.2, ?_, ⟨host, _, _, _, _, rows, alloc.vec.Vec.set_val_eq .., rfl⟩, ?_, ?_, ?_⟩⟩
    · exact A.packet i (SackProof.segmentOf z) (by rw [List.getElem?_map, here]; rfl)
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
    · intro e is
      obtain rfl : timer = some e := is
      obtain ⟨off, due⟩ := arms_clock arm
      have kept := F.kept
      have timers : t1.active_timer = m.active_timer ∧ t1.rto_ns = m.rto_ns := by rw [last]; exact ⟨rfl, rfl⟩
      rw [timers.1, show m.active_timer = s.active_timer by rw [kept]] at off
      rw [timers.2, show m.rto_ns = s.rto_ns by rw [kept]] at due
      exact ⟨off, due⟩
    · have readL : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.FlowGeneratorState)
          (lone g h.next_payload_seq h.sourced_packets (HostArm.scores h.tcp_receivers)).generators 0#usize =
          ok (g, (lone g h.next_payload_seq h.sourced_packets (HostArm.scores h.tcp_receivers)).generators.set 0#usize) :=
        StoreProof.vindex_mut _ _ (by simp [lone])
      unfold scalar.sack.step
      rw [readL, bind_ok]
      simp only [uncurry, lone, HostArm.scores, HostArm.scored, rows, kind, image.TcpReceivers.sack_mut, bind_ok]
      rw [lend, bind_ok]
      simp only [uncurry, fill, bind_ok]
      rw [attempts, bind_ok]
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [TcpProof.Admit.scheduled_eq, bind_ok, arm, bind_ok]
      simp only [uncurry, bind_ok]
      rw [close, bind_ok]
      simp only [uncurry, scalar.tcp.store, bind_ok, count]
      rw [sum, bind_ok, ← stored]
      simp only [bind_ok]
      rfl
    · have rows' : (HostArm.erase h).tcp_receivers = .WithSack { host with live := ⟨[]⟩ } := by simp only [HostArm.erase, rows]; rfl
      have readE : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice image.FlowGeneratorState) (HostArm.erase h).generators pos = _ := read
      unfold scalar.sack.step
      rw [readE, bind_ok]
      simp only [uncurry, kind, rows', image.TcpReceivers.sack_mut, bind_ok]
      rw [lend, bind_ok]
      simp only [uncurry, fill, bind_ok]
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

/-- The step writes one sender, and it leaves the sending side of the host alone. -/
theorem first_sender {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {step : scalar.sack.Step}
    (run : scalar.sack.step src h pos .Start = ok (.Ok step, h')) :
    ∃ g g', h.generators.val[pos.val]? = some g ∧ h'.generators.val = h.generators.val.set pos.val g' ∧
      h'.queue = h.queue ∧ h'.in_service = h.in_service ∧ h'.tx_ready_pending = h.tx_ready_pending ∧ h'.next_origin_seq = h.next_origin_seq := by
  unfold scalar.sack.step at run
  obtain ⟨⟨g, put⟩, read, run⟩ := bound run
  have lt : pos.val < h.generators.val.length := by
    by_contra off
    simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      List.getElem?_eq_none (Nat.le_of_not_lt off)] at read
  obtain ⟨at', rfl⟩ := Prod.mk.inj (same (read.symm.trans (StoreProof.vindex_mut h.generators pos lt)))
  refine ⟨g, ?_⟩
  rw [at']
  refine (exists_and_left ..).mpr ⟨List.getElem?_eq_getElem lt, ?_⟩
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
    obtain ⟨⟨m, out⟩, fill, run⟩ := bound run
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
    obtain ⟨⟨next', gs, t3⟩, close, run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨g2, store, run⟩ := bound run
    obtain ⟨len, count, run⟩ := bound run
    obtain ⟨r, sum, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    | Ok sourced =>
    simp only [bind_ok] at run
    cases same run
    exact ⟨_, alloc.vec.Vec.set_val_eq .., rfl, rfl, rfl, rfl⟩
  | _ => simp only [uncurry, kind] at run; simp at run

/-! ## What the step keeps -/

section
variable {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize} {step : scalar.sack.Step} {g g' : image.FlowGeneratorState}
  {s m s' : image.TcpGenerator} {zs : List sack.Segment} {sel : Option roce_selective.HostSelectiveRoceState}

/-- What the timer leaves of the sender. -/
theorem Begun.fields (B : Begun src h h' pos step g g' s m s' zs) : s'.next_sequence = m.next_sequence ∧ s'.highest_ack = s.highest_ack ∧
    s'.total_bytes = s.total_bytes ∧ s'.mss_bytes = s.mss_bytes ∧ s'.bytes_in_flight = m.bytes_in_flight ∧ s'.rto_ns = s.rto_ns ∧
    s'.control = s.control ∧ ∀ e, s'.active_timer = some e → s.active_timer = some e ∨ m.bytes_in_flight.val ≠ 0 ∧ e.rto_ns = s.rto_ns := by
  have kept := B.fills.kept
  have acked : m.highest_ack = s.highest_ack := by rw [kept]
  have total : m.total_bytes = s.total_bytes := by rw [kept]
  have mss : m.mss_bytes = s.mss_bytes := by rw [kept]
  have rto : m.rto_ns = s.rto_ns := by rw [kept]
  have control : m.control = s.control := by rw [kept]
  have timer : m.active_timer = s.active_timer := by rw [kept]
  rcases B.arms with ⟨rfl, _⟩ | ⟨_, some', e, gen, _, _, same', rfl⟩
  · exact ⟨rfl, acked, total, mss, rfl, rto, control, fun e is => .inl (timer ▸ is)⟩
  · exact ⟨rfl, acked, total, mss, rfl, rto, control, fun e' is => by cases is; exact .inr ⟨some', same'.trans rto⟩⟩

/-- The counters of the sender and its status. -/
theorem Begun.counted (B : Begun src h h' pos step g g' s m s' zs) (counted : HostArm.Counted sel g) :
    HostArm.Counted sel g' ∧ HostArm.fixedOf g' = HostArm.fixedOf g := by
  obtain ⟨T, done⟩ := (TcpCounts.counted_tcp B.kind).mp counted
  have F := B.fills
  obtain ⟨a, b, c, d, e, f, k, o⟩ := B.fields
  have valid := T.valid
  have sent := F.sent
  have flight := F.flight
  have within := F.within
  have low := T.flight
  refine ⟨(TcpCounts.counted_tcp B.kind').mpr ⟨⟨?_, UScalar.eq_of_val_eq ?_, ?_, ?_, fun timer is => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, fun over => ?_⟩, ?_⟩
  · rw [a, c]; exact within
  · rw [a, B.bytes, T.sent, sent]
  · rw [a, b, e]; exact flight
  · rw [f]; exact T.rto
  · rw [a, b]
    rcases o timer is with old | ⟨some', same'⟩
    · have := T.timer timer old; exact ⟨by omega, this.2⟩
    · rw [same']; exact ⟨by omega, T.rto⟩
  · rw [a, b]; omega
  · rw [a, c]; exact within
  · rw [a, b, e]; omega
  · rw [d]; exact valid.mss
  · rw [k, a, d]; exact TcpProof.Control.valid_mono valid.control (by omega)
  · have over : g'.next_emission.status = .Finished := over
    rcases B.status with ⟨is, same'⟩ | ⟨_, is⟩
    · rw [same', is] at over; cases over
    · rw [is] at over
      split at over
      · assumption
      · cases over
  · unfold HostArm.fixedOf
    simp only [B.kind, B.kind', B.flow, c, d, k]

/-- A packet of the step has an id that the host takes from its counter. -/
theorem Begun.numbered (B : Begun src h h' pos step g g' s m s' zs) (small : src.node.val < src.nodes.val) {p : image.PacketDescriptor}
    (mem : p ∈ step.plan.packets.val) : p.id.val % src.nodes.val = src.node.val ∧ h.next_payload_seq.val ≤ p.id.val / src.nodes.val ∧
      p.id.val / src.nodes.val < h'.next_payload_seq.val := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  have fits := (List.getElem?_eq_some_iff.mp at').1
  rw [B.length] at fits
  obtain ⟨q, here, carries⟩ := B.packet i _ (List.getElem?_eq_getElem fits)
  obtain rfl := Option.some.inj (at'.symm.trans here)
  have used := B.used
  have quotient : p.id.val / src.nodes.val = h.next_payload_seq.val + i := by
    rw [carries.1, Nat.mul_comm, Nat.add_comm]; exact idOf_div small
  refine ⟨?_, by omega, by omega⟩
  rw [carries.1, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt small

/-- Each packet of the step is a new segment of the flow. -/
theorem Begun.each (B : Begun src h h' pos step g g' s m s' zs) {p : image.PacketDescriptor} (mem : p ∈ step.plan.packets.val) :
    p.flow = src.flow ∧ (∃ d, p.kind = .TcpData d) ∧ p.ecn_marked = false ∧ TcpLedger.Inside s.total_bytes p := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  have fits := (List.getElem?_eq_some_iff.mp at').1
  rw [B.length] at fits
  obtain ⟨q, here, _, flow, plain, size, d, kind, first, _⟩ := B.packet i _ (List.getElem?_eq_getElem fits)
  obtain rfl := Option.some.inj (at'.symm.trans here)
  obtain ⟨_, some', inside⟩ := B.fills.each _ (List.getElem_mem fits)
  have size : p.size_bytes.val = (zs[i]).size.val := size
  have first : d.sequence.val = (zs[i]).start.val := first
  exact ⟨flow, ⟨d, kind⟩, plain, by omega, d, kind, by omega⟩

/-- **The host issued the last attempt and the timer of the sender.** -/
theorem Begun.issued (B : Begun src h h' pos step g g' s m s' zs) (small : src.node.val < src.nodes.val) (counted : HostArm.Counted sel g)
    (old : HostArm.IdsIssued src.nodes.val h.next_payload_seq.val g) : HostArm.IdsIssued src.nodes.val h'.next_payload_seq.val g' := by
  obtain ⟨T, _⟩ := (TcpCounts.counted_tcp B.kind).mp counted
  have grows : h.next_payload_seq.val ≤ h'.next_payload_seq.val := by have := B.used; omega
  obtain ⟨reserve, last, timer⟩ := old s B.kind
  have kept := B.fills.kept
  have lastM : m.last_attempt = s.last_attempt := by rw [kept]
  have timerM : m.active_timer = s.active_timer := by rw [kept]
  -- The last attempt after the step.
  have now : g.next_emission.status ≠ .Scheduled → m.bytes_in_flight.val ≠ 0 →
      (OnSpec.Sack.lastAttempt m.last_attempt step.plan.packets.val).val / src.nodes.val < h'.next_payload_seq.val := by
    intro free some'
    unfold OnSpec.Sack.lastAttempt
    cases top : step.plan.packets.val.getLast? with
    | some p => exact (B.numbered small (List.mem_of_getLast? top)).2.2
    | none =>
      have empty : zs = [] := List.length_eq_zero_iff.mp (by rw [← B.length, List.getLast?_eq_none_iff.mp top]; rfl)
      have sent := B.fills.sent
      have flight := B.fills.flight
      have low := T.flight
      rw [empty] at sent
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at sent
      change m.last_attempt.val / _ < _
      rw [lastM]
      exact (last free (by omega)).trans_le grows
  have free : g'.next_emission.status ≠ .Scheduled → g.next_emission.status ≠ .Scheduled := fun ne is => by
    rcases B.status with ⟨_, same'⟩ | ⟨no, _⟩
    · exact ne (same' ▸ is)
    · exact no is
  intro t kind
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (B.kind'.symm.trans kind)
  have lastS : s'.last_attempt = OnSpec.Sack.lastAttempt m.last_attempt step.plan.packets.val := by
    rcases B.arms with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> rfl
  have flightS : s'.bytes_in_flight = m.bytes_in_flight := B.fields.2.2.2.2.1
  refine ⟨fun is => ?_, fun ne some' => ?_, fun e is => ?_⟩
  · rcases B.status with ⟨was, same'⟩ | ⟨_, no⟩
    · rw [same']; exact (reserve was).trans_le grows
    · rw [no] at is; split at is <;> cases is
  · rw [lastS]; exact now (free ne) (flightS ▸ some')
  · rcases B.arms with ⟨rfl, _⟩ | ⟨off, some', e1, _, _, tag, _, rfl⟩
    · obtain ⟨ne, id'⟩ := timer e (timerM ▸ is)
      refine ⟨fun is' => ?_, id'.trans_le grows⟩
      rcases B.status with ⟨was, _⟩ | ⟨_, no⟩
      · exact ne was
      · rw [no] at is'; split at is' <;> cases is'
    · cases is
      refine ⟨fun is' => ?_, by rw [tag]; exact now off some'⟩
      rcases B.status with ⟨was, _⟩ | ⟨_, no⟩
      · exact off was
      · rw [no] at is'; split at is' <;> cases is'

/-- **The host issued the attempts of the sender.** The timer of a sender that had nothing in flight carries the id of a new segment. -/
theorem Begun.drawn (B : Begun src h h' pos step g g' s m s' zs) (small : src.node.val < src.nodes.val) (idle : s.highest_ack.val + s.bytes_in_flight.val = s.next_sequence.val)
    (old : TcpIssued.Drawn src.nodes.val h.next_payload_seq.val s) : TcpIssued.Drawn src.nodes.val h'.next_payload_seq.val s' ∧
      (s.bytes_in_flight.val = 0 → ∀ e, step.plan.timer = some e → ∃ q ∈ step.plan.packets.val, q.id = e.attempt) := by
  have grows : h.next_payload_seq.val ≤ h'.next_payload_seq.val := by have := B.used; omega
  have kept := B.fills.kept
  have lastM : m.last_attempt = s.last_attempt := by rw [kept]
  have timerM : m.active_timer = s.active_timer := by rw [kept]
  -- Either a new segment is the last attempt, or no segment left.
  have last : (∃ q ∈ step.plan.packets.val, q.id = OnSpec.Sack.lastAttempt m.last_attempt step.plan.packets.val) ∨
      m.bytes_in_flight.val = s.bytes_in_flight.val ∧ OnSpec.Sack.lastAttempt m.last_attempt step.plan.packets.val = s.last_attempt := by
    unfold OnSpec.Sack.lastAttempt
    cases top : step.plan.packets.val.getLast? with
    | some p => exact .inl ⟨p, List.mem_of_getLast? top, rfl⟩
    | none =>
      have empty : zs = [] := List.length_eq_zero_iff.mp (by rw [← B.length, List.getLast?_eq_none_iff.mp top]; rfl)
      have sent := B.fills.sent
      have flight := B.fills.flight
      rw [empty] at sent
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at sent
      exact .inr ⟨by omega, lastM⟩
  have now : m.bytes_in_flight.val ≠ 0 →
      (OnSpec.Sack.lastAttempt m.last_attempt step.plan.packets.val).val / src.nodes.val < h'.next_payload_seq.val := by
    intro some'
    rcases last with ⟨q, mem, eq⟩ | ⟨flight, eq⟩
    · rw [← eq]; exact (B.numbered small mem).2.2
    · rw [eq]; exact (old.last (by omega)).trans_le grows
  refine ⟨⟨fun some' => ?_, fun e is => ?_⟩, fun none' e is => ?_⟩
  · have flightS : s'.bytes_in_flight = m.bytes_in_flight := B.fields.2.2.2.2.1
    have lastS : s'.last_attempt = OnSpec.Sack.lastAttempt m.last_attempt step.plan.packets.val := by
      rcases B.arms with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> rfl
    rw [lastS]; exact now (flightS ▸ some')
  · rcases B.arms with ⟨rfl, _⟩ | ⟨_, some', e1, _, _, tag, _, rfl⟩
    · exact (old.timer e (timerM ▸ is)).trans_le grows
    · cases is; rw [tag]; exact now some'
  · rcases B.arms with ⟨_, off⟩ | ⟨_, some', e1, _, is', tag, _, _⟩
    · rw [off] at is; cases is
    · obtain rfl := Option.some.inj (is'.symm.trans is)
      rcases last with ⟨q, mem, eq⟩ | ⟨flight, _⟩
      · exact ⟨q, mem, eq.trans tag.symm⟩
      · exact absurd (flight.trans none') some'

end

end DispatchProof.TcpTimeout
