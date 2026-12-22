import Proof.Dispatch.TcpRoom

/-! # A plan of the shipped `prepare` is the plan of the specification

`TcpProof.Host.prepare` says that `prepare` succeeds and does what the specification says, if no
counter overflows. `planned_spec` is the converse that an arm needs: a call that returned a plan
had this room, for every retry and with or without new data. So an arm assumes no bound. -/

namespace DispatchProof.TcpPrepared

open Aeneas Aeneas.Std Result RustTime
open Completion
open TcpProof TcpProof.Host TcpHost
open DispatchProof.TcpTimeout (added)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- An id that was issued was free. -/
private theorem issued {node : event.NodeId} {nodes cursor c : U64} {id : event.PayloadId}
    (run : scalar.tcp.allocate node nodes cursor = ok (.Ok id, c)) :
    cursor.val + 1 ≤ word ∧ TcpHost.payload node.val nodes.val cursor.val ≤ word := by
  unfold scalar.tcp.allocate at run
  obtain ⟨o, named, run⟩ := bound run
  have named : event.PayloadId.from_node_sequence node nodes cursor = ok o := named
  have spec := EventProof.from_node_sequence_refines node nodes cursor
  rw [named] at spec
  dsimp only at spec
  split at spec
  · rename_i fits
    simp only [U64.max_eq] at fits
    unfold word TcpStream.word TcpHost.payload
    omega
  · simp only [ok.injEq] at spec
    subst spec
    simp [core.option.Option.ok_or] at run

private theorem widen {node : event.NodeId} {nodes cursor c : U64} {n : ℕ} 
    (id : TcpHost.payload node.val nodes.val cursor.val ≤ word) (next : c.val = cursor.val + 1)
    (more : Space node nodes c n) : Space node nodes cursor (n + 1) := by
  refine ⟨by have := more.endPos; omega, fun i less => ?_⟩
  cases i with
  | zero => exact id
  | succ i =>
    have := more.slot i (by omega)
    rwa [next, show cursor.val + 1 + i = cursor.val + (i + 1) by omega] at this

/-- **A window that was filled had room.** -/
theorem filled_room {x : Source} {enable : Bool} {s : Sender} {cursor count : U64} {q : Packets} (v : Valid s)
    {t c' a' b' q'} (run : fillCall x enable s cursor count q = ok (.Ok (), t, c', a', b', q')) :
    Space x.node x.nodes cursor (chosen enable s).length ∧ count.val + (chosen enable s).length ≤ word ∧
      q.val.length + (chosen enable s).length ≤ Usize.max := by
  have nothing : ∀ n, n = 0 → Space x.node x.nodes cursor n ∧ count.val + n ≤ word ∧ q.val.length + n ≤ Usize.max := by
    rintro _ rfl
    exact ⟨⟨by have := cursor.hBounds; unfold word TcpStream.word; scalar_tac, fun i less => absurd less (Nat.not_lt_zero i)⟩,
      by have := count.hBounds; unfold word TcpStream.word; scalar_tac, by have := q.property; scalar_tac⟩
  cases enable with
  | false => exact nothing _ rfl
  | true =>
    obtain ⟨n, size', size⟩ := allowance s v
    simp only [fillCall, ↓reduceIte, scalar.tcp.fill] at run
    rw [scalar.tcp.fill_loop] at run
    simp only [size', bind_ok, UScalar.eq_equiv, zero_val] at run
    by_cases z : n.val = 0
    · exact nothing _ (by simp only [chosen, ↓reduceIte]; rw [no_data (size.symm.trans z)]; rfl)
    have pos := Nat.pos_of_ne_zero z
    have le : n.val ≤ left s := size ▸ (Window.amount_bounds _ _ _ _).2.1
    have stop : s.next_sequence.val + n.val ≤ s.total_bytes.val := by
      unfold left at le
      have := v.sent
      omega
    obtain ⟨seq, fly, up, move, seqv, flyv⟩ := advance_counters x.node v n stop
    have decr : s.total_bytes.val - seq.val < left s := by unfold left; omega
    simp only [z, ↓reduceIte] at run
    obtain ⟨⟨r, c⟩, alloc, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok id =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, up, move] at run
    obtain ⟨r, counts, run⟩ := bound run
    cases r with
    | Err e => simp at run
    | Ok a =>
    simp only [bind_ok, (segment_eq x id s.next_sequence n false).1] at run
    obtain ⟨q1, push, run⟩ := bound run
    let u := advance s seq fly id
    have parts : sizes s = n.val :: chosen (!recovery s) u := more_data size pos seqv flyv
    have valid : Valid u := advanced_valid v _ _ _ _ stop seqv flyv
    obtain ⟨p, phase, pv⟩ := phase_get s.control
    have next : fillCall x (!recovery s) u c a q1 = ok (.Ok (), t, c', a', b', q') := by
      simp only [phase, bind_ok, phase_eq_ok, pv, show phaseOf .FastRecovery = .recovery by rfl] at run
      change (if recovery s then ok (.Ok (), u, c, a, u.next_sequence, q1)
        else scalar.tcp.fill x u c a u.next_sequence q1) = _ at run
      unfold fillCall
      cases r : recovery s <;> simpa only [r, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] using run
    obtain ⟨ids, cap, space⟩ := filled_room valid next
    obtain ⟨start, label⟩ := issued alloc
    have used := (DispatchProof.TcpMade.allocated alloc).2
    have one := added counts
    have more : q1.val.length = q.val.length + 1 := by rw [CollectiveProof.push_inv _ _ _ push]; simp
    rw [show chosen true s = n.val :: chosen (!recovery s) u from parts, List.length_cons]
    refine ⟨widen label used ids, ?_, ?_⟩
    · have : a.val = count.val + 1 := one
      omega
    · omega
termination_by left s
decreasing_by exact decr

/-- A timer that was armed had room. -/
theorem armed_room {x : Source} {s t : Sender} {reserved : Bool} {tm : Option image.TcpTimerState} (v : Valid s)
    (run : scalar.tcp.arm x s reserved = ok (.Ok tm, t)) :
    CanArm s reserved → s.timer_generation.val < word ∧ x.now.val + s.rto_ns.val ≤ word := by
  intro can
  have gen : s.timer_generation.val < word := by
    by_contra full
    have := generation_overflow x s reserved v can (by
      have := s.timer_generation.hBounds
      unfold word TcpStream.word at full ⊢; scalar_tac)
    rw [this] at run; simp at run
  refine ⟨gen, ?_⟩
  by_contra late
  obtain ⟨_, bad, _⟩ := time_overflow x s reserved v can gen (Nat.not_le.mp late)
  rw [bad] at run; simp at run

/-- What a plan that was made went through. -/
structure Parts (x : Source) (g : Gen) (s : Sender) (cursor sourced : U64) (r : Retry) (enable reserved : Bool) : Prop where
  parts : ∃ u c q v c' a' b ps tm t src, Began x s cursor r u c q ∧
    fillCall x enable u c g.packets_emitted q = ok (.Ok (), v, c', a', b, ps) ∧
    scalar.tcp.arm x v reserved = ok (.Ok tm, t) ∧
    scalar.tcp.add x.node sourced (UScalar.cast .U64 ps.len) = ok (.Ok src)
  retried : r ≠ none → cursor.val + 1 ≤ word ∧ TcpHost.payload x.node.val x.nodes.val cursor.val ≤ word

/-- The steps of `prepare` after a plan without new data. -/
macro "no_fill" run:ident last:ident began:ident retried:term : tactic => `(tactic| (
  obtain ⟨⟨r1, t⟩, armed, $run⟩ := bound $run
  cases r1 with
  | Err e => simp at $run:ident
  | Ok tm =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, lift] at $run:ident
  obtain ⟨_, _, $run⟩ := bound $run
  obtain ⟨_, _, $run⟩ := bound $run
  obtain ⟨r2, conv, $run⟩ := bound $run
  obtain ⟨r3, sum, $run⟩ := bound $run
  cases r3 with
  | Err e => simp at $run:ident
  | Ok src => exact $last $began rfl armed conv sum $retried))

/-- The new status of the sender does not touch the packets. -/
private theorem same_packets {A B C D E F W : Type} {reserved : Bool} {a : A} {b : B} {c : C} {d : D} {e e' : E} {f : W → E}
    {w : Result W} {ps ps' : F} {a' b' c' d'}
    (run : (if reserved = true then ok (a, b, e, c, d, ps) else do let gs ← w; ok (a, b, f gs, c, d, ps)) =
      ok (a', b', e', c', d', ps')) : ps' = ps := by
  cases reserved with
  | true => simp at run; exact run.2.2.2.2.2.symm
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨_, _, run⟩ := bound run
    simp at run; exact run.2.2.2.2.2.symm

/-- The steps of `prepare` that fill the window. -/
macro "with_fill" run:ident last:ident began:ident retried:term : tactic => `(tactic| (
  obtain ⟨⟨r0, v, c', a', b, ps⟩, filled, $run⟩ := bound $run
  cases r0 with
  | Err e => simp at $run:ident
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at $run:ident
  obtain ⟨⟨r1, t⟩, armed, $run⟩ := bound $run
  cases r1 with
  | Err e => simp at $run:ident
  | Ok tm =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, lift] at $run:ident
  obtain ⟨⟨_, _, _, _, _, ps'⟩, kept, $run⟩ := bound $run
  have eq : ps' = ps := same_packets kept
  rw [eq] at $run:ident
  obtain ⟨_, _, $run⟩ := bound $run
  obtain ⟨r2, conv, $run⟩ := bound $run
  obtain ⟨r3, sum, $run⟩ := bound $run
  cases r3 with
  | Err e => simp at $run:ident
  | Ok src => exact $last $began filled armed conv sum $retried))

/-- The id that a successful allocation gives. -/
private theorem numbered {node : event.NodeId} {nodes cursor c : U64} {id : event.PayloadId}
    (run : scalar.tcp.allocate node nodes cursor = ok (.Ok id, c)) :
    id.val = TcpHost.payload node.val nodes.val cursor.val ∧ c.val = cursor.val + 1 := by
  obtain ⟨made, next⟩ := DispatchProof.TcpMade.allocated run
  have spec := EventProof.from_node_sequence_refines node nodes cursor
  rw [made] at spec
  dsimp only at spec
  split at spec
  · obtain ⟨_, eq, value⟩ := spec
    simp only [ok.injEq, Option.some.injEq] at eq
    exact ⟨eq ▸ value, next⟩
  · simp at spec

theorem parts {x : Source} {g g' : Gen} {s : Sender} {cursor sourced cursor' sourced' : U64} {r : Retry}
    {enable reserved : Bool} {plan : scalar.TcpSendPlan} (kind : g.kind = .Tcp s) (bytes : g.bytes_emitted = s.next_sequence)
    (inside : ∀ p ∈ r, p.1.val < s.total_bytes.val)
    (run : scalar.tcp.prepare x g cursor sourced r enable reserved = ok (.Ok plan, g', cursor', sourced')) :
    Parts x g s cursor sourced r enable reserved := by
  have size : ∀ (ps : Packets) (r2 : _),
      U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from ps.len = ok r2 →
      core.result.Result.unwrap_or r2 core.num.U64.MAX = UScalar.cast .U64 ps.len := by
    intro ps r2 conv
    simp only [RustTime.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift, bind_ok, ok.injEq] at conv
    subst conv
    simp [core.result.Result.unwrap_or]
  -- The steps after the window, for each of the four branches.
  have last : ∀ {u : Sender} {c : U64} {q : Packets} {v : Sender} {c' a' b : U64} {ps : Packets}
      {tm : Option image.TcpTimerState} {t : Sender} {r2} {src : U64},
      Began x s cursor r u c q → fillCall x enable u c g.packets_emitted q = ok (.Ok (), v, c', a', b, ps) →
      scalar.tcp.arm x v reserved = ok (.Ok tm, t) →
      U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from ps.len = ok r2 →
      scalar.tcp.add x.node sourced (core.result.Result.unwrap_or r2 core.num.U64.MAX) = ok (.Ok src) →
      (r ≠ none → cursor.val + 1 ≤ word ∧ TcpHost.payload x.node.val x.nodes.val cursor.val ≤ word) →
      Parts x g s cursor sourced r enable reserved := fun began filled armed conv sum retried =>
    ⟨⟨_, _, _, _, _, _, _, _, _, _, _, began, filled, armed, size _ _ conv ▸ sum⟩, retried⟩
  unfold scalar.tcp.prepare at run
  simp only [kind, bytes] at run
  cases r with
  | none =>
    have began : Began x s cursor none s cursor (alloc.vec.Vec.new _) := .skip
    cases enable with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      no_fill run last began (absurd rfl)
    | true =>
      simp only [ite_true] at run
      with_fill run last began (absurd rfl)
  | some p =>
    obtain ⟨k, n⟩ := p
    have less := inside (k, n) rfl
    simp only [uncurry, ite_eq_left ((UScalar.lt_equiv k s.total_bytes).mpr less)] at run
    obtain ⟨⟨r0, c⟩, alloc, run⟩ := bound run
    cases r0 with
    | Err e => simp at run
    | Ok id =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, (segment_eq x id k n true).1] at run
    obtain ⟨q, push, run⟩ := bound run
    obtain ⟨label, cv⟩ := numbered alloc
    have began : Began x s cursor (some (k, n)) (resent s id) c q :=
      .retry k n id c q less alloc label cv push (by rw [CollectiveProof.push_inv _ _ _ push]; simp)
    cases enable with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      no_fill run last began (fun _ => issued alloc)
    | true =>
      simp only [ite_true] at run
      with_fill run last began (fun _ => issued alloc)

/-- **A plan that was made is the plan of the specification.** The call sends the retry and, if
    asked, the whole window, and it arms the timer as the specification says. -/
theorem planned_spec {x : Source} {g g' : Gen} {s : Sender} {cursor sourced cursor' sourced' : U64} {r : Retry}
    {enable reserved : Bool} {plan : scalar.TcpSendPlan} (kind : g.kind = .Tcp s) (bytes : g.bytes_emitted = s.next_sequence)
    (valid : Valid s) (gap : ∀ p ∈ r, Gap s p.1)
    (run : scalar.tcp.prepare x g cursor sourced r enable reserved = ok (.Ok plan, g', cursor', sourced')) :
    ∃ t emitted, BatchResult x s cursor g.packets_emitted r enable t cursor' emitted plan.packets ∧
      plan.timer.map clock = install x t reserved ∧ g' = planned g (armed t plan.timer) emitted reserved ∧
      Valid (armed t plan.timer) ∧ sourced'.val = sourced.val + attempts s r enable := by
  have inside : ∀ p ∈ r, p.1.val < s.total_bytes.val := fun p mem => by
    obtain ⟨eq, less⟩ := gap p mem
    rw [eq]; exact Nat.lt_of_lt_of_le less valid.sent
  obtain ⟨⟨u, c, q, v, c', a', b, ps, tm, t, src, began, filled, arms, sum⟩, retried⟩ := parts kind bytes inside run
  have validU : Valid u ∧ chosen enable u = chosen enable s := by
    cases began with
    | skip => exact ⟨valid, rfl⟩
    | retry => exact ⟨⟨valid.ack, valid.sent, valid.flight, valid.mss, valid.control⟩, rfl⟩
  obtain ⟨ids, cap, space⟩ := filled_room validU.1 filled
  obtain ⟨v', c'', a'', q', ds, filled', out, sent⟩ := fill x enable u c g.packets_emitted q validU.1 ids cap space
  have eq := same (filled.symm.trans filled')
  simp only [Prod.mk.injEq, true_and] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  have batch := finished began out sent
  have can := need batch (reserved := reserved)
  have clocks := armed_room batch.valid arms
  have gen : v.timer_generation = s.timer_generation := by rw [batch.frame]; rfl
  have rto : v.rto_ns = s.rto_ns := by rw [batch.frame]; rfl
  rw [gen, rto, can] at clocks
  rw [validU.2] at ids cap space
  have idsS : Space x.node x.nodes cursor (attempts s r enable) ∧ attempts s r enable ≤ Usize.max := by
    cases began with
    | skip =>
      refine ⟨by simpa [attempts] using ids, ?_⟩
      simp only [attempts, Option.toList_none, List.length_nil]; omega
    | retry k n id c q lt alloc label cv push qv =>
      obtain ⟨_, label'⟩ := retried (by simp)
      have cost : attempts s (some (k, n)) enable = (chosen enable s).length + 1 := by simp [attempts, Nat.add_comm]
      rw [cost]
      refine ⟨widen label' cv ids, ?_⟩
      rw [qv, List.length_singleton] at space; omega
  have total : sourced.val + attempts s r enable ≤ word := by
    have := added sum
    rw [plan_size, batch_count batch] at this
    have := src.hBounds
    unfold word TcpStream.word; scalar_tac
  obtain ⟨t2, tm2, c2, a2, src2, ps2, run2, batch2, timer, valid2, more, _⟩ :=
    TcpProof.Host.prepare x g s cursor sourced r enable reserved kind bytes valid gap idsS.1 idsS.2
      (by exact cap) total (fun need => (clocks need).1) (fun need => (clocks need).2)
  have eq := same (run.symm.trans run2)
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  exact ⟨t2, a2, batch2, timer, rfl, valid2, more⟩

end DispatchProof.TcpPrepared
