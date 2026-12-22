import Proof.Tcp.Status

/-! Relate the sender's stored reservation to the one-use opening counted
by the runtime proof. A scheduled packet keeps its offset and size even
through a retry. An unreleased stage can have no controller input. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger

set_option maxHeartbeats 750000

structure Holding (g : Gen) (s : Sender) (held : Bool) : Prop where
  scheduled : Admit.scheduled g.next_emission.status → held
  stage : held ≠ Admit.scheduled g.next_emission.status → s.next_sequence = 0#u64
  off : held → s.active_timer = none
  unsent : held → s.next_sequence.val < s.total_bytes.val

variable {g : Gen} {s t : Sender} {held : Bool}

theorem StatusCheck.holding {a : Admit.Acks} (h : StatusCheck g s a held)
    (positive : 0 < s.total_bytes.val) : Holding g s held := by
  have zero := fun diff => (h.before_start diff).1.2.2.2.1
  refine ⟨h.entry.reserved,zero,?_,?_⟩
  · cases h with
    | scheduled _ off => exact fun _ => off
    | stage eq call =>
      have p := (StatusCheck.stage eq call).before_start (by rw [eq]; decide)
      exact fun _ => p.1.2.2.2.2.2.2.2.2.2.2.1
    | live | finished => simp
  · cases h with
    | scheduled _ _ lt => exact fun _ => lt
    | stage eq => rw [zero (by rw [eq]; decide)]; exact fun _ => positive
    | live | finished => simp

theorem Holding.feedback (pre : Holding g s held) {a : Action} {h : AckHeader} {now : U64}
    (p : ActionResult s t a now.val (onAck s h now)) (n : U64) :
    Holding (stored (arrived g n) t) t held ∧
    request a (Admit.scheduled g.next_emission.status) = request a held ∧
    reservedSize t (stored (arrived g n) t).next_emission = reservedSize s g.next_emission := by
  refine ⟨⟨pre.scheduled,fun diff => p.frame.next.trans (pre.stage diff),
    fun h => by simp only [p.timer,pre.off h,ite_self],
    fun h => by rw [p.frame.next,p.frame.total]; exact pre.unsent h⟩,
    Runtime.request_held p _ pre.stage, ?_⟩
  change reservedSize t g.next_emission = _
  simp only [reservedSize,left,p.frame.total,p.frame.next,p.frame.mss]

theorem Holding.start (pre : Holding g s true) (v : Valid s) (time : Timed s)
    (blocked : Admit.scheduled g.next_emission.status = false) (now : ℕ) :
    s.next_sequence = 0#u64 ∧ reservedSize s g.next_emission = none ∧
    Runtime.Move now .start (Runtime.point s true) (Runtime.finish now s true false)
      (chosen true s).length (Runtime.wants s true false).toNat := by
  exact ⟨pre.stage (by simp [blocked]), by simp [reservedSize,blocked],
    Runtime.start_move v time (lt_of_le_of_lt v.ack (pre.unsent rfl)) (pre.off rfl) now⟩

theorem Holding.initial (pre : Holding g s held) (v : Valid s) (time : Timed s)
    (p : Packet) (hd : Header) (now n f a : U64) (res : reservation g s p hd now)
    (valid : Valid (advance s n f p.id)) (seq : n.val = s.next_sequence.val + size p)
    (len : size p = min s.mss_bytes.val (left s)) :
    let t := advance s n f p.id
    let next := stored (blocked g a n) t
    Holding next t false ∧ Timed t ∧ next.bytes_emitted = t.next_sequence ∧
    reservedSize t next.next_emission = none ∧
    Runtime.Move now.val .start (Runtime.point s held) (Runtime.finish now.val t true false)
      (1 + (chosen true t).length) (Runtime.wants t true false).toNat := by
  have yes := pre.scheduled res.1
  subst held
  refine ⟨⟨fun h => h, fun diff => (diff rfl).elim,by simp,by simp⟩,time.advance _ _ _ (by omega),rfl,rfl,?_⟩
  exact Runtime.reserved_move v time (pre.off rfl) _ _ _ valid (by rw [seq,len]) (pre.unsent rfl) _

theorem Holding.hit (pre : Holding g s held) (kind : g.kind = .Tcp s)
    {g' : Gen} {node : Node} {e : Expiry} {r : Hit} (p : LossResult g node e r g')
    (bytes : g.bytes_emitted = s.next_sequence) :
    held = false ∧ reservedSize s g.next_emission = none ∧
    ∀ t, g'.kind = .Tcp t → Holding g' t false ∧ g'.bytes_emitted = t.next_sequence ∧
      reservedSize t g'.next_emission = none := by
  obtain ⟨u,tm,c,rto,k,live,_,_,_,rfl,_⟩ := p.effect
  rw [kind, image.FlowGeneratorKind.Tcp.injEq] at k
  subst u
  have off : held = false := Bool.eq_false_iff.mpr (fun h => by rw [pre.off h] at live; cases live)
  have no : Admit.scheduled g.next_emission.status = false := Bool.eq_false_iff.mpr
    (fun h => by have := pre.scheduled h; simp [off] at this)
  refine ⟨off,by simp [reservedSize,no],?_⟩
  intro t eq
  cases image.FlowGeneratorKind.Tcp.inj eq
  exact ⟨⟨fun h => by rw [no] at h; contradiction, fun diff => (diff no.symm).elim,
    by simp, by simp⟩,bytes,by change reservedSize _ g.next_emission = _; simp [reservedSize,no]⟩

theorem Holding.release (pre : Holding g s true)
    (blocked : Admit.scheduled g.next_emission.status = false) :
    Holding g s false ∧ s.next_sequence = 0#u64 :=
  ⟨⟨fun h => blocked.symm.trans h, fun diff => (diff blocked.symm).elim,by simp,by simp⟩,
    pre.stage (by simp [blocked])⟩

/-- After a successful plan, the retained ledger slot is exactly the
slot of the written generator. A reserved retry cannot move the frontier. -/
theorem Holding.planned (pre : Holding g s held) {x : Source} {cursor count c a : U64}
    {r : Retry} {fill : Bool} {ps : Packets} {tm : Option Timer}
    (b : BatchResult x s cursor count r fill t c a ps)
    (noFill : held → fill = false)
    (installed : tm.map clock = install x t held) :
    let u := armed t tm
    let next := Host.planned g u a held
    Holding next u held ∧ next.bytes_emitted = u.next_sequence ∧
      reservedSize u next.next_emission = reservedSize s g.next_emission ∧
      (held → next.next_emission = g.next_emission ∧ u.next_sequence = s.next_sequence) := by
  cases held with
  | false =>
    have no : Admit.scheduled g.next_emission.status = false :=
      Bool.eq_false_iff.mpr (fun h => by have := pre.scheduled h; contradiction)
    generalize armed t tm = u
    have done : Admit.scheduled (emission g u false).status = false := by
      simp only [emission,Bool.false_eq_true,↓reduceIte]
      split <;> rfl
    refine ⟨⟨fun h => done.symm.trans h,fun diff => (diff done.symm).elim,by simp,by simp⟩,
      rfl,?_,by simp⟩
    change reservedSize u (emission g u false) = _
    simp [reservedSize,done,no]
  | true =>
    have same := b.seq
    simp only [noFill rfl,chosen,Bool.false_eq_true,↓reduceIte,List.sum_nil,Nat.add_zero] at same
    have eq := UScalar.eq_of_val_eq same
    have frame := b.frame
    have rest : t.total_bytes = s.total_bytes ∧ t.active_timer = s.active_timer ∧
        t.mss_bytes = s.mss_bytes := by rw [frame]; exact ⟨rfl,rfl,rfl⟩
    have empty : tm = none := by simpa [install,installation] using installed
    subst tm
    refine ⟨⟨fun _ => rfl,fun diff => eq.trans (pre.stage diff),
      fun _ => rest.2.1.trans (pre.off rfl),fun _ => ?_⟩,rfl,?_,fun _ => ⟨rfl,eq⟩⟩
    · change t.next_sequence.val < t.total_bytes.val
      rw [eq,rest.1]
      exact pre.unsent rfl
    · change reservedSize t g.next_emission = _
      simp only [reservedSize,left,rest.2.2,rest.1,eq]

end TcpProof.Host
