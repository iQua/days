import Proof.Wfq.Service

/-! Active means physically resident. A packet in service still counts.
This is independent of the fluid backlog used to advance virtual time. -/
namespace WfqProof

open WfqSpec LeanGuard.Days.Semantics

/-- The immutable descriptor inventory supplies each payload's class. -/
def Accounted (classOf : Nat → Nat) (p : Port) : Prop :=
  ∀ c, p.clock.activePackets.getD c 0 =
    ((p.waiting ++ p.serving.toList).filter (fun k => classOf k == c)).length

variable {classOf : Nat → Nat} {p p' : Port} {x : Packet} {rate now : Nat}

theorem Accounted.fresh (classOf : Nat → Nat) (weights : List Nat) :
    Accounted classOf (WfqSpec.fresh weights) := by
  intro c
  simp [WfqSpec.fresh, Wfq.initial, List.getD, List.getElem?_replicate]
  split <;> rfl

theorem Accounted.room (h : Accounted classOf p) (c : Nat) {limit : Nat}
    (short : p.waiting.length + p.serving.toList.length < limit) :
    p.clock.activePackets.getD c 0 < limit := by
  rw [h c]
  exact (List.length_filter_le _ _).trans_lt (by simpa using short)

theorem Accounted.positive (h : Accounted classOf p) (busy : p.serving = some x.id)
    (same : classOf x.id = packetClass x p.weights.length) :
    0 < p.clock.activePackets.getD (packetClass x p.weights.length) 0 := by
  rw [h _, busy]
  simp [List.filter_append, same]

theorem Accounted.select (h : Accounted classOf p) (disc : Disciplined p)
    (free : p.serving = none) (eligible : Nat → Bool) :
    Accounted classOf (WfqSpec.select p eligible) := by
  rw [WfqSpec.select, eligible_head disc.ordered]
  cases pick : (p.waiting.filter eligible).head? with
  | none => exact h
  | some id =>
    have mem := (List.mem_filter.mp (List.mem_of_mem_head? pick)).1
    have perm : (p.waiting ++ p.serving.toList).Perm (p.waiting.erase id ++ [id]) := by
      rw [free, Option.toList_none, List.append_nil]
      exact (List.perm_append_comm.trans (List.perm_cons_erase mem).symm).symm
    intro c
    exact (h c).trans (perm.filter _).length_eq

theorem Accounted.enqueued (h : Accounted classOf p)
    (same : classOf x.id = packetClass x p.weights.length)
    (fits : classOf x.id < p.clock.activePackets.length)
    {start finish : Rat}
    (step : enqueue p rate now x = .ok (p', start, finish)) : Accounted classOf p' := by
  by_cases time : p.clock.lastUpdatedNs ≤ now
  · by_cases pos : 0 < p.weights.getD (classOf x.id) 0
    · simp only [enqueue, Wfq.enqueue, ← same, LeanGuard.Shared.require, time, pos,
        decide_true, ite_true, Bind.bind, Except.bind, Pure.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl⟩ := step
      intro c
      have perm (f : Rat) :=
        (((List.perm_insertIdx x.id p.waiting
          (show rank p.tags p.waiting f ≤ p.waiting.length from List.findIdx_le_length)).append_right
          p.serving.toList).filter (fun k => classOf k == c)).length_eq
      dsimp only
      rw [perm]
      by_cases eq : classOf x.id = c
      · subst c
        rw [List.getD, List.getElem?_set_self fits, Option.getD_some, h _]
        simp
      · rw [List.getD, List.getElem?_set_ne eq]
        simpa [eq, List.getD] using h c
    · unfold List.getD at pos
      simp [enqueue, Wfq.enqueue, ← same, LeanGuard.Shared.require, time, pos,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at step
  · simp [enqueue, Wfq.enqueue, LeanGuard.Shared.require, time,
      Bind.bind, Except.bind] at step

theorem Accounted.complete (h : Accounted classOf p) (busy : p.serving = some x.id)
    (same : classOf x.id = packetClass x p.weights.length)
    (fits : classOf x.id < p.clock.activePackets.length)
    (step : WfqSpec.complete p rate now x = .ok p') : Accounted classOf p' := by
  have pos := h.positive busy same
  by_cases time : p.clock.lastUpdatedNs ≤ now
  · have after : ∀ c,
        (p.clock.activePackets.set (classOf x.id)
          (p.clock.activePackets.getD (classOf x.id) 0 - 1)).getD c 0 =
        (p.waiting.filter (fun k => classOf k == c)).length := by
      intro c
      have before := h c
      rw [busy, Option.toList_some, List.filter_append] at before
      by_cases eq : classOf x.id = c
      · subst c
        rw [List.getD, List.getElem?_set_self fits, Option.getD_some, before]
        simp
      · rw [List.getD, List.getElem?_set_ne eq]
        simpa [eq, List.getD] using before
    simp only [WfqSpec.complete, busy, beq_self_eq_true, ite_true, Wfq.complete,
      LeanGuard.Shared.require, time, gt_iff_lt, pos, decide_true, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at step
    cases idle : (p.clock.activePackets.set (packetClass x p.weights.length)
        (p.clock.activePackets.getD (packetClass x p.weights.length) 0 - 1)).all
        (fun n => decide (n = 0)) <;>
      simp only [idle, Bool.false_eq_true, ite_false, ite_true, Except.ok.injEq] at step <;>
      subst p' <;>
      simpa only [Accounted, Option.toList_none, List.append_nil, same] using after
  · simp [WfqSpec.complete, busy, Wfq.complete, LeanGuard.Shared.require, time,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at step

end WfqProof
