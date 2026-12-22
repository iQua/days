import Proof.RoundRobin.State
import Proof.RoundRobin.DrrRun
import Proof.RoundRobin.WrrRun

/-! The scheduler's choice is independent of the physical post-state.
DRR can still lose its residual grant when the selected packet leaves. -/

namespace RoundProof

open Aeneas Aeneas.Std Result LeanGuard.Days.Semantics
open Aeneas.Std.alloc.vec (Vec)
open RustTime.image RustTime.scalar RustTime.model

def retained (kind : RoundSpec.Kind) (q d : Vec U64) (u : U64)
    (x : Packet) (waiting : List Packet) : List Nat :=
  match kind with
  | .wrr => values d
  | .drr =>
    if Drr.nonempty q.len.val u.val x waiting then values d else (values d).set u.val 0

def afterDrain (kind : RoundSpec.Kind) (q d : Vec U64) (u : U64)
    (x : Packet) (waiting : List Packet) : RoundSpec.State :=
  ⟨kind, values q, u.val, retained kind q d u x waiting⟩

def Drainable (kind : RoundSpec.Kind) (q d : Vec U64) (u : U64) : Prop :=
  kind = .drr → u.val < q.len.val ∧ d.len.val = q.len.val

theorem select_idle {Fair : Type} (scheduler : SchedulerKind Fair)
    (xs : Slice PacketDescriptor) (node : U64) (empty : xs.val = []) :
    scheduler_select_position scheduler xs node = ok (.Ok none, scheduler) := by
  simp [scheduler_select_position, core.slice.Slice.is_empty, Slice.length, empty]

theorem select_reject (Fair : Type) (kind : RoundSpec.Kind) (q d : Vec U64) (u node : U64)
    (xs : Slice PacketDescriptor) (live : xs.val ≠ []) (bad : ¬Shape q d u) :
    scheduler_select_position (wrap Fair kind q d u) xs node =
      ok (.Err (.InvalidSchedulerState node), wrap Fair kind q d u) := by
  cases kind <;> simp [scheduler_select_position, core.slice.Slice.is_empty, Slice.length, live,
    wrap, round_robin.drr, round_robin.wrr, guard_reject bad]

private theorem reconcile (s : Drr.State) (v : Nat) (p : Packet) (waiting : List Packet) :
    Drr.finish s waiting v p (Drr.paid s v) =
      (p, v % s.count,
        if Drr.nonempty s.count (v % s.count) p waiting then Drr.debited s v p
        else (Drr.debited s v p).set (v % s.count) 0, v - s.cursor) := by
  unfold Drr.finish Drr.debited
  split <;> rename_i h <;> simp [h, List.set_set]

/-- The admitted frame envelope bounds the largest grant, even when a
shorter packet of the same class bypasses the one which earned it. -/
def Capacity (kind : RoundSpec.Kind) (q d : Vec U64) (u : U64) (xs : Slice PacketDescriptor) : Prop :=
  kind = .drr → Drr.Room (Drr.initial (values q) (values d) u.val (xs.val.map packet))

private theorem either
    (Fair : Type) (kind : RoundSpec.Kind) (q d : Vec U64) (u node : U64)
    (xs : Slice PacketDescriptor) (live : xs.val ≠ []) (wf : Shape q d u)
    (possible : Capacity kind q d u xs ∨
      ∃ out s, scheduler_select_position (wrap Fair kind q d u) xs node = ok (.Ok out, s)) :
    ∃ rank steps x d' u',
      scheduler_select_position (wrap Fair kind q d u) xs node =
        ok (.Ok (some (rank, steps)), wrap Fair kind q d' u') ∧
      xs.val[rank.val]? = some x ∧ Drainable kind q d' u' ∧
      ∀ waiting, RoundSpec.choose (profile kind q d u) waiting (xs.val.map packet) =
        .ok (some ⟨packet x, afterDrain kind q d' u' (packet x) waiting, steps.val⟩) := by
  have empty : (xs.val.map packet).isEmpty = false := by simp [live]
  cases kind with
  | wrr =>
    obtain ⟨rank, x, ⟨w, sent, cursor⟩, run, rfl, pos, model⟩ :=
      Wrr.wrr_refines q d u node xs wf live
    refine ⟨rank, 0#u128, x, sent, cursor, ?_, pos, by simp [Drainable], ?_⟩
    · simp [scheduler_select_position, core.slice.Slice.is_empty, Slice.length, live, wrap, run]
    intro waiting
    simp only [RoundSpec.choose, empty, Bool.false_eq_true, ↓reduceIte, profile,
      model, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  | drr =>
    let s := Drr.initial (values q) (values d) u.val (xs.val.map packet)
    obtain ⟨v, p, first, answer⟩ := Drr.drr_refines q d u node xs wf live
    have valid : Drr.Valid s := Drr.valid_initial _ _ _ _ wf
    have fixed : q.len.val = s.count := (length_eq q).symm
    have width : s.credit.size = s.count := by simpa [s, Drr.initial] using wf.2.1
    have small : ∀ i, i < s.count → s.credit[i]! < 2^64 := by
      intro i lt
      apply values_fit d
      rw [← length_eq, wf.2.1]
      exact lt
    rcases answer with ⟨safe, rank, steps, x, ⟨w, credit, cursor⟩, run, pos, rfl, skipped,
        shares, winner, debit⟩ | ⟨overflow, run⟩
    · change w = q at shares
      subst w
      change cursor.val = v % s.count at winner
      change values credit = Drr.debited s v (packet x) at debit
      refine ⟨rank, steps, x, credit, cursor, ?_, pos, ?_, ?_⟩
      · simp [scheduler_select_position, core.slice.Slice.is_empty, Slice.length, live, wrap, run]
      · intro _
        refine ⟨by rw [winner, fixed]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1), ?_⟩
        rw [← length_eq, debit, Drr.debited, _root_.Array.length_toList, _root_.Array.size_set!,
          Drr.paid_size, width, fixed]
      intro waiting
      have model := Drr.decompose 0 (values q) (values d) u.val waiting (xs.val.map packet) wf
      rw [Drr.service_result 0 waiting valid small first, Drr.served, ite_eq_left safe, reconcile] at model
      simp only [RoundSpec.choose, empty, Bool.false_eq_true, ↓reduceIte, profile, model,
        Bind.bind, Except.bind, Pure.pure, Except.pure, afterDrain, retained, fixed, winner,
        debit, skipped]
      rfl
    · rcases possible with room | ⟨out, after, ran⟩
      · exact (overflow (Drr.fits_of_room (room rfl) small v)).elim
      · obtain ⟨kept, run⟩ := run
        simp [scheduler_select_position, core.slice.Slice.is_empty, Slice.length, live, wrap, run] at ran

/-- Under the admitted envelope a selection succeeds and is the specification's. -/
theorem scheduler_select_position_refines
    (Fair : Type) (kind : RoundSpec.Kind) (q d : Vec U64) (u node : U64)
    (xs : Slice PacketDescriptor) (live : xs.val ≠ []) (wf : Shape q d u)
    (room : Capacity kind q d u xs) :
    ∃ rank steps x d' u',
      scheduler_select_position (wrap Fair kind q d u) xs node =
        ok (.Ok (some (rank, steps)), wrap Fair kind q d' u') ∧
      xs.val[rank.val]? = some x ∧ Drainable kind q d' u' ∧
      ∀ waiting, RoundSpec.choose (profile kind q d u) waiting (xs.val.map packet) =
        .ok (some ⟨packet x, afterDrain kind q d' u' (packet x) waiting, steps.val⟩) :=
  either Fair kind q d u node xs live wf (.inl room)

/-- A selection that succeeded is the specification's, and leaves the scheduler
    that the drain finishes. The success implies the shape of the state and that
    no balance overflowed. -/
theorem scheduler_select_position_left {Fair : Type} {kind : RoundSpec.Kind} {q d : Vec U64} {u node : U64}
    {xs : Slice PacketDescriptor} {out : Option (Usize × U128)} {after : SchedulerKind Fair}
    (live : xs.val ≠ [])
    (ran : scheduler_select_position (wrap Fair kind q d u) xs node = ok (.Ok out, after)) :
    ∃ rank steps x d' u', out = some (rank, steps) ∧ after = wrap Fair kind q d' u' ∧
      xs.val[rank.val]? = some x ∧ Drainable kind q d' u' ∧
      ∀ waiting, RoundSpec.choose (profile kind q d u) waiting (xs.val.map packet) =
        .ok (some ⟨packet x, afterDrain kind q d' u' (packet x) waiting, steps.val⟩) := by
  have wf : Shape q d u := by
    by_contra bad
    rw [select_reject Fair kind q d u node xs live bad] at ran
    simp at ran
  obtain ⟨rank, steps, x, d', u', run, pos, drains, spec⟩ :=
    either Fair kind q d u node xs live wf (.inr ⟨out, after, ran⟩)
  rw [run] at ran
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at ran
  exact ⟨rank, steps, x, d', u', ran.1.symm, ran.2.symm, pos, drains, spec⟩

/-- A selection that succeeded is the specification's. -/
theorem scheduler_select_position_ran {Fair : Type} {kind : RoundSpec.Kind} {q d : Vec U64} {u node : U64}
    {xs : Slice PacketDescriptor} {out : Option (Usize × U128)} {after : SchedulerKind Fair}
    (live : xs.val ≠ [])
    (ran : scheduler_select_position (wrap Fair kind q d u) xs node = ok (.Ok out, after)) :
    ∃ rank steps x, out = some (rank, steps) ∧ xs.val[rank.val]? = some x ∧
      ∀ waiting, ∃ next skipped, RoundSpec.choose (profile kind q d u) waiting (xs.val.map packet) =
        .ok (some ⟨packet x, next, skipped⟩) := by
  obtain ⟨rank, steps, x, _, _, some', _, pos, _, spec⟩ := scheduler_select_position_left live ran
  exact ⟨rank, steps, x, some', pos, fun waiting => ⟨_, _, spec waiting⟩⟩

end RoundProof
