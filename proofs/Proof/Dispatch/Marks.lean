import Proof.Dispatch.Replay
import Proof.Dispatch.InRun

/-! # The marks of a proof are not in the queue

`Containers` has a field `marks`: for each event, whether its packet has a congestion mark. The queue of the code does not hold these marks. They are read from the log of the run, so they
exist only after the run. This file shows that no premise about the containers depends on them: neither the blank queue of `promotion_buffers` (`allocates`) nor the size of the queue at a step
(`StorageOK.marked`). -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof

variable {H M A : Type}

/-- What the cache reads of an entry: its bin and its time. -/
def lane (x : Nat × Event) : Nat × Nat := (x.1, x.2.key.timeNs)

/-- The bins of other marks: they have the same events, with other marks. -/
theorem rebinned (m m' : Mark) : ∀ (xs : Entries) (B : Nat → List Raw), (∀ i, ((B i).map (project m)).Perm (bin xs i)) →
    ∃ ys : Entries, ys.map lane = xs.map lane ∧ ∀ i, ((B i).map (project m')).Perm (bin ys i)
  | [], B, bins => ⟨[], rfl, fun i => by
      have : B i = [] := List.map_eq_nil_iff.mp (List.perm_nil.mp (bins i))
      simp [this, bin]⟩
  | (b, e) :: xs, B, bins => by
      have own : bin ((b, e) :: xs) b = e :: bin xs b := by simp [bin]
      have other {i : Nat} (ne : i ≠ b) (e' : Event) (zs : Entries) : bin ((b, e') :: zs) i = bin zs i := by simp [bin, Ne.symm ne]
      obtain ⟨a, mem, rfl⟩ := List.mem_map.mp ((bins b).symm.subset (own ▸ List.mem_cons_self))
      obtain ⟨l, r, parts⟩ := List.append_of_mem mem
      have split : (B b).Perm (a :: (l ++ r)) := parts ▸ List.perm_middle
      obtain ⟨ys, same, bins'⟩ := rebinned m m' xs (Function.update B b (l ++ r)) fun i => by
        by_cases eq : i = b
        · subst eq
          rw [Function.update_self]
          exact List.Perm.cons_inv (((split.map (project m)).symm.trans (bins i)).trans (.of_eq own))
        · rw [Function.update_of_ne eq, ← other eq (project m a) xs]; exact bins i
      refine ⟨(b, project m' a) :: ys, by simp [same, lane, project, wire], fun i => ?_⟩
      by_cases eq : i = b
      · subst eq
        have := bins' i
        rw [Function.update_self] at this
        exact (split.map (project m')).trans ((this.cons _).trans (.of_eq (by simp [bin] : project m' a :: bin ys i = _)))
      · have := bins' i
        rw [Function.update_of_ne eq] at this
        rw [other eq]; exact this

theorem _root_.FelProof.Cached.lanes {c : Cache} {xs ys : Entries} (same : ys.map lane = xs.map lane) (h : Cached c xs) : Cached c ys := by
  have bins (zs : Entries) : zs.map Prod.fst = (zs.map lane).map Prod.fst := by simp [lane]
  have times' (zs : Entries) (i : Nat) : times zs i = ((zs.map lane).filter fun x => x.1 == i).map Prod.snd := by
    simp [times, bin, List.filter_map, lane, Function.comp_def]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [bins, same, ← bins]; exact h.present i
  · rw [cachedMin, times', same, ← times']; exact h.minimum i

/-- **The number of events in the queue does not depend on the marks.** -/
theorem Store.remarked (c : Store H M) (m m' : Mark) {s : Queue H M} {q : Layout} (view : c.view m s q) :
    ∃ q', c.view m' s q' ∧ q'.contents.length = q.contents.length := by
  cases s with
  | Small s => cases view; exact ⟨_, rfl, by simp [Store.small, Layout.contents]⟩
  | Radix r =>
    obtain ⟨xs, placed, rfl⟩ := view
    have long : r.buckets.val.length = 64 := by simp
    obtain ⟨ys, same, bins⟩ := rebinned m m' xs (fun i => (r.buckets.val[i]?).elim [] (·.val)) fun i => by
      by_cases low : i < r.buckets.val.length
      · simpa [List.getElem?_eq_getElem low] using placed.bins i low
      · have none' : bin xs i = [] := by
          refine List.eq_nil_iff_forall_not_mem.mpr fun e mem => low ?_
          have : i < 64 := placed.bound ((mem_bin xs i e).mp mem)
          omega
        simp [List.getElem?_eq_none (Nat.le_of_not_lt low), none']
    refine ⟨_, ⟨ys, ⟨fun i low => ?_, placed.cached.lanes same⟩, rfl⟩, ?_⟩
    · simpa [List.getElem?_eq_getElem low] using bins i
    · have := congrArg List.length same
      simp only [List.length_map] at this
      simp [Store.radix, Layout.contents, this]

/-- **The blank queue of `promotion_buffers` is blank for any marks.** -/
theorem Allocates.marked {c : Store H M} {m : Mark} {alloc : Allocate A H M} {env : A} (h : Allocates c m alloc env) (m' : Mark) : Allocates c m' alloc env := by
  obtain ⟨blank, r, run, floor, heap, timers, bins, cached⟩ := h
  refine ⟨blank, r, run, floor, heap, timers, fun i low => ?_, cached⟩
  have := bins i low
  simp only [bin, List.filter_nil, List.map_nil, List.perm_nil, List.map_eq_nil_iff] at this ⊢
  exact this

end FelProof.Live

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor FelProof FelProof.Live

variable {H M A X Y : Type} {d : Driver A X Y} {q last : Queue H M} {x final : X} {y : Y}

/-- The same containers of the code, with the marks `m`. -/
def Containers.marked (c : Containers H M A) (m : Mark) : Containers H M A := c.remark m (c.empty.marked m)

theorem StorageOK.marked {c : Containers H M A} {visit : Visit H M X} (h : StorageOK c visit) (m : Mark) : StorageOK (c.marked m) visit :=
  ⟨fun layout view => by
    obtain ⟨layout', view', same⟩ := c.store.remarked m c.marks view
    exact same ▸ h.fits layout' view'⟩

/-- **A loop of the serial engine that returned has one log**, for any marks: `drive` returned `Ok`, and `memory` says that the queue had room at each step. -/
theorem driven_log {c : Containers H M A} (ran : execute c d q x y = ok (.Ok (), last, final)) (memory : LiveStorage c d q x y last final) :
    ∃ log, ∀ m, Calls (c.marked m) d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final ∧ ∀ visit ∈ log, StorageOK (c.marked m) visit := by
  obtain ⟨log, calls⟩ := recover c d ran
  exact ⟨log, fun m => ⟨calls.remark, fun visit mem => (memory _ calls visit mem).marked m⟩⟩

end DispatchProof
