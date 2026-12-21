import Proof.Fel.Select
import Proof.Fel.Promote

/-! # Delayed duplicate diagnostics in the extracted pop

Shape permits arbitrary repeated keys. In particular heapifying a drained
vector may put either of two equal-key occurrences first.
-/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} (c : Store H M) (m : Mark) (ops : Storage H M)

def Reports (reply : PopReply) (k : EventKey) : Prop :=
  ∃ raw, reply = .Err (.DuplicateEventKey raw) ∧ key raw = k

theorem heads_error (q : Layout) (h : H) (t : M) (xs : List Event)
    (shape : Shape (joined c m q h t)) (ready : Ready (joined c m q h t))
    (perm : (joined c m q h t).contents.Perm xs) :
    ∃ reply h' t', fel.pop_heads c.heap c.map h t = ok (reply, h', t') ∧
      ∀ k, Reports reply k ↔ RepeatedMinimum xs k := by
  obtain ⟨item, h', t', take, chosen, _⟩ := take_min c m q h t
  refine ⟨_, h', t', check_heads c m q h h' t t' item take, ?_⟩
  have spec := choose_spec shape ready
  rw [chosen] at spec
  intro k
  cases item with
  | none =>
    have empty : xs = [] := List.Perm.eq_nil (by rw [← spec.1]; exact perm.symm)
    simp [Reports, checked, RepeatedMinimum, empty]
  | some a =>
    have pick : Choice (joined c m q h t) (project m a) (joined c m q h' t') := spec
    rw [← pick.error perm, duplicate_heads pick]
    simp only [Reports, checked, project_key]
    split <;> rename_i dup <;> simp only [dup] <;> simp

/-- A duplicate deeper in the queue does not trigger this call. Only the
    full minimum key matters, including after a radix pull. -/
theorem pop_error_iff (scan : BitScan ops) (s : Queue H M) (q : Layout)
    (view : c.view m s q) (shape : Shape q) (size : q.contents.length ≤ Usize.max)
    (move : Movement c m ops s q) (k : EventKey) :
    (∃ raw out, fel.ScalarFutureEvents.pop_hot c.heap c.map ops s =
      ok (.Err (.DuplicateEventKey raw), out) ∧ key raw = k) ↔ RepeatedMinimum q.contents k := by
  suffices ∃ reply out, fel.ScalarFutureEvents.pop_hot c.heap c.map ops s = ok (reply, out) ∧
      (Reports reply k ↔ RepeatedMinimum q.contents k) by
    obtain ⟨reply, out, call, result⟩ := this
    rw [call, ← result]
    simp [Reports]
  cases s with
  | Small s =>
    change q = c.small m s at view
    subst q
    obtain ⟨reply,h,t,run,error⟩ := heads_error c m (c.small m s) s.heap s.timers _ shape
      (.inr (.inl rfl)) (.refl _)
    exact ⟨reply, .Small ⟨h,t⟩, by simp [fel.ScalarFutureEvents.pop_hot,
      fel.FutureEvents.pop_hot, run], error k⟩
  | Radix r =>
    obtain ⟨xs, bins, rfl⟩ := view
    have cap : (c.hs r.current).length ≤ Usize.max := by
      simp only [Store.radix, Layout.contents, List.length_append, List.length_map] at size
      omega
    obtain ⟨mid,ys,_,layout,call⟩ := prepare_pop c m ops scan r xs bins cap shape move
    obtain ⟨sh,pm,_,ready,_⟩ := prepare_shape shape
    obtain ⟨reply,h,t,run,error⟩ := heads_error c m (c.radix m mid ys) mid.current mid.timers _
      (layout.shape sh) (layout.ready ready) (layout.contents.trans pm)
    refine ⟨reply, .Radix { mid with current := h, timers := t }, ?_, error k⟩
    simp [fel.ScalarFutureEvents.pop_hot, call, finish, run]

/-- In particular, a repeated ordinary key is accepted. The very next
    pop diagnoses that key exactly when it is already a minimum. -/
theorem insert_then_pop {A : Type} (alloc : Allocate A H M) (env : A)
    (empty : Allocates c m alloc env) (scan : BitScan ops)
    (s : Queue H M) (q : Layout) (a : Raw) (p : List Event) (view : c.view m s q)
    (good : Rep q p) (lo : q.base ≤ a.key.time_ns.val) (room : p.length < Usize.max)
    (plain : kind a.kind ≠ .retransmissionTimeout) :
    ∃ mid after, fel.ScalarFutureEvents.insert_with c.heap c.map alloc s a env = ok (.Ok (), mid) ∧
      c.view m mid after ∧ Shape after ∧
      (Movement c m ops mid after →
        ((∃ raw out, fel.ScalarFutureEvents.pop_hot c.heap c.map ops mid =
          ok (.Err (.DuplicateEventKey raw), out) ∧ key raw = key a.key) ↔
         key a.key ∈ p.map Event.key ∧ ∀ e ∈ p, key a.key ≤ e.key)) := by
  obtain ⟨mid, after, call, placed, shape, pm⟩ :=
    ordinary_insertion c m alloc env empty s q a p view good lo room plain
  refine ⟨mid, after, call, placed, shape, ?_⟩
  intro move
  have size : after.contents.length ≤ Usize.max := by rw [pm.length_eq]; exact room
  rw [pop_error_iff c m ops scan mid after placed shape size move]
  have ks := pm.map Event.key
  rw [List.map_cons, project_key] at ks
  constructor
  · rintro ⟨⟨rest, dup⟩, first⟩
    exact ⟨(ks.symm.trans dup).cons_inv.symm.subset List.mem_cons_self,
      fun e he => first e (pm.symm.subset (List.mem_cons_of_mem _ he))⟩
  · rintro ⟨hit, lower⟩
    refine ⟨⟨_, ks.trans ((List.perm_cons_erase hit).cons _)⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp (pm.subset hx) with rfl | old
    · exact EventKey.le_refl _
    · exact lower _ old

end FelProof.Live
