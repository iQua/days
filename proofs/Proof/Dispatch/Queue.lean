import Proof.Dispatch.Handler
import Proof.Fel.Select
import Proof.Fel.Pull
import Proof.Fel.Promote

/-! # The Scalar caller's guard, pop, optional retirement and child drain -/

namespace DispatchProof

open DaysExecutor FelProof FelProof.Live RustTime
open Aeneas.Std (U64 Usize)
open Aeneas.Std.Result

variable {H M A : Type}

/-- The same container contracts hold throughout the run. The adapter
    supplies detachment and final installation, leaving the data moves
    and both cache updates to the extracted scatter proof. -/
structure Containers (H M A : Type) where
  store : Store H M
  marks : Mark
  storage : Storage H M
  scan : BitScan storage
  search : Search store.ts
  alloc : Allocate A H M
  env : A
  empty : Allocates store marks alloc env

variable (c : Containers H M A)

/-- Only a hot pop on a radix queue can call the buffer wrapper. -/
def Configured : Queue H M → Prop
  | .Small _ => True
  | .Radix r => ∀ xs, Placed c.marks r xs → Shape (c.store.radix c.marks r xs) →
      PullAdapter c.store c.marks c.storage r xs

def Check (s : Queue H M) (stop : Nat) (cut : Option Nat) (yes : Bool) : Prop :=
  ∃ t, fel.ScalarFutureEvents.peek_min_time_ns c.store.heap c.store.map c.storage s = ok t ∧
    t.any (fun n => within stop cut n.val) = yes

def Pop (s : Queue H M) (a : Raw) (out : Queue H M) : Prop :=
  fel.ScalarFutureEvents.pop_hot c.store.heap c.store.map c.storage s = ok (.Ok (some a), out)

def Retire (s : Queue H M) (request : Option scalar.SupersededTimer) (out : Queue H M) : Prop :=
  match request with
  | none => out = s
  | some t => ∃ a, fel.ScalarFutureEvents.remove_superseded_timer c.search.ops s t =
      ok (.Ok a, out)

/-- One extracted insertion per element of the actual output vector. -/
inductive Drain : Queue H M → List Raw → Queue H M → Prop
  | nil (s) : Drain s [] s
  | cons {s a mid xs out}
      (add : fel.ScalarFutureEvents.insert_with c.store.heap c.store.map c.alloc s a c.env =
        ok (.Ok (), mid))
      (rest : Drain mid xs out) : Drain s (a :: xs) out

theorem Drain.unique {c : Containers H M A} {s left right : Queue H M} {xs : List Raw}
    (h : Drain c s xs left) (other : Drain c s xs right) : left = right := by
  induction h generalizing right with
  | nil => cases other; rfl
  | cons add _ ih =>
    cases other with
    | cons second tail => cases ok_injective (add.symm.trans second); exact ih tail

theorem Retire.unique {c : Containers H M A} {s left right : Queue H M}
    {request : Option scalar.SupersededTimer}
    (h : Retire c s request left) (other : Retire c s request right) : left = right := by
  cases request with
  | none => exact Eq.trans h (Eq.symm other)
  | some t =>
    obtain ⟨_, a⟩ := h
    obtain ⟨_, b⟩ := other
    exact congrArg Prod.snd (ok_injective (a.symm.trans b))

variable {s mid out : Queue H M} {p : List Event} {a : Raw} {q : Layout}
         {stop : Nat} {cut : Option Nat}

theorem movement (setup : Configured c s) (view : c.store.view c.marks s q) (valid : Rep q p)
    (room : p.length ≤ Usize.max) : Movement c.store c.marks c.storage s q := by
  cases s with
  | Small => trivial
  | Radix r =>
    obtain ⟨xs, placed, rfl⟩ := view
    have size := valid.perm.length_eq.trans_le room
    simp only [Layout.contents, Store.radix, List.length_append, List.length_map] at size
    exact move_of_adapter c.store c.marks c.storage placed valid.toShape (by change xs.length ≤ _; omega)
      (setup xs placed valid.toShape)

theorem stopped (model : c.store.models c.marks s p) (room : p.length ≤ Usize.max)
    (check : Check c s stop cut false) : NoEligibleEvent (FelSpec.Eligible stop cut) p := by
  obtain ⟨t, got, time⟩ := Live.peek_min_time c.store c.marks c.storage c.scan s p model room
  obtain ⟨u, read, guard⟩ := check
  cases ok_injective (got.symm.trans read)
  have off : (headTime p).any (within stop cut) = false := by
    rw [← time]
    cases t <;> exact guard
  cases p with
  | nil => simp [NoEligibleEvent]
  | cons e es =>
    obtain ⟨_, _, valid⟩ := model
    have result := eligible_head valid.valid stop cut
    rw [ite_eq_right (show within stop cut e.key.timeNs ≠ true from Bool.eq_false_iff.mp off)] at result
    exact result.1

/-- Keep the floor of the queue returned by the *same* hot pop, since
    the retirement and insertion steps use that physical queue. -/
theorem selected (setup : Configured c s) (model : c.store.models c.marks s p) (room : p.length ≤ Usize.max)
    (check : Check c s stop cut true) (pop : Pop c s a out) :
    p = project c.marks a :: p.tail ∧
    IsLeastEligible (FelSpec.Eligible stop cut) (project c.marks a) p ∧
    ∃ q, c.store.view c.marks out q ∧ Rep q p.tail ∧ q.base ≤ a.key.time_ns.val := by
  obtain ⟨q, view, valid⟩ := model
  have move := movement c setup view valid room
  obtain ⟨t, got, result⟩ := Live.eligible c.store c.marks c.storage c.scan s q p view valid room
    move stop cut
  obtain ⟨u, read, guard⟩ := check
  cases ok_injective (got.symm.trans read)
  rw [ite_eq_left guard] at result
  obtain ⟨x, y, call, _, least, _⟩ := result
  cases ok_injective (call.symm.trans pop)
  obtain ⟨item, after, layout, run, head, seen, good, low⟩ :=
    Live.pop_hot c.store c.marks c.storage c.scan s q p view valid room move
  cases ok_injective (run.symm.trans pop)
  refine ⟨?_, least, _, seen, good, low _ rfl⟩
  cases p with
  | nil => contradiction
  | cons e es => rw [Option.some.inj head]; rfl

private def floor : Queue H M → Nat
  | .Small _ => 0
  | .Radix r => r.last_time_ns.val

private theorem view_floor (view : c.store.view c.marks s q) : floor s = q.base := by
  cases s with
  | Small x =>
    change q = c.store.small c.marks x at view
    rw [view]; rfl
  | Radix => obtain ⟨_, _, rfl⟩ := view; rfl

private theorem retire_floor {t : scalar.SupersededTimer} {x : Raw}
    (run : fel.ScalarFutureEvents.remove_superseded_timer c.search.ops s t = ok (.Ok x, out)) :
    floor s = floor out := by
  cases s with
  | Small v =>
    cases h : scalar.remove_superseded_timer c.search.ops v.timers t with
    | ret pair =>
      change _ = ok pair at h
      obtain ⟨res, t'⟩ := pair
      simp [fel.ScalarFutureEvents.remove_superseded_timer,
        fel.FutureEvents.remove_superseded_timer, h] at run
      obtain ⟨_, rfl⟩ := run
      rfl
    | div | vis => simp [fel.ScalarFutureEvents.remove_superseded_timer,
        fel.FutureEvents.remove_superseded_timer, h] at run
  | Radix v =>
    cases h : scalar.remove_superseded_timer c.search.ops v.timers t with
    | ret pair =>
      change _ = ok pair at h
      obtain ⟨res, t'⟩ := pair
      simp [fel.ScalarFutureEvents.remove_superseded_timer,
        fel.RadixFutureEvents.remove_superseded_timer, h] at run
      obtain ⟨_, rfl⟩ := run
      rfl
    | div | vis => simp [fel.ScalarFutureEvents.remove_superseded_timer,
        fel.RadixFutureEvents.remove_superseded_timer, h] at run

/-- A successful request cannot select the event just popped. Therefore
    searching the tail agrees with the model's pre-pop lookup. -/
theorem retire {e : Event} {request : Option scalar.SupersededTimer} {timer : Option ArmedTimer}
    (view : c.store.view c.marks s q) (valid : Rep q p) (matchReq : Request request e timer)
    (present : (cancelledTimer e timer (e :: p)).isSome = timer.isSome)
    (later : ∀ x ∈ (cancelledTimer e timer (e :: p)).toList, e.key < x.key) :
    ∃ mid q', Retire c s request mid ∧ c.store.view c.marks mid q' ∧
      Rep q' (dispatchResidue e timer (e :: p)) ∧ q'.base = q.base := by
  cases request with
  | none =>
    cases timer with
    | none => exact ⟨s, q, rfl, view, by simpa using valid, rfl⟩
    | some => contradiction
  | some t =>
    cases timer with
    | none => contradiction
    | some timer =>
      have skip : ¬ timer.carries e.target e := by
        intro hit
        have bad := later e (by simp [cancelledTimer, hit])
        exact EventKey.lt_irrefl _ bad
      have eq : cancelledTimer e (some timer) (e :: p) = cancelledTimer e (some timer) p := by
        simp [cancelledTimer, skip]
      rw [eq] at present
      obtain ⟨reply, mid, run, result⟩ :=
        Live.cancel_refines c.store c.marks c.search t e timer matchReq s p ⟨q, view, valid⟩
      cases found : cancelledTimer e (some timer) p with
      | none => simp [found] at present
      | some stale =>
        rw [found] at result
        obtain ⟨x, rfl, _, ⟨q', obs, good⟩, _⟩ := result
        refine ⟨mid, q', ⟨x, run⟩, obs, ?_, ?_⟩
        · simpa [dispatchResidue, eq, found, eraseDispatched] using good
        · rw [← view_floor c view, ← view_floor c obs, retire_floor c run]

/-- **A timer that the queue removed was pending, after this event.** Rust's removal
    fails if no pending timer matches the request. So its success is the proof. -/
theorem released {e : Event} {request : Option scalar.SupersededTimer} {timer : Option ArmedTimer}
    (model : c.store.models c.marks s p) (order : CanonicalPending (e :: p))
    (matchReq : Request request e timer) (other : timer ≠ none → e.kind ≠ .retransmissionTimeout)
    (removed : Retire c s request out) :
    (cancelledTimer e timer (e :: p)).isSome = timer.isSome ∧
      ∀ x ∈ (cancelledTimer e timer (e :: p)).toList, e.key < x.key := by
  cases request with
  | none => cases timer with
    | none => simp [cancelledTimer]
    | some => contradiction
  | some t => cases timer with
    | none => contradiction
    | some timer =>
      have skip : ¬ timer.carries e.target e := fun hit => other (by simp) hit.2.2.1
      have eq : cancelledTimer e (some timer) (e :: p) = cancelledTimer e (some timer) p := by
        simp [cancelledTimer, skip]
      obtain ⟨reply, mid, run, result⟩ :=
        Live.cancel_refines c.store c.marks c.search t e timer matchReq s p model
      obtain ⟨x, took⟩ := removed
      cases ok_injective (run.symm.trans took)
      rw [eq]
      cases found : cancelledTimer e (some timer) p with
      | none => rw [found] at result; exact absurd result.1 (by simp)
      | some stale =>
        refine ⟨rfl, fun x mem => ?_⟩
        obtain rfl : stale = x := by simpa [eq_comm] using mem
        exact (List.pairwise_cons.mp order).1 _ (cancelledTimer_spec found).1

theorem drain (view : c.store.view c.marks s q) (valid : Rep q p) (xs : List Raw)
    (fresh : FreshEventKeys (xs.map (project c.marks)) p)
    (unique : UniqueEventKeys (xs.map (project c.marks)))
    (lo : ∀ x ∈ xs.map (project c.marks), q.base ≤ x.key.timeNs)
    (room : p.length + xs.length ≤ Usize.max) :
    ∃ out, Drain c s xs out ∧
      c.store.models c.marks out (insertEvents (xs.map (project c.marks)) p) := by
  induction xs generalizing s q p with
  | nil => exact ⟨s, .nil s, q, view, valid⟩
  | cons x xs ih =>
    have absent : EventProof.key x.key ∉ p.map Event.key := by
      intro mem
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
      exact fresh (project c.marks x) List.mem_cons_self y hy eq.symm
    rw [List.length_cons] at room
    obtain ⟨next, layout, run, seen, good, base⟩ :=
      Live.insert_refines c.store c.marks c.alloc c.env c.empty s q x p view valid
        (lo _ List.mem_cons_self) (by omega) absent
    obtain ⟨unused, distinct⟩ := List.nodup_cons.mp unique
    have size : (insertEvent (project c.marks x) p).length = p.length + 1 :=
      (insertEvent_perm_cons ..).length_eq
    obtain ⟨out, rest, model⟩ := ih seen good (by
      intro a ha y hy eq
      rcases (mem_insertEvent_iff ..).mp hy with rfl | old
      · exact unused (List.mem_map.mpr ⟨a, ha, eq⟩)
      · exact fresh a (List.mem_cons_of_mem _ ha) y old eq) distinct
      (fun _ mem => Nat.le_trans base (lo _ (List.mem_cons_of_mem _ mem))) (by omega)
    exact ⟨out, .cons run rest, model⟩

end DispatchProof
