import Proof.Pfc.SwitchQueue

/-! A winner names a physical payload and slot. An indexed FIFO also
chooses the first member of the winning class. An arbitrary eligible
rank suffices for an unindexed round-robin queue. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole Storage PortQueue
open RustTime.scalar.pfc.order (Lane PfcClassOrder)
open LeanGuard.Days.Semantics

structure Pick (indexed : Bool) (m : Pfc.PauseMask) (q : List Traffic)
    (s : PfcSelection) : Prop where
  contender : winner s ∈ contenders m q
  fifo : indexed →
    First m (q.map Traffic.waiter) 0 (some (s.position, s.packet.id))

variable {K : Type} {lanes : Lane K} {contents : K → List U64}
  {order : Option (PfcClassOrder K)} {q : List Traffic} {cursor : U64}
  {m : Pfc.PauseMask} {s : PfcSelection} {xs : Packets} {hop : Hop} {indexed : Bool}

theorem Pick.head {hit : Option (Usize × PayloadId)}
    (found : First m (xs.map waiter) 0 hit)
    (pick : some (winner s) = (contenders m (xs.map (traffic hop))).head?) :
    Pick indexed m (xs.map (traffic hop)) s := by
  refine ⟨List.mem_of_mem_head? pick.symm, fun _ => ?_⟩
  have eq := found.head hop
  rw [← pick] at eq
  have view : (xs.map (traffic hop)).map Traffic.waiter = xs.map waiter := by
    rw [List.map_map]; rfl
  rw [view]
  exact eq.symm.trans found

theorem Pick.rank {rank : Nat} (pick : (contenders m q)[rank]? = some (winner s)) :
    Pick false m q s :=
  ⟨List.mem_of_getElem? pick, fun impossible => by contradiction⟩

theorem Pick.payload (pick : Pick indexed m q s) :
    q[s.position.val]? = some (winner s).1 ∧ Pfc.eligible m s.priority.val :=
  chosen_position (i := s.position.val) pick.contender

theorem Pick.bound (pick : Pick indexed m (xs.map (traffic hop)) s)
    (classes : ∀ v ∈ xs, v.1.priority.val < 8 ∧ v.1.feedback_priority.val < 8) :
    s.priority.val < 8 := by
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp (List.mem_of_getElem? pick.payload.1)
  have same : Admission.packetClass x.1 x.2.kind = s.priority.val :=
    congrArg Traffic.priority eq
  rw [← same]
  exact priority_lt x (classes x hx)

def Popped (lanes : Lane K) (order next : Option (PfcClassOrder K)) (s : PfcSelection) : Prop :=
  match order with
  | none => next = none
  | some o => ∃ k o', o.pop lanes s.priority = ok (some k, o') ∧
      next = some o' ∧ o'.next_seq = o.next_seq

/-- The physical pop succeeds even if the later issue of a child
fails. A new budget for the next operation needs the cursor movement
of a successful service pair. -/
theorem IndexAt.pop (h : IndexAt contents order q cursor) (rings : Rings lanes contents)
    (pick : Pick order.isSome m q s) :
    ∃ next, Popped lanes order next s ∧
      ∀ after : U64, cursor.val + 2 ≤ after.val →
        IndexAt contents next (q.eraseIdx s.position.val) after := by
  cases order with
  | none => exact ⟨none, rfl, fun _ _ _ he => by cases he⟩
  | some o =>
    obtain ⟨es, table, waiters⟩ := h o rfl
    have atPos : (es.map Prod.snd)[s.position.val]? = some (winner s).1.waiter := by
      rw [waiters, List.getElem?_map, pick.payload.1]; rfl
    rw [List.getElem?_map] at atPos
    obtain ⟨⟨k, w⟩, hit, same⟩ := Option.map_eq_some_iff.mp atPos
    have small : s.priority.val < 8 := by
      have bound := table.valid.priority _ (List.mem_of_getElem? hit)
      rw [same] at bound
      exact bound
    obtain ⟨slot, address, view⟩ := table.read _ small
    obtain ⟨tail, pop, _⟩ := rings.pop slot
    have inLane : k ∈ contents slot := by
      rw [view, classKeys]
      exact List.mem_map.mpr ⟨(k,w), List.mem_filter.mpr
        ⟨List.mem_of_getElem? hit, beq_iff_eq.mpr (congrArg Waiting.priority same)⟩, rfl⟩
    have key : ∃ key, (contents slot).head? = some key := by
      cases items : contents slot with
      | nil => simp [items] at inLane
      | cons key _ => exact ⟨key, rfl⟩
    obtain ⟨key, front⟩ := key
    let next : PfcClassOrder K := ⟨o.next_seq, o.classes.set s.priority tail⟩
    have run : o.pop lanes s.priority = ok (some key, next) := by
      simp only [PfcClassOrder.pop, Array.index_mut_usize, Array.index_usize,
        Array.getElem?_Usize_eq, address, bind_tc_ok, bind_ok, uncurry, pop, front, next]
    refine ⟨some next, ⟨key, next, run, rfl, rfl⟩, ?_⟩
    intro after spent o' eq
    obtain rfl := Option.some.inj eq
    have first := pick.fifo rfl
    rw [← waiters] at first
    obtain ⟨_, _, check, _, updated, rest⟩ := table.pop rings first spent s.priority
      (fun v key' pos => by
        rw [hit] at pos
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pos)
        exact (congrArg Waiting.priority same).symm)
    rw [run, ok.injEq] at check
    obtain ⟨_, rfl⟩ := Prod.mk.inj check
    exact ⟨_, updated, by rw [rest, waiters, List.eraseIdx_map]⟩

end PfcControl.Switch
