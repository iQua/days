import Proof.Pfc.HostWakeOrder
import Proof.Pfc.Controllers
import Proof.Pfc.Order
import Proof.Pfc.Reception
import Proof.Pfc.HostRole

/-! The reserved packet stays in the queue until service. If the
actual selection then finds nothing eligible, a PAUSE must have
intervened. The proof does not require that the packet's class was
the class of the final RESUME. -/

namespace PfcControl.HostWake

open DaysExecutor LeanGuard.Days.Semantics

def Item.plan (a : Item) := step (.host a.stop a.pairs) a.input a.frame
def Item.after (a : Item) := Reception.committed a.input a.plan
def Item.children (a : Item) := Reception.emitted a.input a.plan

/-- Only ordinary host work between the named controls and the
scheduled selection. It may enqueue new packets. While the ready
token is outstanding there is no competing dequeue or service. -/
structure Gap (p q : Port) : Prop where
  pending : p.ready → q.ready
  idle : p.busy = none → q.busy = none
  retain : ∀ w ∈ p.waiting, w ∈ q.waiting
  unchanged : ∀ i, q.mask.getD i [] = p.mask.getD i []

/-- All controls in the interval, including assignments that
change no state. The bounds are the scheduler's event keys. -/
inductive Until (key : EventKey) : Port → List Item → Port → Prop
  | done {p q : Port} (ordinary : Gap p q) : Until key p [] q
  | next {p q : Port} {a : Item} {xs : List Item}
      (ordinary : Gap p a.input) (before : a.frame.event.key < key)
      (later : Until key a.after xs q) : Until key p (a :: xs) q

/-- Count only actual ready children of the committed step. A tick
failure or an unallocated child cannot incur a charge. -/
inductive Missed (a : Item) (xs : List Item) : Prop
  | selection {token : Event} {middle rest : List Item} {q : Port}
      (issued : token ∈ a.children) (ready : token.kind = .txReady)
      (part : xs = middle ++ rest) (events : Until token.key a.after middle q)
      (empty : (HostRole.ready q).selected = none)

private theorem issued_ready {a : Item} {token : Event}
    (issued : token ∈ a.children) (kind : token.kind = .txReady) :
    wake a.input a.frame = some token.payload ∧ token.key.timeNs = a.frame.now := by
  have inPlan : token ∈ a.plan.children := by
    unfold Item.children Reception.emitted at issued
    split at issued
    · contradiction
    · exact List.mem_of_mem_take issued
    · exact issued
  rcases child_source (.host a.stop a.pairs) a.input a.frame token inPlan with
    ⟨requested, _, atTime⟩ | ⟨_, _, _, timer, _⟩
  · exact ⟨requested, atTime⟩
  · simp [kind] at timer

theorem Missed.released {a : Item} {xs : List Item} (loss : Missed a xs) :
    a.frame.header.pause = false ∧ a.input.ready = false := by
  cases loss with
  | selection issued ready =>
    obtain ⟨release, _, _, pending, _⟩ := (wake_iff _ _ _).mp (issued_ready issued ready).1
    exact ⟨release, pending⟩

theorem Missed.occupied {a : Item} {xs : List Item} (loss : Missed a xs) :
    a.input.waiting ≠ [] := by
  cases loss with
  | selection issued ready =>
    obtain ⟨_, _, _, _, _, _, ⟨_, _, here, _⟩, _⟩ :=
      (wake_iff _ _ _).mp (issued_ready issued ready).1
    simp [here]

variable {p q : Port} {xs : List Item} {key : EventKey}

/-- A control cannot issue a second ready token in this interval. -/
theorem Until.pending (trace : Until key p xs q) (armed : p.ready) :
    ∀ x ∈ xs, x.input.ready = true := by
  induction trace with
  | done => simp
  | @next _ _ x _ gap _ _ ih =>
    have present := gap.pending armed
    have still : x.after.ready := by
      change (x.input.ready || (wake x.input x.frame).isSome) = true
      simp [present]
    exact List.forall_mem_cons.mpr ⟨present, ih still⟩

private theorem blocked_by_pause {a : Item} {i : Nat}
    (before : a.input.mask.getD i [] = []) (held : a.after.mask.getD i [] ≠ []) :
    a.frame.header.pause = true := by
  by_cases same : i = a.frame.header.priority
  · subst i
    cases bit : a.frame.header.pause
    · change (a.frame.maskAfter a.input.mask).getD a.frame.header.priority [] ≠ [] at held
      simp [Frame.maskAfter, Pfc.applyControl, bit, before] at held
    · rfl
  · exact (held ((step_other_priority (.host a.stop a.pairs) a.input a.frame same).trans before)).elim

private theorem Until.pause (trace : Until key p xs q)
    (idle : p.busy = none) {w : Waiting} (packet : w ∈ p.waiting)
    (eligible : p.mask.getD w.priority [] = [])
    (empty : (HostRole.ready q).selected = none) :
    ∃ b ∈ xs, b.frame.event.key < key ∧ b.frame.header.pause = true := by
  induction trace with
  | done gap =>
    have free := (gap.unchanged w.priority).trans eligible
    have still := gap.retain w packet
    simp [HostRole.ready, gap.idle idle, Host.eligible, List.find?_eq_none,
      Pfc.eligible] at empty
    exact (empty w still free).elim
  | @next _ _ a _ gap before _ ih =>
    have free := (gap.unchanged w.priority).trans eligible
    by_cases remains : a.after.mask.getD w.priority [] = []
    · obtain ⟨b, mem, time, paused⟩ := ih (gap.idle idle) (gap.retain w packet) remains empty
      exact ⟨b, .tail _ mem, time, paused⟩
    · exact ⟨a, .head _, before, blocked_by_pause free remains⟩

/-- A lost wake from an in-run release spends a PAUSE before the
same-instant selection. Its lane differs even if the PAUSE was imported. -/
theorem Missed.competitor {a : Item} {route : Nat → Lane} (loss : Missed a xs)
    (fresh : a.parent ≠ none) (valid : ∀ b ∈ a :: xs, Sent (route b.lane) b)
    (ordered : ∀ b ∈ xs, Earlier a b) :
    ∃ middle rest, xs = middle ++ rest ∧ (∀ x ∈ middle, x.input.ready = true) ∧
      ∃ b ∈ middle, b.frame.header.pause = true ∧ a.frame.now = b.frame.now ∧
        a.lane ≠ b.lane := by
  cases loss with
  | @selection token middle rest q issued ready part events empty =>
    obtain ⟨requested, now⟩ := issued_ready issued ready
    obtain ⟨release, _, idle, _, w, eligible, ⟨left, right, here, _⟩, _⟩ :=
      (wake_iff _ _ _).mp requested
    have pending : a.after.ready := by
      change (a.input.ready || (wake a.input a.frame).isSome) = true
      simp [requested]
    have packet : w ∈ a.input.waiting := by simp [here]
    obtain ⟨b, mem, before, pause⟩ := events.pause idle packet eligible empty
    have inside : b ∈ xs := part.symm ▸ List.mem_append_left rest mem
    have later := ordered b inside
    have same : a.frame.now = b.frame.now := by
      have after := later.1
      change EventKey.lexLT _ _ at after before
      simp only [EventKey.lexLT, Frame.event] at after before
      omega
    exact ⟨middle, rest, part, events.pending pending, b, mem, pause, same,
      different_lane (valid a (.head _)) (valid b (.tail _ inside)) later same fresh release pause⟩

end PfcControl.HostWake
