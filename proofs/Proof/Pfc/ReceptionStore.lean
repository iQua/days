import Proof.Pfc.ReceptionChildren
import Proof.Pfc.PortStateInventory

/-! The stored host controller sets, class positions, ready flag and
cursor. The same array read by the restart iterator is available for
mutation when the iterator has gone out of scope. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open EventProof (Children)

/-- The order in the stored set is the order of its position iterator. -/
def Positions {W : Type} (entries : W → List Nat) (sets : Sets W)
    (parked : Nat → List Nat) : Prop :=
  ∀ i : Nat, i < 8 → ∃ w, sets.val[i]? = some w ∧ entries w = parked i

abbrev Start (T W I : Type) := core.ops.function.FnOnce T W I

structure ParkedOps {W T I : Type} (ops : pfc.reception.Parked W)
    (entries : W → List Nat) (start : Start T W I) (ctx : T) (next : Host.Positions I) : Prop where
  order : ∀ w, (entries w).Pairwise (· < ·)
  iterate : ∀ w, ∃ it, start.call_once ctx w = ok it ∧ Host.GetPositions next it (entries w)
  clear : ∀ w, ∃ empty, ops.clear w = ok empty ∧ entries empty = []

variable {S W T I : Type} {ops : pfc.reception.Controllers S} {ids : S → List NodeId}
  {park : pfc.reception.Parked W} {entries : W → List Nat} {start : Start T W I}
  {ctx : T} {next : Host.Positions I}
  {sets : Sets S} {holds : Sets W} {parked : Nat → List Nat} {service : Option PayloadId}
  {ready : Bool} {cursor : U64} {parent : Event} {header : PfcHeader} {p : Port} {f : Frame}
  {stop : Nat} {qs : List Host.Pair} {children out : Children}
  {table final : Host.Generators} {actual : pfc.resume.HostStep}

theorem controlled {A : Type} (node : NodeId) (state : Option A) :
    pfc.reception.controlled node state = ok (match state with
      | none => .Err (.InvalidSchedulerState node)
      | some x => .Ok x) := by cases state <;> rfl

private theorem discharge (original : Positions entries holds parked) (i : Usize)
    (at_i : i.val = f.header.priority) (bound : f.header.priority < 8)
    (free : released p f = true) {empty : W} (cleared : entries empty = []) :
    Positions entries (holds.set i empty) (remaining p f parked) := by
  intro j hj
  rw [Array.set_val_eq, at_i]
  by_cases same : j = f.header.priority
  · subst j
    exact ⟨empty, List.getElem?_set_self (by simpa using bound),
      by simp [remaining, free, cleared]⟩
  · rw [List.getElem?_set_ne (Ne.symm same)]
    simpa only [remaining, free, Bool.true_and, beq_iff_eq, same, ↓reduceIte] using original j hj

/-- The store uses the control row's priority for both writes. Even
partial restarts and sequence exhaustion retain the committed port. -/
theorem store_refines (lib : Ordered ops ids) (inventory : ParkedOps park entries start ctx next)
    (frame : Control parent header f) (state : State ids sets service ready cursor p)
    (original : Positions entries holds parked)
    (room : (p.mask.getD f.header.priority []).length < Usize.max)
    (result : Host.Output parent p f stop qs table cursor children actual final out) :
    let plan := Host.proposal p f stop qs
    ∃ controllers positions,
      pfc.reception.HostStep.store ops park actual sets holds ready cursor =
        ok (hostReceipt actual, controllers, positions, actual.ready, actual.cursor) ∧
      State ids controllers service actual.ready actual.cursor (committed p plan) ∧
      Positions entries positions (remaining p f parked) := by
  let i := core.convert.num.FromUsizeU8.from actual.record.priority
  have at_i : i.val = f.header.priority :=
    (core.convert.num.FromUsizeU8.from_val_eq _).trans result.record.priority
  have node : parent.target.val = f.node := congrArg DaysExecutor.Event.target frame.frame
  obtain ⟨_, _, _, numbered, _⟩ := host_prefix result state.sequence node
  obtain ⟨s, t, before, run, _, after⟩ :=
    commit_refines lib state.mask result.record frame.bound room
  have installed : State ids (sets.set i t) service actual.ready actual.cursor
      (committed p (Host.proposal p f stop qs)) :=
    ⟨after, state.busy, result.ready, numbered.cursor⟩
  dsimp only
  simp only [pfc.reception.HostStep.store, lift, bind_ok, Array.index_mut_usize, Array.index_usize,
    Array.getElem?_Usize_eq, before, run, bind_tc_ok, uncurry, result.drained]
  cases free : released p f with
  | false =>
    refine ⟨sets.set i t, holds, rfl, installed, ?_⟩
    simpa [remaining, free, Positions] using original
  | true =>
    obtain ⟨w, slot, _⟩ := original _ frame.bound
    obtain ⟨empty, clear, cleared⟩ := inventory.clear w
    refine ⟨sets.set i t, holds.set i empty, ?_, installed,
      discharge original i at_i frame.bound free cleared⟩
    change holds.val[f.header.priority]? = some w at slot
    rw [← at_i] at slot
    simp only [↓reduceIte, show core.convert.num.FromUsizeU8.from actual.record.priority = i from rfl,
      slot, clear, bind_ok, bind_tc_ok, uncurry]
    rfl

/-- For every generator and class, the persisted discharge agrees with
the resulting table. Other classes retain both membership and order. -/
theorem remaining_inventory
    {stages : Slice (Option CollectiveStage)} {classes : FlowId → Option U8}
    (result : Host.Output parent p f stop qs table cursor children actual final out)
    (all : ∀ c i, (∃ q ∈ qs, q.parked.priority = c ∧ q.position = i) ↔
      Host.Selected table.items stages classes p.mask c i)
    (stored : ∀ c i, i ∈ parked c ↔ Host.Selected table.items stages classes p.mask c i)
    (gates : Host.SenderGates table.items stages classes p.mask) (c i : Nat) :
    i ∈ remaining p f parked c ↔
      Host.Selected final.items stages classes (f.maskAfter p.mask) c i := by
  rw [result.inventory all gates, result.drained, ← stored]
  unfold remaining
  simp only [Bool.and_eq_true, beq_iff_eq]
  split <;> simp_all only [List.not_mem_nil, and_true, and_false, not_true_eq_false, not_false_eq_true]

/-- The extensional invariant used at the following sender event. -/
theorem Positions.inventory {stages : Slice (Option CollectiveStage)}
    {classes : FlowId → Option U8} {mask : LeanGuard.Days.Semantics.Pfc.PauseMask}
    (stored : Positions entries holds parked)
    (selected : ∀ c i, i ∈ parked c ↔ Host.Selected table.items stages classes mask c i)
    (bound : ∀ id d, classes id = some d → d.val < 8) :
    Inventory entries holds table stages classes mask := by
  intro c i
  by_cases valid : c < 8
  · obtain ⟨w, slot, eq⟩ := stored _ valid
    rw [← selected]
    simp [Contains, slot, eq]
  · have missing : holds.val[c]? = none :=
      List.getElem?_eq_none (by simpa using Nat.le_of_not_lt valid)
    simp only [Contains, missing, reduceCtorEq, false_and, exists_false, false_iff]
    rintro ⟨_, _, _, _, _, lookup, rfl, _⟩
    exact valid (bound _ _ lookup)

end PfcControl.Reception
