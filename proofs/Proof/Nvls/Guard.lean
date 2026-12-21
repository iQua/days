import LeanGuard.Days.Collective.Nvls
import Proof.Nvls.Volume

/-!
The declaration checker indexes an array of head ranks. A stripe's
slot at the head is a timer. All other slots contribute one message.
The multicast block comes after all the gather and timer slots.
-/

namespace NvlsGuard

open LeanGuard.Days.Collective NvlsSpec
open Recursive (Waits)

def layout (p : Profile) (width : Nat) : Nvls.Layout :=
  ⟨p.ranks,p.total,p.heads.toArray,p.chunk,p.reduceNs,width⟩

def wire : Action → Nvls.Stage
  | .send j r => .gather j r
  | .reduce j => .timer j
  | .deliver j r => .multicast j r

variable {p : Profile} {e : Action} {w : Nat}

private theorem seen (xs : List Nat) (s : Std.HashSet Nat) :
    Nvls.distinct xs s = true ↔ xs.Nodup ∧ ∀ r ∈ xs, r ∉ s := by
  induction xs generalizing s with
  | nil => simp [Nvls.distinct]
  | cons r rs ih =>
    rw [Nvls.distinct, Bool.and_eq_true, Bool.not_eq_true',
      Std.HashSet.contains_eq_false_iff_not_mem, ih, List.nodup_cons]
    simp only [List.mem_cons, Std.HashSet.mem_insert, beq_iff_eq]
    grind

theorem distinct (xs : List Nat) : Nvls.distinct xs ∅ = true ↔ xs.Nodup := by
  simp [seen]

theorem decode (p : Profile) (w : Nat) :
    Nvls.decode p.ranks p.total w [p.heads,[p.chunk],[p.reduceNs]] = some (layout p w) := rfl

theorem stripes (p : Profile) (w : Nat) : (layout p w).stripes = p.stripes := by
  simp only [Nvls.Layout.stripes, Nvls.Layout.tail, Nvls.Layout.remainder,
    Nvls.Layout.full, layout, List.size_toArray]
  rfl

theorem admission (p : Profile) (w : Nat) : (layout p w).fits = true ↔ p.valid = true := by
  conv =>
    rhs
    rw [Profile.valid, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  rw [Nvls.Layout.fits, Nvls.Layout.count, stripes, Bool.and_eq_true,
    Bool.and_eq_true, distinct, Array.all_eq_true_iff_forall_mem]
  simp only [layout, List.size_toArray, List.toList_toArray, List.mem_toArray]
  rfl

theorem placement (p : Profile) (w : Nat) (hosts : List Nat) :
    (layout p w).placed hosts.toArray = true ↔
      placed hosts w = true ∧ w + p.stripes ≤ 2^32 := by
  rw [Nvls.Layout.placed, stripes, Bool.and_eq_true, Bool.and_eq_true,
    Array.all_eq_true_iff_forall_mem]
  change (decide (0 < w) = true ∧ _) ∧ decide (w + p.stripes ≤ 2^32) = true ↔ _
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.mem_toArray, layout,
    placed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  cases hosts <;> rfl

theorem timer_group {gid j : Nat} (hg : gid < 2^30) (hj : j < 2^32) :
    Nvls.timerGroup (timerId gid j) = some gid ∧ timerId gid j % 2^32 = j := by
  obtain ⟨lo,hi⟩ := timerId_bound hg hj
  simp only [Nvls.timerGroup,lo,hi,decide_true,Bool.and_self,↓reduceIte,Option.some.injEq]
  unfold timerId
  omega

theorem head (p : Profile) (w j : Nat) : (layout p w).head j = p.head j := by
  simp only [Nvls.Layout.head, layout, List.size_toArray, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, Profile.head, List.getD_eq_getElem?_getD]

theorem bounds (p : Profile) (w j : Nat) : (layout p w).bounds j = p.range j := by
  simp only [Nvls.Layout.bounds, Nvls.Layout.tail, Nvls.Layout.remainder, Nvls.Layout.full,
    layout, List.size_toArray]
  rfl

theorem duration (p : Profile) (a : Rail) (w j : Nat) :
    (layout p w).duration a.rate j = p.duration a j := by
  simp only [Nvls.Layout.duration, layout, List.size_toArray]
  rfl

theorem index (e : Action) : (wire e).stripe = e.index := by cases e <;> rfl

theorem entry (e : Action) : (wire e).entry = e.entry := by cases e <;> rfl

theorem source (p : Profile) (w : Nat) (e : Action) :
    (layout p w).source (wire e) = e.source p := by
  cases e <;> simp only [wire, Nvls.Layout.source, head, Action.source]

theorem target (p : Profile) (w : Nat) (e : Action) :
    (layout p w).target (wire e) = e.target p := by
  cases e <;> simp only [wire, Nvls.Layout.target, head, Action.target]

theorem ordinal (h : p.valid = true) (he : e ∈ p.actions) (w : Nat) :
    (layout p w).ordinal (wire e) = p.actions.idxOf e := by
  rw [action_index h he]
  cases e <;> simp only [wire, Nvls.Layout.ordinal, head, stripes] <;> rfl

private theorem others (p : Profile) (w j : Nat) :
    (layout p w).peers j = peers p.ranks (p.head j) := by
  rw [Nvls.Layout.peers, head]
  rfl

theorem returns (p : Profile) (w j : Nat) :
    (layout p w).returns j = (p.returns j).map wire := by
  rw [Nvls.Layout.returns, others, Profile.returns, List.map_map]
  rfl

theorem stages (p : Profile) (w : Nat) :
    (layout p w).stages = p.actions.map wire := by
  simp only [Nvls.Layout.stages, stripes, Profile.actions, List.map_append,
    List.map_flatMap, List.map_map, Function.comp_def, head, Profile.gather]
  congr 2
  · funext j
    apply List.map_congr_left
    intro r _
    split <;> rfl
  · exact funext (returns p w)

theorem sends (p : Profile) (w r : Nat) :
    (layout p w).sends r = (p.sends r).map wire := by
  simp only [Nvls.Layout.sends, stripes, head, Profile.sends, List.map_flatMap]
  congr 1
  funext j
  split
  · exact returns p w j
  · rfl

theorem receipts (p : Profile) (w r : Nat) :
    (layout p w).receipts r = (p.receipts r).map wire := by
  simp only [Nvls.Layout.receipts, stripes, head, Profile.receipts, List.map_filterMap]
  congr 1
  funext j
  split <;> rfl

/-- In the abstract waits each action names a logical key. A head appends
its input edges after the external waits at that rank. -/
def required {α : Type} (p : Profile) (e : Action) (key : Action → α)
    (external : Waits α) : Waits α :=
  let start := if e.entry then external else ([],[],0)
  (start.1 ++ e.localWaits.map key, start.2.1 ++ (e.inbound p).map key,
    start.2.2 + payload p (e.inbound p))

theorem gate (h : p.valid = true) (w : Nat) (e : Action) {α : Type}
    (key : Nvls.Stage → α) (external : Waits α) :
    (layout p w).gate (wire e) key external = required p e (key ∘ wire) external := by
  cases e with
  | send => simp [wire, Nvls.Layout.gate, required, Action.entry, Action.localWaits,
      Action.inbound, payload]
  | reduce j =>
    simp only [wire, Nvls.Layout.gate, others, bounds, required, Action.entry, Action.localWaits,
      Action.inbound, ite_eq_left, input_payload h, List.map_nil, List.append_nil]
    rw [Profile.inputs,List.map_map]
    rfl
  | deliver => rfl

theorem gate_ids (h : p.valid = true) (he : e ∈ p.actions) (w base : Nat)
    (external : Waits Nat) :
    (layout p w).gate (wire e) (fun x => base + (layout p w).ordinal x) external =
      required p e (fun f => base + p.actions.idxOf f) external := by
  rw [gate h]
  unfold required
  have same : ∀ f ∈ e.localWaits ++ e.inbound p, (layout p w).ordinal (wire f) = p.actions.idxOf f :=
    fun _ hf => ordinal h (wait_decreases h he hf).1 w
  simp only [List.forall_mem_append] at same
  simp only [List.map_congr_left (fun f hf => congrArg (base + ·) (same.1 f hf)),
    List.map_congr_left (fun f hf => congrArg (base + ·) (same.2 f hf)), Function.comp_def]

/-- A release log has no named predecessors. Split the sorted inbound
IDs at this group's half-open range. Its own IDs and their byte sum
must be exactly those required by the independent action. No outside
dependency can release a multicast. -/
def Split (p : Profile) (e : Action) (base : Nat) (actual external : Waits Nat) : Prop :=
  let key := fun x => base + p.actions.idxOf x
  if e.entry then
    let own := fun id => base ≤ id && id < base + p.actions.length
    let parts := actual.2.1.partition own
    let demand := payload p (e.inbound p)
    parts.1 = (e.inbound p).map key ∧ (∀ id ∈ actual.1, own id = false) ∧
      demand ≤ actual.2.2 ∧ (parts.2 = [] ↔ actual.2.2 - demand = 0) ∧
      (actual.1,parts.2,actual.2.2 - demand) = external
  else actual = (e.localWaits.map key,[],0) ∧ ([],[],0) = external

private theorem maybe {α : Type} (b : Prop) [Decidable b] (x y : α) :
    (if b then some x else none) = some y ↔ b ∧ x = y := by by_cases h : b <;> simp [h]

private theorem empty (xs : List Nat) (bytes : Nat) :
    xs.isEmpty = (bytes == 0) ↔ (xs = [] ↔ bytes = 0) := by
  rw [Bool.eq_iff_iff]
  simp

theorem entry_iff (h : p.valid = true) (he : e ∈ p.actions) (w base : Nat)
    (actual external : Waits Nat) :
    (layout p w).entry? (wire e) base actual = some external ↔
      Split p e base actual external := by
  have own := gate_ids h he w base ([],[],0)
  have length : (layout p w).count = p.actions.length := by
    rw [Nvls.Layout.count, stripes, actions_length h]
    rfl
  cases e with
  | deliver j r =>
    have timer : Action.reduce j ∈ p.actions :=
      (wait_decreases h he (show Action.reduce j ∈ (Action.deliver j r).localWaits ++
        (Action.deliver j r).inbound p from List.mem_cons_self)).1
    simp only [wire] at own
    simp only [Split, Action.entry, Bool.false_eq_true, ↓reduceIte, wire,
      Nvls.Layout.entry?, maybe, beq_iff_eq, Action.localWaits, List.map_cons, List.map_nil]
    rw [show (layout p w).ordinal (.timer j) = p.actions.idxOf (.reduce j) from ordinal h timer w]
  | send j r | reduce j =>
    simp only [wire] at own
    simp only [Split, Action.entry, ↓reduceIte, wire, Nvls.Layout.entry?, length,
      maybe, own, required, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, List.nil_append, Nat.zero_add, empty, and_assoc]

end NvlsGuard
