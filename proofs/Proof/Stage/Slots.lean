import Proof.Stage.Window
import Proof.Rendezvous.Spec

/-! The validator sees physical flow IDs in connection order. A grant for slot
reuse needs the old receipt (or the local copy). The data flow must wait for
its own grant and the previous send in the same slot. Other dependencies can
be interleaved in the data flow's joins. -/

namespace StageProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image
open RustTime.validate.rendezvous

/-- Numbering tasks from zero gives exactly the suffix in the CTS specification. -/
theorem lastWindow_through (id : Nat → Id) (n width : Nat) :
    lastWindow ((List.range n).map id) width =
      (RendezvousSpec.through width n).map id := by
  rw [lastWindow, List.length_map, List.length_range, ← List.map_drop]
  simp [RendezvousSpec.through, List.range_eq_range', List.drop_range']

private theorem count_keys (p : StagePredecessors) (joins : Table) (h : Fits joins p) :
    ∃ n, p.count = ok n ∧ n.val = (keys joins p).length := by
  cases p with
  | None => exact ⟨_, rfl, rfl⟩
  | One k => exact ⟨_, rfl, rfl⟩
  | Join a n =>
    refine ⟨n, rfl, ?_⟩
    simp only [Fits] at h
    simp [keys, List.slice]
    omega

/-- A count check converts the ordered inclusion on the grant into exact equality. -/
private theorem exact_window (p : StagePredecessors) (joins prev : Table) (slots n : Usize)
    (fits : Fits joins p) (positive : 0 < slots.val) (nonempty : 0 < n.val)
    (size : prev.val.length = n.val) :
    ∃ count b, p.count = ok count ∧ covers p joins prev slots = ok b ∧
      (UScalar.cast .Usize count = core.cmp.impls.OrdUsize.min slots n ∧ b = true ↔
        keys joins p = lastWindow prev.val slots.val) := by
  obtain ⟨count, hc, cv⟩ := count_keys p joins fits
  obtain ⟨b, hb, bv⟩ := covers_spec p joins prev slots fits positive (by omega)
  have len : (lastWindow prev.val slots.val).length = min slots.val n.val := by
    simp only [lastWindow, List.length_drop, size]; omega
  refine ⟨count, b, hc, hb, ?_⟩
  rw [UScalar.eq_equiv, U32.cast_Usize_val_eq, cv, core.cmp.impls.OrdUsize.min_val, ← len, bv]
  constructor
  · rintro ⟨eq, sub⟩
    exact (sub.eq_of_length eq.symm).symm
  · intro eq
    rw [eq]; exact ⟨rfl, List.Sublist.refl _⟩

/-- A receiver may reuse a slot after it has consumed its previous occupant. -/
def released (c : StageDependencies) (joins : Table) (prev copies : List Id) (slots : Nat) : Prop :=
  if copies = [] then
    c.local = .None ∧ keys joins c.inbound = lastWindow prev slots
  else
    c.inbound = .None ∧ ∃ k, c.local = .One k ∧ copies[prev.length - 1]? = some k

def permitted (d c : StageDependencies) (joins : Table) (grants data copies : List Id)
    (slots : Nat) : Prop :=
  (lastWindow grants slots).Sublist (keys joins d.inbound) ∧
    (slots < grants.length →
      let prev := data.take (grants.length - slots)
      released c joins prev copies slots ∧
        (lastWindow prev 1).Sublist (keys joins d.local))

/-- Exact result of the extracted window check. The caller supplies a nonempty
prefix of grants, one data flow per chunk and, if enabled, one copy per chunk. -/
theorem window_spec (d c : StageDependencies) (joins grants data copies : Table)
    (slots : Usize) (di : Fits joins d.inbound) (dl : Fits joins d.local)
    (ci : Fits joins c.inbound) (positive : 0 < slots.val) (someGrant : 0 < grants.val.length)
    (size : grants.val.length ≤ data.val.length)
    (copySize : copies.val = [] ∨ copies.val.length = data.val.length) :
    ∃ b, window d c joins grants data copies slots = ok b ∧
      (b = true ↔ permitted d c joins grants.val data.val copies.val slots.val) := by
  obtain ⟨g, hg, gv⟩ := covers_spec d.inbound joins grants slots di positive someGrant
  simp only [window, hg, bind_ok, permitted, ← gv]
  cases g with
  | false => exact ⟨false, rfl, by simp⟩
  | true =>
    simp only [ite_true, true_and]
    by_cases first : Slice.len grants ≤ slots
    · have le : grants.val.length ≤ slots.val := first
      exact ⟨true, by rw [ite_eq_left first], by simp [Nat.not_lt.mpr le]⟩
    have gt : slots.val < grants.val.length := Nat.lt_of_not_ge first
    obtain ⟨n, hn, nv, -⟩ := success (Usize.sub_spec (x := Slice.len grants) (y := slots) gt.le)
    change n.val = grants.val.length - slots.val at nv
    obtain ⟨prev, fetch, pv, -⟩ := success (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := n } data (by simp [Slice.length]; omega))
    have val : prev.val = data.val.take (grants.val.length - slots.val) := by
      simp [pv, List.slice, nv]
    have len : prev.val.length = n.val := by rw [val, List.length_take]; omega
    obtain ⟨a, ha, av⟩ := covers_spec d.local joins prev 1#usize dl (by simp) (by omega)
    change a = true ↔ (lastWindow prev.val 1).Sublist (keys joins d.local) at av
    simp only [first, ite_false, hn, core.slice.index.Slice.index, fetch, bind_ok, gt,
      true_implies, ← val, ← av, core.slice.Slice.is_empty, Slice.length,
      List.length_eq_zero_iff, decide_eq_true_eq, released]
    by_cases empty : copies.val = []
    · obtain ⟨count, b, hc, hb, bv⟩ :=
        exact_window c.inbound joins prev slots n ci positive (by omega) len
      simp only [empty, ite_true, ← bv]
      cases cl : c.local <;> cases a <;> cases b <;> simp [lift, hc, hb, ha]
      all_goals split_ifs <;> simp_all
    · have clen := copySize.resolve_left empty
      obtain ⟨i, hi, iv, -⟩ := success (Usize.sub_spec (x := n) (y := 1#usize) (by simp; omega))
      change i.val = n.val - 1 at iv
      have lt : i.val < copies.val.length := by omega
      obtain ⟨k, hk, kv⟩ := success (Slice.index_usize_spec copies i lt)
      simp only [empty, ite_false, len, ← iv, List.getElem?_eq_getElem lt, ← kv]
      cases hci : c.inbound <;> cases hcl : c.local <;> cases a <;> simp [hi, hk, ha]
      all_goals split_ifs <;> simp_all
      exact Ne.symm (by assumption)

private theorem last_mem {xs : List Id} {x : Id} {w : Nat} (width : 0 < w)
    (found : xs[xs.length - 1]? = some x) : x ∈ lastWindow xs w := by
  apply List.mem_iff_getElem?.mpr
  refine ⟨xs.length - 1 - (xs.length - w), ?_⟩
  rw [lastWindow, List.getElem?_drop,
    show xs.length - w + (xs.length - 1 - (xs.length - w)) = xs.length - 1 by omega]
  exact found

/-- Read off the required edges for zero-based chunk `i`. No other grant
can replace its own. Reuse also requires the old send at `i - slots` and
either its arrival or the corresponding copy on the receiver. -/
theorem required_edges {d c : StageDependencies} {joins : Table}
    {grants data copies : List Id} {slots i : Nat} (rule : permitted d c joins grants data copies slots)
    (positive : 0 < slots) (size : grants.length ≤ data.length) (length : grants.length = i + 1) :
    (∀ grant, grants[i]? = some grant → grant ∈ keys joins d.inbound) ∧
    (slots ≤ i → ∀ old, data[i - slots]? = some old →
      old ∈ keys joins d.local ∧
        (if copies = [] then old ∈ keys joins c.inbound
         else ∃ k, copies[i - slots]? = some k ∧ c.local = .One k)) := by
  constructor
  · intro grant found
    exact rule.1.subset (last_mem positive (by simpa [length] using found))
  intro late old found
  obtain ⟨free, sent⟩ := rule.2 (by omega)
  let prev := data.take (grants.length - slots)
  have len : prev.length = i - slots + 1 := by simp only [prev, List.length_take]; omega
  have last : prev[prev.length - 1]? = some old := by
    rw [len, Nat.add_sub_cancel, show prev = data.take (grants.length - slots) by rfl,
      List.getElem?_take_of_lt (by omega)]
    exact found
  refine ⟨sent.subset (last_mem (by decide) last), ?_⟩
  change released c joins prev copies slots at free
  unfold released at free
  split <;> rename_i h <;> simp only [h, ite_true, ite_false] at free
  · rw [free.2]
    exact last_mem positive last
  · obtain ⟨_, k, single, index⟩ := free
    exact ⟨k, by simpa [len] using index, single⟩

/-- Read the accepted IDs in connection order. The data flow covers the
specification's grant window. On reuse the old send is required locally,
and the grant's two lists are exactly the specified release waits. -/
theorem validated_slots (cfg : RendezvousSpec.Config) (sizes : List Nat)
    (grant sent copy : Nat → Id) (i n : Nat) (index : i < n)
    (d c : StageDependencies) (joins grants data copies : Table) (slots : Usize)
    (width : slots.val = cfg.slots) (positive : 0 < cfg.slots)
    (g : grants.val = (List.range (i + 1)).map grant)
    (s : data.val = (List.range n).map sent)
    (t : copies.val = if cfg.consumeNs = 0 then [] else (List.range n).map copy)
    (di : Fits joins d.inbound) (dl : Fits joins d.local) (ci : Fits joins c.inbound)
    (accepted : window d c joins grants data copies slots = ok true) :
    let dataWait := RendezvousSpec.needs cfg sizes (.data i)
    let grantWait := RendezvousSpec.needs cfg sizes (.cts i)
    (dataWait.granted.map grant).Sublist (keys joins d.inbound) ∧
    grant i ∈ keys joins d.inbound ∧
    (cfg.slots ≤ i →
      sent (i - cfg.slots) ∈ keys joins d.local ∧
      keys joins c.inbound = grantWait.delivered.map sent ∧
      keys joins c.local = grantWait.copied.map copy) := by
  have len : grants.val.length = i + 1 := by simp [g]
  have size : grants.val.length ≤ data.val.length := by simp [len, s]; omega
  obtain ⟨b, call, rule⟩ := window_spec d c joins grants data copies slots di dl ci
    (by rw [width]; exact positive) (by omega) size (by rw [t]; split <;> simp [s])
  rw [accepted, Result.ok.injEq] at call
  have okWindow := rule.mp call.symm
  rw [width] at okWindow
  obtain ⟨own, reuse⟩ := required_edges okWindow positive size len
  refine ⟨?_, own (grant i) (by rw [g]; simp), ?_⟩
  · have cover := okWindow.1
    rw [g, lastWindow_through] at cover
    exact cover
  intro late
  have prior : i - cfg.slots < n := by omega
  have dataId : data.val[i - cfg.slots]? = some (sent (i - cfg.slots)) := by
    simp [s, List.getElem?_range prior]
  obtain ⟨sentBefore, _⟩ := reuse late _ dataId
  refine ⟨sentBefore, ?_⟩
  have free := (okWindow.2 (by omega)).1
  rw [len, s, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)] at free
  simp only [RendezvousSpec.needs, RendezvousSpec.consumedNeeds]
  by_cases mode : cfg.consumeNs = 0
  · rw [t, ite_eq_left mode, released, ite_eq_left rfl, lastWindow_through] at free
    rw [free.2, free.1]
    simp [mode, keys]
  · have ne : copies.val ≠ [] := by
      intro empty
      have count : copies.val.length = n := by simp [t, mode]
      rw [empty, List.length_nil] at count
      omega
    rw [released, ite_eq_right ne] at free
    obtain ⟨none, k, single, atIndex⟩ := free
    have count : i + 1 - cfg.slots = i - cfg.slots + 1 := by omega
    simp only [List.length_map, List.length_range, count, Nat.add_sub_cancel, t, ite_eq_right mode,
      List.getElem?_map, List.getElem?_range prior, Option.map_some, Option.some.injEq] at atIndex
    simp [mode, none, single, ← atIndex, keys, RendezvousSpec.through, count]

end StageProof.Window
