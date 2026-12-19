import Proof.Pfc.ValidatedRacers

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.reserve

/-- The assignment table is keyed by u32 lane numbers. The Rust sweep
visits *all* channels, even those that declare no controller. Model the
actual cast, without assuming an upper bound on the channel table.
Declared PFC lane numbers themselves are u32. -/
def laneWork (v : Commands) (i : Nat) (w : ControlWork) : LaneWork :=
  ⟨w.frames.val, commands v (i % 2^32)⟩

def hostLanes (v : Commands) (target : Nat) :
    Nat → List RemoteChannel → List ControlWork → List LaneWork
  | i, c :: cs, w :: ws =>
    let tail := hostLanes v target (i + 1) cs ws
    if c.target.val = target then laneWork v i w :: tail else tail
  | _, _, _ => []

def LaneWork.all (w : LaneWork) : Nat := w.fresh + w.imported.length

private theorem writeback {α : Type} {s : Slice α} {i : Usize} {old : α} {back : α → Slice α}
    (run : s.index_mut_usize i = ok (old, back)) :
    s.val[i.val]? = some old ∧ ∀ new, (back new).val = s.val.set i.val new := by
  rw [Slice.index_mut_usize] at run
  obtain ⟨x, index, run⟩ := bound run
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ok.injEq.mp run
  exact ⟨read index, fun _ => Slice.set_val_eq ..⟩

variable {H : Type} {ops : History H} {cur : Option H} {v : Commands}
  {nodes : Slice NodeDescriptor} {channels : Slice RemoteChannel} {work : Slice ControlWork}
  {node : NodeDescriptor} {target : Nat} {out : Slice (U128 × U128)}

private theorem over_channels
    (commandsRead : ReadsCommands ops cur v)
    (valid : ∀ c ∈ channels.val, c.target.val < nodes.val.length)
    (aligned : work.val.length = channels.val.length)
    (atNode : nodes.val[target]? = some node) (host : node.kind = .Host)
    (start : Slice (U128 × U128)) (old : U128 × U128)
    (present : start.val[target]? = some old) (i : Usize)
    (run : wakes_loop ops nodes channels work cur start i = ok out) :
    let lanes := hostLanes v target i.val (channels.val.drop i.val) (work.val.drop i.val)
    ∃ row, out.val[target]? = some row ∧
      row.1.val = old.1.val + (lanes.map LaneWork.all).sum ∧
      row.2.val = (lanes.map LaneWork.racers).foldl max old.2.val := by
  rw [wakes_loop] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stop =>
    rw [← ok.injEq.mp run]
    refine ⟨old, present, ?_⟩
    simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt stop), hostLanes]
  case isTrue more =>
    have inside : i.val < work.val.length := by omega
    let w := work.val[i.val]
    obtain ⟨c, get, run⟩ := bound run
    have channel := (List.getElem?_eq_some_iff.mp (read get)).choose_spec
    have targetFits := valid c (channel ▸ List.getElem_mem more)
    have width := widen_link c.target (by scalar_tac)
    obtain ⟨next, step, inc⟩ := increment i (by scalar_tac)
    simp only [lift, step, bind_ok] at run
    obtain ⟨n, found, run⟩ := bound run
    have nodeAt := read found
    rw [width] at nodeAt
    obtain ⟨isHost, decideHost, run⟩ := bound run
    obtain ⟨mid, change, run⟩ := bound run
    let lane := laneWork v i.val w
    suffices update : ∃ value, mid.val[target]? = some value ∧
        (if c.target.val = target then
           value.1.val = old.1.val + lane.all ∧ value.2.val = max old.2.val lane.racers
         else value = old) by
      obtain ⟨value, atTarget, moved⟩ := update
      obtain ⟨row, final, total, largest⟩ :=
        over_channels commandsRead valid aligned atNode host mid value atTarget next run
      refine ⟨row, final, ?_⟩
      simp only [List.drop_eq_getElem_cons more, channel, List.drop_eq_getElem_cons inside,
        hostLanes, ← inc]
      split at moved
      case isTrue same =>
        rw [ite_eq_left same, List.map_cons, List.sum_cons, List.map_cons, List.foldl_cons,
          total, largest, moved.1, moved.2, Nat.add_assoc]
        exact ⟨rfl, rfl⟩
      case isFalse other =>
        rw [ite_eq_right other, total, largest, moved]
        exact ⟨rfl, rfl⟩
    split at change
    case isFalse skipped =>
      rw [← ok.injEq.mp change]
      have away : c.target.val ≠ target := by
        intro same
        rw [same, atNode, Option.some.injEq] at nodeAt
        rw [← nodeAt, host] at decideHost
        exact skipped (ok.injEq.mp decideHost).symm
      exact ⟨old, present, by rw [ite_eq_right away]⟩
    case isTrue =>
      obtain ⟨⟨⟨a, b⟩, back⟩, entry, change⟩ := bound change
      obtain ⟨prior, write⟩ := writeback entry
      rw [width] at prior
      simp only [uncurry, Slice.index_usize, Slice.getElem?_Usize_eq,
        List.getElem?_eq_getElem inside, bind_ok] at change
      obtain ⟨⟨all, racing⟩, counted, change⟩ := bound change
      obtain ⟨amount, racers⟩ := lane_racers commandsRead counted
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq] at amount racers
      simp only [uncurry] at change
      obtain ⟨sum, add, change⟩ := bound change
      rw [← ok.injEq.mp change, write, width]
      by_cases same : c.target.val = target
      · rw [same, present, Option.some.injEq] at prior
        simp only [same, prior, ↓reduceIte]
        have hi := (List.getElem?_eq_some_iff.mp present).choose
        refine ⟨(sum, core.cmp.impls.OrdU128.max b racing), by simp [hi], ?_, ?_⟩
        · exact (plus_wide add).trans (congrArg (a.val + ·) amount)
        · rw [core.cmp.impls.OrdU128.max_val, racers]
          rfl
      · exact ⟨old, by simp [same, present], by rw [ite_eq_right same]⟩
termination_by channels.val.length - i.val
decreasing_by omega

private theorem classes (xs : List Bool) :
    xs.length = (xs.filter (!·)).length + (xs.filter id).length := by
  induction xs with
  | nil => rfl
  | cons b tail ih => cases b <;> simp <;> omega

theorem all_frames (lanes : List LaneWork) :
    (lanes.map LaneWork.all).sum =
      (lanes.map fun lane => (lane.imported.filter (!·)).length).sum +
      (lanes.map LaneWork.racers).sum := by
  induction lanes with
  | nil => rfl
  | cons lane tail ih =>
    have exactly := classes lane.imported
    simp only [List.map_cons, List.sum_cons, ih, LaneWork.all, LaneWork.racers]
    omega

theorem max_at_most_sum (xs : List Nat) (a : Nat) : xs.foldl max a ≤ a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons h tail ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have next := ih (max a h)
    omega

/-- The actual target-host slot, computed in one pass over the global
channel table. The largest racing count excludes imported RESUMEs. -/
theorem wakes_exact {initial : Slice (U128 × U128)}
    (commandsRead : ReadsCommands ops cur v)
    (valid : ∀ c ∈ channels.val, c.target.val < nodes.val.length)
    (aligned : work.val.length = channels.val.length)
    (atNode : nodes.val[target]? = some node) (host : node.kind = .Host)
    (zero : initial.val[target]? = some (0#u128, 0#u128))
    (run : wakes ops nodes channels work cur initial = ok out) :
    let lanes := hostLanes v target 0 channels.val work.val
    ∃ row, out.val[target]? = some row ∧
      row.1.val = (lanes.map LaneWork.all).sum ∧
      row.2.val = (lanes.map LaneWork.racers).foldl max 0 ∧
      row.2.val ≤ row.1.val ∧ row.1.val - row.2.val = wakeups lanes := by
  intro lanes
  obtain ⟨row, present, total, largest⟩ :=
    over_channels commandsRead valid aligned atNode host initial _ zero 0#usize run
  have amount : row.1.val = (lanes.map LaneWork.all).sum := by simpa [lanes] using total
  have biggest : row.2.val = (lanes.map LaneWork.racers).foldl max 0 := by
    simpa [lanes] using largest
  refine ⟨row, present, amount, biggest, ?_⟩
  rw [amount, biggest, all_frames, wakeups]
  have bound := max_at_most_sum (lanes.map LaneWork.racers) 0
  omega

end PfcControl.Validated
