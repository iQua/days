import Proof.Pfc.ValidatedOrigin
import Proof.Pfc.ValidatedReconcile

/-! How many control frames can still arrive at a host. The validator adds,
for each lane into the host, the frames that the monitor can still send and
the frames that are on the way. -/

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.reserve

/-- The pending assignments of a lane and a priority, in event order. -/
abbrev Commands := Nat → Nat → List Bool

/-- No history means that the table of pending commands is empty. Otherwise
a lookup returns the assignments of its key. -/
def ReadsCommands {H : Type} (ops : History H) (history : Option H) (v : Commands) : Prop :=
  match history with
  | none => ∀ lane p, v lane p = []
  | some ctx => ∀ lane p xs, ops.call ctx (lane, p) = ok xs → xs.val = v lane.val p.val

/-- The assignments of a lane that have not arrived, over all priorities. -/
def onTheWay (v : Commands) (lane : Nat) : Nat :=
  ((List.range 8).map fun p => (v lane p).length).sum

/-- **The control frames that can still arrive at a node**, over its lanes from number `i` on: those that the switch at the
other end can send, and those on the way. The Rust code reads the frames on the way under the number of the lane as 32 bits. -/
def stillArriving (v : Commands) (target : Nat) : Nat → List RemoteChannel → List ControlWork → Nat
  | i, c :: cs, w :: ws =>
    (if c.target.val = target then w.frames.val + onTheWay v (i % 2^32) else 0) + stillArriving v target (i + 1) cs ws
  | _, _, _ => 0

variable {H : Type} {ops : History H} {cur : Option H} {v : Commands}
  {nodes : Slice NodeDescriptor} {channels : Slice RemoteChannel} {work : Slice ControlWork}
  {node : NodeDescriptor} {target : Nat}

private theorem stored {α : Type} {s out : Slice α} {i : Usize} {x : α} (run : s.update i x = ok out) :
    i.val < s.val.length ∧ out.val = s.val.set i.val x := by
  unfold Slice.update at run
  split at run
  · simp at run
  · rename_i y at'
    have := ok.injEq.mp run
    subst this
    exact ⟨(List.getElem?_eq_some_iff.mp (by simpa using at')).choose, by simp⟩

private theorem over_priorities {ctx : H}
    (reads : ∀ lane p xs, ops.call ctx (lane, p) = ok xs → xs.val = v lane.val p.val)
    {bounds out : Slice U128} {i at_ : Usize} {old : U128} (priority : U8) (small : priority.val ≤ 8)
    (present : bounds.val[at_.val]? = some old)
    (run : controls_loop0_loop0 ops ctx bounds i at_ priority = ok out) :
    ∃ row, out.val[at_.val]? = some row ∧
      row.val = old.val + (((List.range 8).drop priority.val).map fun p => (v (i.val % 2^32) p).length).sum ∧
      ∀ j, j ≠ at_.val → out.val[j]? = bounds.val[j]? := by
  rw [controls_loop0_loop0] at run
  split at run
  case isFalse stop =>
    have last : 8 ≤ priority.val := by scalar_tac
    rw [← ok.injEq.mp run]
    refine ⟨old, present, ?_, fun _ _ => rfl⟩
    rw [List.drop_eq_nil_of_le (by simpa using last)]
    simp
  case isTrue more =>
    have more : priority.val < 8 := by scalar_tac
    simp only [lift, bind_ok] at run
    obtain ⟨xs, call, run⟩ := bound run
    obtain ⟨x, get, run⟩ := bound run
    obtain ⟨y, add, run⟩ := bound run
    obtain ⟨s, put, run⟩ := bound run
    obtain ⟨p, step, run⟩ := bound run
    have pv : p.val = priority.val + 1 := by
      have := UScalar.add_equiv priority 1#u8
      rw [step] at this
      simpa using this.2.1
    obtain ⟨inside, at'⟩ := stored put
    obtain ⟨row, final, total, others⟩ := over_priorities reads p (by omega) (old := y) (by rw [at']; simp [inside]) run
    have same : x = old := by
      have := read get
      rw [present] at this
      exact (Option.some.inj this).symm
    refine ⟨row, final, ?_, fun j away => by rw [others j away, at', List.getElem?_set_ne (Ne.symm away)]⟩
    have length := reads _ _ _ call
    have amount := plus_wide add
    have wide : (UScalar.cast .U128 (Slice.len xs)).val = (v (i.val % 2^32) priority.val).length := by
      rw [← show (UScalar.cast .U32 i).val = i.val % 2^32 by rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq], ← length]
      have wide : Usize.max < 2^128 := by
        rcases System.Platform.numBits_eq with p | p <;> simp [Usize.max, Usize.numBits, p]
      rw [UScalar.cast_val_eq, Slice.len_val, UScalarTy.U128_numBits_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt xs.property wide)
    rw [total, amount, wide, same, pv,
      List.drop_eq_getElem_cons (show priority.val < (List.range 8).length by simpa using more), List.map_cons,
      List.sum_cons, List.getElem_range, Nat.add_assoc]
termination_by 8 - priority.val
decreasing_by omega

private theorem over_lanes
    (reads : ReadsCommands ops cur v)
    (valid : ∀ c ∈ channels.val, c.target.val < nodes.val.length)
    (aligned : work.val.length = channels.val.length)
    (atNode : nodes.val[target]? = some node) (host : node.kind = .Host)
    {bounds out : Slice U128} {old : U128} (present : bounds.val[target]? = some old) (i : Usize)
    (run : controls_loop0 ops nodes channels work cur bounds i = ok out) :
    ∃ row, out.val[target]? = some row ∧
      row.val = old.val + stillArriving v target i.val (channels.val.drop i.val) (work.val.drop i.val) := by
  rw [controls_loop0] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stop =>
    rw [← ok.injEq.mp run]
    exact ⟨old, present, by simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt stop), stillArriving]⟩
  case isTrue more =>
    have inside : i.val < work.val.length := by omega
    obtain ⟨c, get, run⟩ := bound run
    have channel := (List.getElem?_eq_some_iff.mp (read get)).choose_spec
    have fits := valid c (channel ▸ List.getElem_mem more)
    have width := widen_link c.target (by scalar_tac)
    obtain ⟨next, step, inc⟩ := increment i (by scalar_tac)
    simp only [lift, step, bind_ok] at run
    obtain ⟨n, found, run⟩ := bound run
    have nodeAt := read found
    rw [width] at nodeAt
    obtain ⟨isHost, decideHost, run⟩ := bound run
    -- What this lane adds.
    suffices one : ∃ mid value, controls_loop0 ops nodes channels work cur mid next = ok out ∧
        mid.val[target]? = some value ∧
        value.val = old.val + if c.target.val = target then work.val[i.val].frames.val + onTheWay v (i.val % 2^32) else 0 by
      obtain ⟨mid, value, rest, atTarget, amount⟩ := one
      obtain ⟨row, final, total⟩ := over_lanes reads valid aligned atNode host atTarget next rest
      refine ⟨row, final, ?_⟩
      rw [total, amount, List.drop_eq_getElem_cons more, List.drop_eq_getElem_cons inside, stillArriving, channel, inc,
        Nat.add_assoc]
    split at run
    case isFalse skipped =>
      refine ⟨bounds, old, run, present, ?_⟩
      have away : c.target.val ≠ target := by
        intro same
        rw [same, atNode, Option.some.injEq] at nodeAt
        rw [← nodeAt, host] at decideHost
        exact skipped (ok.injEq.mp decideHost).symm
      rw [ite_eq_right away, Nat.add_zero]
    case isTrue =>
      obtain ⟨w, frames, run⟩ := bound run
      have w' : w = work.val[i.val] := by
        have := read frames
        rw [List.getElem?_eq_getElem inside] at this
        exact (Option.some.inj this).symm
      obtain ⟨x, got, run⟩ := bound run
      obtain ⟨y, add, run⟩ := bound run
      obtain ⟨⟨z, back⟩, entry, run⟩ := bound run
      have at' : bounds.val[(UScalar.cast .Usize c.target).val]? = some x := read got
      obtain ⟨within, write⟩ : (UScalar.cast .Usize c.target).val < bounds.val.length ∧
          ∀ new, (back new).val = bounds.val.set (UScalar.cast .Usize c.target).val new := by
        rw [Slice.index_mut_usize] at entry
        obtain ⟨_, index, entry⟩ := bound entry
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ok.injEq.mp entry
        exact ⟨(List.getElem?_eq_some_iff.mp (read index)).choose, fun _ => Slice.set_val_eq ..⟩
      have amount : y.val = x.val + work.val[i.val].frames.val := by
        rw [plus_wide add, ← w']
        rfl
      rw [width] at at' within write
      -- The bounds of the other nodes stay.
      have keeps : c.target.val ≠ target → (back y).val[target]? = some old := fun away => by
        rw [write, List.getElem?_set_ne away, present]
      have adds : c.target.val = target → (back y).val[target]? = some y ∧ x = old := fun same => by
        subst same
        rw [present] at at'
        exact ⟨by rw [write]; simp [within], (Option.some.inj at').symm⟩
      cases cur with
      | none =>
        simp only at run
        have empty : onTheWay v (i.val % 2^32) = 0 := by
          simp only [onTheWay, show ∀ lane p, v lane p = [] from reads, List.length_nil]
          rfl
        by_cases same : c.target.val = target
        · obtain ⟨new, rfl⟩ := adds same
          exact ⟨_, y, run, new, by rw [ite_eq_left same, amount, empty, Nat.add_zero]⟩
        · exact ⟨_, old, run, keeps same, by rw [ite_eq_right same, Nat.add_zero]⟩
      | some ctx =>
        simp only at run
        obtain ⟨mid, pending, run⟩ := bound run
        have at_ : (back y).val[(UScalar.cast .Usize c.target).val]? = some y := by
          rw [width, write]
          simp [within]
        obtain ⟨row, new, total, others⟩ := over_priorities reads 0#u8 (by simp) at_ pending
        rw [width] at new others
        by_cases same : c.target.val = target
        · obtain ⟨_, rfl⟩ := adds same
          subst same
          refine ⟨_, row, run, new, ?_⟩
          rw [ite_eq_left rfl, total, amount, Nat.add_assoc]
          rfl
        · exact ⟨_, old, run, by rw [others _ (Ne.symm same), keeps same], by rw [ite_eq_right same, Nat.add_zero]⟩
termination_by channels.val.length - i.val
decreasing_by omega

/-- **`reserve::controls` counts for each host exactly the control frames that can still arrive there.** -/
theorem controls_exact {bounds out : Slice U128} {old : U128}
    (reads : ReadsCommands ops cur v)
    (valid : ∀ c ∈ channels.val, c.target.val < nodes.val.length)
    (aligned : work.val.length = channels.val.length)
    (atNode : nodes.val[target]? = some node) (host : node.kind = .Host)
    (present : bounds.val[target]? = some old)
    (run : controls ops nodes channels work cur bounds = ok out) :
    ∃ row, out.val[target]? = some row ∧ row.val = old.val + stillArriving v target 0 channels.val work.val := by
  simpa using over_lanes reads valid aligned atNode host present 0#usize run

end PfcControl.Validated
