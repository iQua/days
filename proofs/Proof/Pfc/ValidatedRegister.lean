import Proof.Pfc.ValidatedTable

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control

variable {T L M : Type} {ops : Timeline T} (db : Tables ops)
  {find : Last L} {last : L} {first : U64} {dd : Slice RemoteChannel}
  {work : Slice ControlWork} {src dst : T}

private def key (n : NodeId) (m : PfcIngressState) (p : Usize) : Key :=
  (n, m.controlled_link, UScalar.cast .U8 p)

def start (m : PfcIngressState) (p : Usize) (h : p.val < 8)
    (first last delay : U64) : Result (Option Window) :=
  Window.new first last delay (m.pause_asserted.val[p.val]'(by simpa using h))
    (m.xoff_threshold_bytes.val[p.val]'(by simpa using h))
    (m.occupancy_bytes.val[p.val]'(by simpa using h))

/-- A pass over the remaining priorities preserves the other lanes and
earlier classes. It schedules every nonempty active window. -/
private theorem cells {src : T} (owner : NodeId) (m : PfcIngressState) (delay : U64)
    (j : Usize)
    (run : register_loop find ops first owner m.controlled_link m.xoff_threshold_bytes
      m.occupancy_bytes m.pause_asserted work last src m.control_channel_index delay j = ok dst) :
    db.busy dst = db.busy src ∧
    (∀ k : Key, (k.1 ≠ owner ∨ k.2.1 ≠ m.controlled_link ∨ k.2.2.val < j.val) →
       db.slot dst k = db.slot src k) ∧
    ∀ p : Usize, ∀ h : p.val < 8, j.val ≤ p.val → ∀ cw time w,
      work.val[m.control_channel_index.val]? = some cw →
      cw.active.val[p.val]'(by simpa using h) = true →
      find.call last (m.control_channel_index, UScalar.cast .U8 p) = ok (some time) →
      start m p h first time delay = ok (some w) → db.slot dst (key owner m p) = some w := by
  rw [register_loop] at run
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 by rfl] at run
  split at run
  · rename_i h
    simp only [lift, bind_ok] at run
    obtain ⟨cw, found, run⟩ := bound run
    have row := read found
    rw [lane_width] at row
    simp only [Admission.index_slot _ j h, bind_ok] at run
    obtain ⟨mid, change, run⟩ := bound run
    obtain ⟨next, inc, succ⟩ := increment j (by scalar_tac)
    simp only [inc, bind_ok] at run
    have frame : db.busy mid = db.busy src ∧
        ∀ k, k ≠ key owner m j → db.slot mid k = db.slot src k := by
      have same (e : ok src = ok mid) : db.busy mid = db.busy src ∧
          ∀ k, k ≠ key owner m j → db.slot mid k = db.slot src k := by
        rw [← ok.injEq.mp e]
        exact ⟨rfl, fun _ _ => rfl⟩
      split at change
      · obtain ⟨o, _, change⟩ := bound change
        cases o with
        | none => exact same change
        | some t =>
          obtain ⟨maybe, _, change⟩ := bound change
          cases maybe with
          | none => exact same change
          | some w =>
            obtain ⟨b, s⟩ := db.insert _ _ _ _ change
            exact ⟨b, fun k ne => (s k).trans (ite_eq_right ne)⟩
      · exact same change
    obtain ⟨busy, preserved, all⟩ := cells owner m delay next run
    refine ⟨busy.trans frame.1, ?_, ?_⟩
    · intro k different
      refine (preserved k ?_).trans (frame.2 k ?_)
      · rcases different with e | e | e
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr (by omega))
      · rintro rfl
        simp [key, narrow _ h] at different
    intro p hp ge other time w atLane enabled pending openWindow
    rcases Nat.eq_or_lt_of_le ge with equal | lt
    · have eq := (UScalar.eq_equiv _ _).mpr equal
      subst p
      have : other = cw := Option.some.inj (atLane.symm.trans row)
      subst other
      unfold start at openWindow
      simp only [enabled, ↓reduceIte, pending, bind_ok, openWindow] at change
      have keep := preserved (key owner m j) (.inr (.inr (by simp [key, narrow _ h, succ])))
      exact keep.trans (((db.insert _ _ _ _ change).2 _).trans (ite_eq_left rfl))
    · exact all p hp (by omega) other time w atLane enabled pending openWindow
  · rename_i stop
    rw [ok.injEq.mp run]
    exact ⟨rfl, fun _ _ => rfl, fun _ _ _ => by omega⟩
termination_by 8 - j.val
decreasing_by omega

/-- Every selected, active lane enters the actual schedule when it has
a deadline to check. Neither the monitor iterator nor the last-time
lookup supplies a decision about the deadline. -/
theorem registered {next : Monitors M} {it : M} {entries : List (NodeId × PfcIngressState)}
    (owner : NodeId) (m : PfcIngressState) (p : Usize) (h : p.val < 8)
    (channel : RemoteChannel) (cw : ControlWork) (time : U64) (w : Window)
    (lane : dd.val[m.control_channel_index.val]? = some channel)
    (atLane : work.val[m.control_channel_index.val]? = some cw)
    (enabled : cw.active.val[p.val]'(by simpa using h) = true)
    (pending : find.call last (m.control_channel_index, UScalar.cast .U8 p) = ok (some time))
    (openWindow : start m p h first time channel.min_delay_ns = ok (some w))
    (enum : Enumerates next it entries)
    (unique : ∀ n i, (n, i) ∈ entries → n = owner →
      i.controlled_link = m.controlled_link → i = m)
    (seen : (owner, m) ∈ entries ∨ db.slot src (owner, m.controlled_link, UScalar.cast .U8 p) = some w)
    (run : check_loop0 next find ops it last src dd work first = ok dst) :
    db.busy dst = db.busy src ∧ db.slot dst (owner, m.controlled_link, UScalar.cast .U8 p) = some w := by
  induction entries generalizing it src with
  | nil =>
    obtain ⟨done, doneAt⟩ := enum
    rw [check_loop0] at run
    simp only [doneAt, bind_ok, uncurry, ok.injEq] at run
    subst src
    exact ⟨rfl, seen.resolve_left (by simp)⟩
  | cons x xs ih =>
    obtain ⟨n, i⟩ := x
    obtain ⟨it', head, tail⟩ := enum
    rw [check_loop0] at run
    simp only [head, bind_ok, uncurry, register, lift] at run
    obtain ⟨mid, init, run⟩ := bound run
    obtain ⟨c, found, pass⟩ := bound init
    obtain ⟨busy, keep, scheduled⟩ := cells db n i c.min_delay_ns 0#usize pass
    have recorded : (owner, m) ∈ xs ∨ db.slot mid (key owner m p) = some w := by
      by_cases equal : n = owner ∧ i.controlled_link = m.controlled_link
      · have same := unique n i (.head _) equal.1 equal.2
        obtain ⟨rfl, _⟩ := equal
        subst i
        have exactLane := read found
        rw [lane_width] at exactLane
        have : c = channel := Option.some.inj (exactLane.symm.trans lane)
        subst c
        exact .inr (scheduled p h (Nat.zero_le _) cw time w atLane enabled pending openWindow)
      have different : (owner, m) ≠ (n, i) := by
        rintro same
        cases same
        exact equal ⟨rfl, rfl⟩
      rcases seen with mem | set
      · exact .inl ((List.mem_cons.mp mem).resolve_left different)
      · refine .inr ((keep (key owner m p) ?_).trans set)
        simp only [key]
        tauto
    obtain ⟨same, installed⟩ :=
      ih tail (fun a b present => unique a b (.tail _ present)) recorded run
    exact ⟨same.trans busy, installed⟩

end PfcControl.Validated
