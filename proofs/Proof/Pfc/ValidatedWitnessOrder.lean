import Proof.Pfc.ValidatedWitnessWork

/-! The sparse order check on the FIFO checkpoint. -/

namespace PfcControl.Validated.Witness

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control
open RustTime.validate.pfc RustTime.validate.pfc.forecast

/-- A concrete instance of the two ordinary temporary tables. Each
write shadows the previous value and a removal visits the head. -/
private abbrev Agenda := List (Key × Window) × (NodeId → Option U64)
private def clear : Agenda := ([], fun _ => none)

private def timeline : Timeline Agenda where
  insert s k w := ok ((k, w) :: s.1, s.2)
  empty s := ok s.1.isEmpty
  get s k := ok (s.1.lookup k, fun v =>
    match v with | none => s | some w => ((k, w) :: s.1, s.2))
  pop s := ok (s.1.head?, (s.1.tail, s.2))
  complete s n time := ok (s.1, fun i => if i = n then some time else s.2 i)
  completion s n := ok (s.2 n)

private theorem listed (xs : List (Key × Window)) (k j : Key) (w : Window) :
    ((k, w) :: xs).lookup j = if j = k then some w else xs.lookup j := by
  by_cases same : j = k
  · simp [List.lookup, same]
  · rw [List.lookup, show (j == k) = false by simp [same], ite_eq_right same]

private def maps : Tables timeline where
  slot s k := s.1.lookup k
  busy s := s.2
  size s := s.1.length
  insert := by
    intro s k w t h
    rw [← ok.injEq.mp h]
    exact ⟨rfl, fun j => listed _ _ j _⟩
  empty := by
    intro s h
    simp [timeline] at h
    simp [h]
  get := by
    intro s k old back h
    simp [timeline] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    intro v kept
    cases v with
    | some => exact ⟨rfl, fun j => listed _ _ j _⟩
    | none =>
      have missing : s.1.lookup k = none := by
        cases read : s.1.lookup k <;> simp [read] at kept ⊢
      refine ⟨rfl, ?_⟩
      intro j
      split
      · subst j
        exact missing
      · rfl
  popEmpty := by
    rintro ⟨xs, f⟩ t h
    cases xs <;> simp [timeline] at *
  pop := by
    rintro ⟨xs, f⟩ k w t h
    cases xs with
    | nil => simp [timeline] at h
    | cons entry tail =>
      simp [timeline] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp, by simp, rfl, ?_⟩
      intro j ne
      rw [listed, ite_eq_right ne]
  complete := by
    intro s n time t h
    rw [← ok.injEq.mp h]
    exact ⟨rfl, fun _ => rfl⟩
  completion := fun _ _ _ h => (ok.injEq.mp h).symm

private def last : Last Map := reader fun s k => deadline (s k)
private def arrival : Arrival Unit :=
  reader fun _ e =>
    let d := routes.packet e.payload
    (routes.flow d.flow, d, routes.hop e d)

private def cutEvents := Slice.from events (by change 16 ≤ Usize.max; scalar_tac)
private def cutLinks := Slice.from links (by change 18 ≤ Usize.max; scalar_tac)
private def cutChannels := Slice.from channels (by change 14 ≤ Usize.max; scalar_tac)

/-- Leave the rest of the channel table arbitrary. Only the two
verified entries of controller 14 are fixed. -/
private def bill (others : Nat → ControlWork) :=
  Slice.from ((List.range 14).map fun i => if i = 9 then output else if i = 10 then blank else others i)
    (by simp; scalar_tac)

open private PfcControl.InFlight.difference from Proof.Pfc.InFlightRefinement

private theorem no_window (n : NodeId) (m : PfcIngressState) (delay : U64)
    {charges : Slice ControlWork} {cw : ControlWork}
    (row : charges.val[m.control_channel_index.val]? = some cw) (p : Usize) :
    register_loop last timeline pending.key.time_ns n m.controlled_link m.xoff_threshold_bytes
      m.occupancy_bytes m.pause_asserted charges saved clear m.control_channel_index delay p =
      ok clear := by
  rw [register_loop]
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl]
  split
  case isFalse => rfl
  case isTrue small =>
    have slot := at_index (xs := charges) (i := UScalar.cast .Usize m.control_channel_index)
      (a := cw) (by rwa [lane_width])
    obtain ⟨q, step, inc⟩ := increment p (by scalar_tac)
    have more := no_window n m delay row q
    have read : last.call saved (m.control_channel_index, UScalar.cast .U8 p) = ok none ∨
        last.call saved (m.control_channel_index, UScalar.cast .U8 p) = ok (some pending.key.time_ns) := by
      simp only [last, reader, saved]
      split
      · exact .inr rfl
      · exact .inl rfl
    rcases read with date | date <;>
      simp only [lift, bind_ok, slot, Admission.index_slot _ _ small, step, date, more,
        Window.new, UScalar.le_equiv, PfcControl.InFlight.difference, Nat.sub_le, ↓reduceIte,
        ite_self]
termination_by 8 - p.val
decreasing_by omega

private theorem swept (others : Nat → ControlWork) (xs : List Ingress)
    (fits : ∀ x ∈ xs, x.2.control_channel_index.val < 14) :
    check_loop0 items last timeline xs saved clear cutChannels (bill others) pending.key.time_ns =
      ok clear := by
  induction xs with
  | nil => rw [check_loop0]; simp [items, uncurry]
  | cons x tail ih =>
    obtain ⟨n, m⟩ := x
    have h := fits (n, m) (.head _)
    have lane : m.control_channel_index.val < cutChannels.val.length := h
    have slot : m.control_channel_index.val < (bill others).val.length := by simpa [bill] using h
    have lookup := at_index (xs := cutChannels) (i := UScalar.cast .Usize m.control_channel_index)
      (a := cutChannels.val[m.control_channel_index.val]) (by
        rw [lane_width]
        exact List.getElem?_eq_getElem lane)
    have charge := List.getElem?_eq_getElem slot
    have fast := no_window n m (cutChannels.val[m.control_channel_index.val]).min_delay_ns
      (charges := bill others) charge 0#usize
    rw [check_loop0]
    simp only [items, List.head?_cons, List.tail_cons, uncurry, bind_ok, register, lift, lookup, fast]
    exact ih (fun entry mem => fits _ (.tail _ mem))

private theorem checked (others : Nat → ControlWork) :
    check items last arrival timeline cutEvents (cutChannels, bill others) cutLinks
      monitors saved () clear = ok (none, clear) := by
  have first : cutEvents.index_usize 0#usize = ok pending := rfl
  have run := swept others monitors (by decide)
  simp only [check, uncurry, first, bind_ok, run, show timeline.empty clear = ok true from rfl,
    ↓reduceIte]

/-- On the unedited cut the pending PAUSE is itself the first event.
The actual active class reaches the short-window branch of the sparse
sweep. No assumption about other controllers' work is necessary. -/
def OrderRun : Prop :=
  ∀ others : Nat → ControlWork,
    check items last arrival timeline cutEvents (cutChannels, bill others) cutLinks
      monitors saved () clear = ok (none, clear) ∧
    InFlight.Ordered (cutLane pending.key.time_ns pending.key.time_ns 64#u64 node.id
      (link 5#u64 12#u64) true (events.map routes.row))
      (Admission.monitors ingress 3) (wire 14 5 3 (events.map routes.row))

theorem order_run : OrderRun := by
  intro others
  refine ⟨checked others, ?_⟩
  have here : (node.id, ingress) ∈ monitors := .tail _ (.head _)
  have separateKeys : monitors.Pairwise separate := by unfold separate; decide
  have time : last.call saved (ingress.control_channel_index, UScalar.cast .U8 3#usize) =
      ok (some pending.key.time_ns) := by
    rw [show UScalar.cast .U8 3#usize = 3#u8 from (UScalar.eq_equiv _ _).mpr
      (narrow _ (by decide))]
    rfl
  have order := check_order maps routes node.id ingress 3#usize (by decide)
    (lane 14#u64 5#u64 12#u64) output (link 5#u64 12#u64) pending.key.time_ns pending events.tail
    (channels := cutChannels) (work := bill others) (links := cutLinks) (events := cutEvents)
    rfl rfl rfl (by decide) rfl time (enumeration monitors) here (same_ingress separateKeys here)
    (by unfold Chronological; decide) rfl (fun _ => rfl) (fun _ _ _ => rfl) (checked others)
  exact order

end PfcControl.Validated.Witness
