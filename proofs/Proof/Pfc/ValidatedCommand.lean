import Proof.Pfc.ValidatedRecord

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate.control RustTime.validate.pfc.reserve

abbrev OriginLookup (T : Type) := core.ops.function.Fn T PayloadId Origin

/-- All remote deliveries of a single payload in the ordinary event
inventory, including any repeated occurrence from the same origin. -/
def deliveries (events : List Event) (id : PayloadId) : List Event :=
  events.filter fun e => match e.kind with
    | .RemoteArrival => e.payload == id
    | _ => false

def notes (xs : List Event) (start : Origin) : Result Origin :=
  xs.foldlM (fun a e => a.note e.key.origin_node) start

private theorem repeated (xs : List Event) : notes xs .Repeated = ok .Repeated := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    simpa only [notes, List.foldlM_cons, Origin.note, bind_tc_ok] using ih

/-- Success of the real arrival-index fold followed by `unique`
excludes both a missing command and duplicate deliveries. -/
theorem one_delivery {xs : List Event} {seen : Origin} {source : NodeId}
    (fold : notes xs .Absent = ok seen)
    (check : seen.unique = ok (some source)) :
    ∃ e, xs = [e] ∧ e.key.origin_node = source := by
  cases xs with
  | nil =>
    change ok Origin.Absent = ok seen at fold
    rw [← ok.injEq.mp fold] at check
    simp [Origin.unique] at check
  | cons x tail =>
    cases tail with
    | nil =>
      simp [notes, Origin.note] at fold
      subst seen
      exact ⟨x, rfl, by simpa [Origin.unique] using check⟩
    | cons y rest =>
      have dup : notes rest .Repeated = ok seen := by
        simpa only [notes, List.foldlM_cons, Origin.note, bind_tc_ok] using fold
      rw [repeated, ok.injEq] at dup
      subst seen
      simp [Origin.unique] at check

theorem frame_valid {d : PacketDescriptor} {h : PfcHeader} {b : Bool}
    (kind : d.kind = .Pfc h) (run : frame d = ok (.Ok b)) :
    b ∧ d.size_bytes.val = 64 ∧ h.priority.val < 8 := by
  simp only [frame, kind, bne_iff_ne, ne_eq, UScalar.eq_equiv, gt_iff_lt,
    UScalar.lt_equiv] at run
  split_ifs at run <;> simp at run
  rename_i size prio
  simp at size prio
  exact ⟨run, size, by omega⟩

/-- The event list and payload identifier are unfiltered image values.
The index read is tied to its actual construction from an empty slot,
rather than to a presupposed identity or event count. -/
theorem command_valid {T : Type} {get : OriginLookup T} {ctx : T}
    {events : List Event} {d : PacketDescriptor} {h : PfcHeader} {b : Bool} {f : FlowDescriptor}
    {nodes bucket sequence : U64} {seen : Origin}
    (positive : 0 < nodes.val)
    (kind : d.kind = .Pfc h) (packet : frame d = ok (.Ok b))
    (fold : notes (deliveries events d.id) .Absent = ok seen)
    (lookup : get.call ctx d.id = ok seen)
    (run : owner get d f nodes ctx = ok (.Ok (bucket, sequence))) :
    b ∧ d.size_bytes.val = 64 ∧ h.priority.val < 8 ∧
    d.id.val % nodes.val = bucket.val ∧ d.id.val / nodes.val = sequence.val ∧
    ∃ e, deliveries events d.id = [e] ∧ e.key.origin_node = bucket := by
  obtain ⟨control, bytes, valid⟩ := frame_valid kind packet
  obtain ⟨source, rem, value⟩ := Protocols.success (U64.rem_spec d.id (y := nodes) (by omega))
  obtain ⟨n, div, index⟩ := Protocols.success (U64.div_spec d.id (y := nodes) (by omega))
  simp only [owner, kind, rem, div, PacketKind.is_control_frame, lookup, bind_ok, ↓reduceIte] at run
  obtain ⟨result, unique, run⟩ := bound run
  cases result with
  | none => simp at run
  | some id =>
    by_cases same : id = source
    · simp [same] at run
      rw [same] at unique
      rw [← run.1, ← run.2]
      exact ⟨control, bytes, valid, value.symm, index.symm, one_delivery fold unique⟩
    · simp [same] at run

end PfcControl.Validated
