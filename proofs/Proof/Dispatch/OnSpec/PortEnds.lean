import Proof.Dispatch.OnSpec.Neighbours

/-! # A packet finishes on its own link

The completion names a live packet, hence exactly one port. Its service
snapshot, which may differ from the current descriptor in the store,
is the one used for the WFQ update. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm Assembly

def PortEnds (a : Raw) (input : RoleState Rows .switch) (res : TransitionResult Rows .switch)
    (ps : List PortRow) (j : Nat) : Prop :=
  ∃ p reserve, ps[j]? = some p ∧ p.busy = some a.payload.val ∧
    let next := ps.set j (p.finish reserve)
    let view := localView input ps j p
    let after := localView res.nextState next j (p.finish reserve)
    res.nextState.privateState.layout = some next ∧
    res.nextState.privateState.waiting = input.privateState.waiting ∧
    (SwitchEnds a view { res with nextState := after } ∨
      SwitchRests a view ∧ after.privateState.rest = view.privateState.rest)

variable {H M A Y : Type} {r : Setting H M A Y} {ps : List PortRow} {j id slot : Nat} {p : PortRow}
    {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .switch}
    {res : TransitionResult Rows .switch} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {h : model.TransitionHandler}

theorem stepped_focus (k : Kept) (within : j < k.queues.length) (b : List Seen) (a : Raw) :
    let done := stepped (k.focus j) b a
    (k.finish j done).focus j = done := by
  have finish (q) : (k.finish j { k.focus j with queues := [q] }).focus j =
      { k.focus j with queues := [q] } := by
    simp only [Kept.finish, Kept.focus, List.getElem?_set_self within, Option.toList_some]
    cases j <;> rfl
  dsimp only
  rcases stepped_eq (k.focus j) b a with same | ⟨_, _, _, _, _, same⟩
  · rw [same]
    have one : { k.focus j with queues := [k.queues[j]] } = k.focus j := by
      simp only [Kept.focus, List.getElem?_eq_getElem within, Option.toList_some]
    simpa only [one] using finish k.queues[j]
  · rw [same]; exact finish _

theorem busy_slot (ports : LocalPorts r a.key.time_ns.val input ps)
    (held : Holds r.image input a.payload.val) :
    ∃ p, ps[Private.slot ps a.payload.val]? = some p ∧ p.busy = some a.payload.val := by
  have mem := held.active
  have once := (List.nodup_append.mp held.copies).2.1
  rw [ports.service] at mem once
  obtain ⟨p, has, busy⟩ := PortRow.committed_iff.mp mem
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp has
  rw [PortRow.slot_eq at' busy once]
  exact ⟨p, at', busy⟩

theorem completes_at (links : LocalPorts r a.key.time_ns.val input ps)
    (call : Completes r.image (ports HostArm.finishing) h (⟨id, .switch, slot⟩ : NodeDescriptor)
      a mark input seq rows req res) :
    a.kind = .TxComplete ∧ PortEnds a input res ps (Private.slot ps a.payload.val) ∧
      Neighbours input res.nextState ps (Private.slot ps a.payload.val) := by
  obtain ⟨priv, q, marks, next, reserve, _, _, kind, _, _, _, rfl, _, held, _, _, _, _, rfl⟩ := call
  let j := Private.slot ps a.payload.val
  obtain ⟨p, found, busy⟩ := busy_slot links held
  have layout : priv.layout = some ps := links.layout
  obtain ⟨port, _⟩ := links.localPort _ p found
  have service : priv.services a.payload.val = PortRow.committed ps := links.service
  have once := List.nodup_append.mp held.copies
  have queue : q = PortRow.waiting ps := (links.aligned ps layout).1
  have length : priv.rest.queues.length = ps.length := links.lengths
  have within : j < priv.rest.queues.length := length.symm ▸ (List.getElem?_eq_some_iff.mp found).1
  refine ⟨kind, ⟨p, reserve, found, busy, ?_, rfl, ?_⟩, ?_⟩
  · change priv.layout.map _ = _
    rw [layout, Option.map_some, PortRow.modify_at found]
  · refine finish_clock port kind (by simp only [localView, busy, Option.toList_some]) ?_
    change (((ports HostArm.finishing).finishAt .switch priv a).focus j) =
      stepped (priv.rest.focus j) (servingAt ps j p priv.serving) a
    simp only [Discipline.finishAt, layout, servingAt, busy, Option.toList_some, List.length_singleton,
      List.take_one, List.head?_drop]
    exact stepped_focus priv.rest within _ _
  · refine neighbours_of (f := (·.finish reserve)) ?_ ?_ ?_
    · change priv.layout.map _ = _
      rw [layout]; rfl
    · intro k ne
      simp only [Egress.finishFrame, completed, Discipline.finishAt, layout]
      exact focus_finished priv.rest _ ne
    · intro k ne w at' u copy
      have off : u ≠ a.payload.val := by
        rintro rfl
        rcases List.mem_append.mp copy with queued | serving
        · exact once.2.2 _ (queue.symm ▸ waiting_mem at' queued) _ held.active rfl
        · have distinct : (PortRow.committed ps).Nodup := service ▸ once.2.1
          exact ne (PortRow.unique_busy distinct found at' busy (Option.mem_toList.mp serving))
      refine ⟨?_, fun v => ⟨Iff.rfl, ?_⟩⟩
      · change u ∈ marks.filter (· != a.payload.val) ↔ u ∈ marks
        simp [off]
      · have at_j := service_index found busy
        have distinct : (PortRow.committed ps).Nodup := service ▸ once.2.1
        obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp at_j
        simp only [Egress.finishFrame, Private.remaining, completed, layout, service]
        rw [(congrArg (PortRow.committed ps).erase eq.symm).trans (distinct.erase_getElem _ fits)]
        exact zip_erase priv.serving at_j off v

end DispatchProof.OnSpec
