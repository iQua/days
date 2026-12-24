import Proof.Accept.Facts

/-! # The premises about paths, ports and packets of one compiled image

`path_premises` proves, for the image `compiled` of the open namespace, the premises that a compiled image
meets because nothing has run yet: no packet waits, no telemetry is stored, and no clock has moved. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Start DispatchProof.Wiring
open HostArm (kindOf)

/-- The flow of a packet of the image. -/
def flowAt (im : Image) (p : event.PayloadId) : event.FlowId :=
  ((im.initial_packets.val.find? fun q => decide (q.id = p)).map (·.flow)).getD 0#u64

/-- What `Stands` asks of an arrival, when only sources bring data in: the first link of the route starts there. -/
theorem brought_of {im : Image} (each : ∀ e ∈ im.initial_events.val, Start.Brings e → ∃ q ∈ im.initial_packets.val, q.id = e.payload ∧
    ((kindOf q.kind).deliveryLane = some .service → HostArm.forward q.kind = true ∧ ∃ f ∈ im.flows.val, f.id = q.flow ∧
      ∃ step, validate.placement.leaving im.links.deref f.route.deref e.target = ok (some step))) :
    ∀ e ∈ im.initial_events.val, Start.Brings e → ∃ q ∈ im.initial_packets.val, q.id = e.payload ∧
      ((kindOf q.kind).deliveryLane = some .service → ∃ path terminal, Way im none q path terminal ∧ path.val ≠ [] ∧
        (e.target = terminal ∨ ∃ step, validate.placement.leaving im.links.deref path e.target = ok (some step))) := by
  intro e me brings
  obtain ⟨q, mq, id, way⟩ := each e me brings
  refine ⟨q, mq, id, fun goes => ?_⟩
  obtain ⟨data, f, mem, own, step, leaves⟩ := way goes
  refine ⟨f.route.deref, f.target, ⟨f, mem, own, ?_, ?_⟩, leaving_some leaves, .inr ⟨step, leaves⟩⟩
  all_goals
    cases kind : q.kind <;> simp [HostArm.forward, kind, image.PacketKind.is_data] at data <;>
      simp [validate.packet_terminal, validate.packet_route]

set_option hygiene false in
/-- One goal for each member of a list of the image. -/
macro "each" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [compiled, vec_val, slice_val', nodes, hosts, switches, flows, packets, events, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, true_and, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, $ls,*]
  repeat' with_reducible apply And.intro))

set_option hygiene false in
/-- The premises of an image in which nothing has run. -/
macro "path_premises" : command => `(
theorem empty_table : Matched compiled (lit []) := by
  refine ⟨?_, [], by simp, by simp [lit_val], by simp⟩
  compute
theorem tables : Tabled compiled := by
  constructor
  · each []
    all_goals exact ⟨_, empty_table, by simp [lit_val, HostArm.recordsOf, vec_val]⟩
  · each []
    all_goals exact ⟨_, empty_table, by simp [lit_val, SwitchArm.recordsOf, vec_val]⟩
theorem policy : ∀ s ∈ compiled.switch_states.val, ∀ q ∈ s.queues.val, QueueRole.Admitted q.drop_mark := by
  look [QueueRole.Admitted]
  try compute [lit_sat]
theorem lanes : Lanes compiled := by
  constructor
  · look []
    try compute
  all_goals look [Brings, kindOf]
theorem stands : Stands compiled fun _ => none := by
  constructor
  · look [heldAt, Owners.nodeHeld, Owners.hostHeld, Owners.switchHeld, Owners.held]
  · refine brought_of ?_
    look [Brings, kindOf, HostArm.forward, image.PacketKind.is_data]
    try compute
  · look [kindOf]
  · look [kindOf]
theorem fit : Fit compiled := by unfold Fit; look []
theorem paced : Paced compiled := by
  constructor
  · exact ⟨flowAt compiled, by look [flowAt], by look []⟩
  · exact ⟨_, by compute; rfl, by look []⟩)

end DispatchProof.Accept
