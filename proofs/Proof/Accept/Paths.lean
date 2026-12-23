import Proof.Accept.Facts

/-! # The premises about paths, ports and packets of one compiled image

`path_premises` proves, for the image `compiled` of the open namespace, the premises that a compiled image
meets because nothing has run yet: no packet waits, no telemetry is stored, and no clock has moved. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Start DispatchProof.Wiring
open HostArm (kindOf)

/-- The hops that the channels of an image serve, with their least delays. The validator requires that its notes agree
    with this table (`validate_channels`). -/
def channelled (im : Image) : Hops := im.channels.val.map fun c => ((c.link, c.target), c.min_delay_ns)

/-- The monitors of the switch ports: the node, the channel for frames and the watched link. -/
def monitored (im : Image) : List (Nat × Nat × Nat) :=
  im.nodes.val.flatMap fun n => match n.kind with
    | .Host => []
    | .Switch => (im.switch_states.val[n.state_slot.val]?).elim [] fun s =>
        s.queues.val.flatMap fun q => (watches q.pfc).map fun m => (n.id.val, m.1.val, m.2.val)

/-- The flow of a packet of the image. -/
def flowAt (im : Image) (p : event.PayloadId) : event.FlowId :=
  ((im.initial_packets.val.find? fun q => decide (q.id = p)).map (·.flow)).getD 0#u64

theorem monitored_watched (im : Image) : ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ s, im.switch_states.val[n.state_slot.val]? = some s →
    ∀ q ∈ s.queues.val, ∀ m ∈ watches q.pfc, (n.id.val, m.1.val, m.2.val) ∈ monitored im := by
  intro n mem kind s here q inside m watched
  refine List.mem_flatMap.mpr ⟨n, mem, ?_⟩
  simp only [kind, here, Option.elim_some]
  exact List.mem_flatMap.mpr ⟨q, inside, List.mem_map.mpr ⟨m, watched, rfl⟩⟩

/-- One walk of the validator's `delays` covers the packets of a flow. -/
theorem walked_of {im : Image} {last : Hops} {flow : event.FlowId} {data : Bool} {n : Nat} (low : n ≤ UScalar.cMax .U64)
    (each : ∀ f ∈ im.flows.val, f.id = flow → ∃ hops : Hops,
      validate.route.delays noting im.links.deref (if data then f.route else f.reverse_route).deref (if data then f.target else f.source)
        (UScalar.ofNat n low) true false [] = ok (.Ok (), hops) ∧
      ∀ e ∈ hops, ∃ m, leastAt last e.1 = some m ∧ m.val ≤ e.2.val) : Walked notebook last im none flow data n := by
  intro f found
  obtain ⟨mem, id⟩ := flow_known found
  obtain ⟨hops, run, less⟩ := each f (by simpa [slice_val] using mem) id
  exact ⟨_, _, _, false, noting, [], hops, by cases data <;> simp [trip], by simp, notes, run, later less⟩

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

theorem sat_val (x y : U64) : (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have := U64.le_max x
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq,
    Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-- The difference of two literals. -/
theorem lit_sat {a b : ℕ} (ha hb) : core.num.U64.saturating_sub (UScalar.ofNat a ha) (UScalar.ofNat b hb) =
    UScalar.ofNat (a - b) ((Nat.sub_le a b).trans ha) :=
  UScalar.eq_of_val_eq (by rw [sat_val]; simp)

/-- The greater of two literals. -/
theorem lit_max {a b : ℕ} (ha hb) : core.cmp.impls.OrdU64.max (UScalar.ofNat a ha) (UScalar.ofNat b hb) =
    (UScalar.ofNat (max a b) (max_le ha hb) : U64) :=
  UScalar.eq_of_val_eq (by simp only [core.cmp.impls.OrdU64.max]; split <;> simp_all <;> omega)

set_option hygiene false in
/-- One goal for each member of a list of the image. -/
macro "each" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [compiled, vec_val, slice_val', nodes, hosts, switches, flows, packets, events, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, true_and, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, $ls,*]
  repeat' with_reducible apply And.intro))

set_option hygiene false in
/-- The path of one flow is walked. -/
macro "walk" : tactic => `(tactic| (
  look [HostArm.fixedOf, HostArm.Transport.least, Sizes.least]
  refine walked_of (by decide) ?_
  each []
  all_goals
    intro same'
    first
      | exact absurd same' (by decide)
      | exact ⟨_, by compute [noting, note, leastAt] <;> rfl, by look [channelled, leastAt]⟩))

set_option hygiene false in
/-- The walks of an image that sprays nothing. -/
macro "walk_premises" : command => `(
theorem walks : Wiring.Walks notebook (channelled compiled) compiled := by
  have still (q : image.PacketDescriptor) : HostArm.sprays compiled q = false := Bool.and_false _
  constructor
  · rw [imagePath_off (im := compiled) rfl]
    each []
    all_goals
      intro travels _
      first
        | (simp [factsOf, Facts.travels, kindOf, PacketKind.deliveryLane] at travels; done)
        | walk
  · intro q _ on; rw [still] at on; cases on
  · each []
    all_goals
      intro _ _
      walk
  · intro s _ g _ _ on; cases on
  · each [Edges.replies, HostArm.receiversOf, HostArm.Receivers.fixed, HostArm.recorded]
    all_goals
      look []
      repeat' apply And.intro
      all_goals
        intros
        walk)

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
theorem watching : Watching compiled (monitored compiled) := by
  refine ⟨?_, monitored_watched _, away⟩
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
  · look [])

end DispatchProof.Accept
