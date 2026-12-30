import Proof.Dispatch.Injection
import Proof.Spray.Admit
import Proof.Spray.Premises

/-! # The fabric of a sprayed image

`injected` needs that each choice of a sprayed flow leads to a path (`Charted`). The
validator checks this before the run: `validate_fabric_links` compares each entry of the
link tables with the links of the image, and `validate_flow_spray_state` checks the slots
of each flow. The second function is the extracted one. The first is not extracted;
`Joined` states what it checks, as a predicate that can be evaluated on an image. -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime SprayProof SpraySpec HostArm

/-- The place of an LP in the fabric: a host is its slot, a port is its physical switch. -/
def placeOf (net : image.SimulationImage) (id : event.NodeId) : Option RailSpec.Node := do
  let n ← net.nodes.val[id.val]?
  match n.kind with
  | .Host => some (.host n.state_slot.val)
  | .Switch => (net.switch_states.val[n.state_slot.val]?).map fun s => .switch s.physical_switch.val

/-- The two ends of a link. An unknown link joins a host with itself, which no table has. -/
def endsOf (net : image.SimulationImage) (l : event.LinkId) : RailSpec.Node × RailSpec.Node :=
  (do
    let k ← net.links.val[l.val]?
    if k.id = l then return (← placeOf net k.source, ← placeOf net k.target) else none).getD (.host 0, .host 0)

/-- **What `validate_fabric_links` checks**: each entry of a link table joins the two places
    that its index names, and the tables have the size of the shape. -/
def Joined (net : image.SimulationImage) (f : spray.SprayFabric) : Prop :=
  HostsWired f (endsOf net) ∧ match f.kind with
    | .FatTree => FatTreeWired f (endsOf net)
    | .Rail => RailWired f (endsOf net)

instance (net : image.SimulationImage) (f : spray.SprayFabric) : Decidable (Joined net f) := by
  unfold Joined HostsWired FatTreeWired RailWired
  cases f.kind <;> infer_instance

/-- The link tables of an accepted image have the shape that the paths follow. -/
theorem Joined.wired {net : image.SimulationImage} {f : spray.SprayFabric} (joined : Joined net f) : FabricWired f (endsOf net) := by
  obtain ⟨hosts, rest⟩ := joined
  cases kind : f.kind with
  | FatTree => rw [kind] at rest; exact fat_tree_wired kind hosts rest
  | Rail => rw [kind] at rest; exact rail_wired kind hosts rest

/-- The flows for which `validate_spray_image` sets the flag "Go-back-N": the flow of each cumulative receiver, and of
    each RoCE sender for which the search finds no selective record. -/
def GoBackN (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  ∃ h ∈ net.host_states.val, (∃ r ∈ (HostArm.receiversOf h).roce, r.flow = flow) ∨
    ∃ g ∈ h.generators.val, g.flow = flow ∧ (∃ r, g.kind = .Roce r) ∧ scalar.selective.find_sender h.roce_selective flow = ok none

/-- **What the validator checks of a sprayed image**, for the paths of new packets. -/
structure Woven (net : image.SimulationImage) (plan : spray.SprayImage) : Prop where
  joined : Joined net plan.fabric
  /-- The shipped check accepted each flow, for the time of the earliest pending event. -/
  flows : ∃ first, validate.spray.earliest net.initial_events.deref = ok first ∧ ∀ f ∈ plan.flows.val, ∃ empty gbn,
    validate.spray.validate_flow_spray_state plan.config plan.fabric f empty gbn first = ok true
  /-- The flag belongs to this flow's own row. Static neighbours may
      use Go-back-N while a different row uses labels. -/
  pairs : ∀ flow, GoBackN net flow → ∃ f empty first,
    plan.flows.val[(UScalar.cast .Usize flow).val]? = some f ∧
    validate.spray.validate_flow_spray_state plan.config plan.fabric f empty true first = ok true

theorem static_idle {f : spray.SprayFlowState} (row : StaticRow f) : usesPaths f = false := by
  simp [usesPaths, row.1, row.2.1]

/-- A Go-back-N pair can only appear as an ordinary static neighbour. -/
theorem Woven.neighbour {net : image.SimulationImage} {plan : spray.SprayImage} (woven : Woven net plan)
    {flow : event.FlowId} (pair : GoBackN net flow) :
    plan.config.mode = .Static ∧ ∃ f, plan.flows.val[(UScalar.cast .Usize flow).val]? = some f ∧
      f.plb = none ∧ StaticRow f := by
  obtain ⟨f, empty, first, at', run⟩ := woven.pairs flow pair
  rcases validate_flow_spray_state_sound _ _ _ _ _ _ woven.joined.wired.params_match run with
    ⟨mode, plain, idle⟩ | ⟨off, _⟩
  · exact ⟨mode, f, at', plain, idle⟩
  · cases off

/-- Only pairs whose own row uses the path table exclude Go-back-N. -/
theorem Woven.selective {net : image.SimulationImage} {plan : spray.SprayImage} (woven : Woven net plan)
    {flow : event.FlowId} {f : spray.SprayFlowState}
    (at' : plan.flows.val[(UScalar.cast .Usize flow).val]? = some f) (routed : usesPaths f = true) :
    ¬GoBackN net flow := by
  intro pair
  obtain ⟨_, g, row, _, idle⟩ := woven.neighbour pair
  obtain rfl := Option.some.inj (row.symm.trans at')
  rw [static_idle idle] at routed
  cases routed

/-- The checked policy and slots of a choice row, ordinary or labelled. -/
theorem checked_choice {plan : spray.SprayImage} {f : spray.SprayFlowState}
    {empty gbn : Bool} {first : Option U64}
    (shape : ParamsMatch plan.fabric.kind plan.fabric.param_a plan.fabric.param_b)
    (run : validate.spray.validate_flow_spray_state plan.config plan.fabric f empty gbn first = ok true)
    (routed : usesPaths f = true) :
    f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length ∧
      CheckedPolicy plan.config f first := by
  rcases validate_flow_spray_state_sound _ _ _ _ _ _ shape run with ⟨_, _, idle⟩ | ⟨_, ok⟩
  · rw [static_idle idle] at routed; cases routed
  split at ok
  · have off := ok.1
    rw [routed_read, routed] at off
    cases same off
  · obtain ⟨_, src, dst, _, policy⟩ := ok
    exact ⟨src, dst, policy⟩

theorem Woven.charted {net : image.SimulationImage} {plan : spray.SprayImage} (woven : Woven net plan) : Charted plan where
  wired := ⟨_, woven.joined.wired⟩
  slots f mem routed := by
    obtain ⟨first, _, flows⟩ := woven.flows
    obtain ⟨empty, gbn, run⟩ := flows f mem
    obtain ⟨src, dst, _⟩ := checked_choice (plan := plan) woven.joined.wired.params_match run routed
    exact ⟨src, dst⟩

end DispatchProof.Completion
