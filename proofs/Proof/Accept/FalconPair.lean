import Proof.Accept.Validated
import Proof.Dispatch.OnSpec.FalconBook

/-! # The two endpoints of an accepted Falcon flow

A host and its generator index identify the sender. The flow descriptor
determines the receiver's node and the corresponding receiver table.
Only a flow actually carrying a PLB row has a PLB configuration. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Start (Image)
open HostArm (flowOf)
open FalconProof (senderAt receiverAt)
open OnSpec.Falcon (Pair Book configOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

/-- The generator chosen at the initial cut. -/
structure FalconSource (im : Image) where
  node : image.NodeDescriptor
  host : image.HostState
  index : Nat
  generator : image.FlowGeneratorState
  handle : image.FalconHandle
  member : node ∈ im.nodes.val
  role : node.kind = .Host
  slot : im.host_states.val[node.state_slot.val]? = some host
  atIndex : host.generators.val[index]? = some generator
  kind : generator.kind = .Falcon handle

namespace FalconSource

variable {e : FalconSource im}

theorem active (e : FalconSource im) : OnSpec.Falcon.Active im :=
  ⟨_, List.mem_of_getElem? e.slot, _, List.mem_of_getElem? e.atIndex, _, e.kind⟩

/-- The next new packet number is zero. Retransmissions never lower it. -/
def Unsent (e : FalconSource im) : Prop :=
  (senderAt e.host.swift_receivers e.generator.flow).map (·.window.next) = some 0#u64

def route (e : FalconSource im) : Option (spray.SprayFabric × spray.SprayFlowState × plb.PlbFlow) := do
  let plan ← im.spray
  let entry ← plan.flows.val[(UScalar.cast .Usize e.generator.flow).val]?
  let row ← entry.plb
  return (plan.fabric, entry, row)

def moves (e : FalconSource im) : Option PlbSpec.Config :=
  e.route.map fun x => PlbProof.configOf x.2.2.config

theorem valid (a : Accepted HPCC SPRAY SWIFT TRIM im last) (e : FalconSource im) :
    e.moves.all PlbSpec.Config.valid = true := by
  unfold moves route
  cases plan : im.spray with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases entry : p.flows.val[(UScalar.cast .Usize e.generator.flow).val]? with
    | none => rfl
    | some f =>
      simp only [Option.bind_some]
      cases row : f.plb with
      | none => rfl
      | some r =>
        rcases a.labelled.rows plan (List.mem_of_getElem? e.slot) (List.mem_of_getElem? e.atIndex) entry row with
          ⟨_, swift, _⟩ | ⟨_, _, _, _, limits⟩
        · rw [e.kind] at swift; cases swift
        · exact limits.config

/-- The validator supplies these rows even at a saved cut. -/
structure Ends (e : FalconSource im) where
  stream : image.FlowDescriptor
  tx : falcon.FalconSender
  rx : falcon.FalconReceiver
  node : image.NodeDescriptor
  host : image.HostState
  flow : flowOf im e.generator.flow = some stream
  label : stream.id = e.generator.flow
  source : stream.source = e.node.id
  target : node.id = stream.target
  apart : stream.source ≠ stream.target
  member : node ∈ im.nodes.val
  role : node.kind = .Host
  slot : im.host_states.val[node.state_slot.val]? = some host
  sender : senderAt e.host.swift_receivers e.generator.flow = some tx
  receiver : receiverAt host.swift_receivers e.generator.flow = some rx
  checks : FalconEnds.Checked im stream e.generator e.handle tx rx (gated (stageAt e.host.stages.val e.index))

/-- The endpoint numbers and the two slots of the PLB table. In the
    absence of a PLB row the dispatcher uses its ordinary route choice. -/
def Ends.path (z : Ends e) : PlbSpec.Pair :=
  match e.route with
  | none => ⟨im.seed.val, e.generator.rng_state.val, e.node.id.val, z.node.id.val, 0, 0⟩
  | some (fabric, entry, row) =>
    let switchAt := fun i : U32 => ((fabric.host_switch.val[i.val]?).map (·.val)).getD 0
    ⟨im.seed.val, e.generator.rng_state.val, row.src_host.val, row.dst_host.val,
      switchAt entry.src_slot, switchAt entry.dst_slot⟩

def Ends.pair (z : Ends e) (k : Nat) : Pair :=
  ⟨DispatchProof.descriptor e.node, DispatchProof.descriptor z.node, e.index, e.generator.flow,
    configOf z.tx.control z.tx.config e.moves, k, z.path⟩

theorem Ends.silent (z : Ends e) (fresh : e.Unsent) : z.tx.window.next = 0#u64 := by
  simpa [Unsent, z.sender] using fresh

end FalconSource

theorem Accepted.falcon_ends (a : Accepted HPCC SPRAY SWIFT TRIM im last) (e : FalconSource im) :
    Nonempty e.Ends := by
  have ms := List.mem_of_getElem? e.slot
  have mg := List.mem_of_getElem? e.atIndex
  obtain ⟨f, tx, rx, flow, send, recv, good⟩ := a.falcons.pairs e.host ms e.index e.generator e.atIndex _ e.kind
  obtain ⟨g, source, id, pos, _⟩ := Senders.placed_at a.sends e.member e.role e.slot e.atIndex
  have same := Start.flow_found a.flowIds (List.mem_of_getElem? pos)
  rw [id] at same
  have eq := Option.some.inj (flow.symm.trans same)
  subst g
  have mf := List.mem_of_getElem? pos
  have apart := (a.flows.different a.staging a.single ms mg (fun c is => by rw [e.kind] at is; cases is) mf id).2
  obtain ⟨d, md, target, role⟩ := target_host a.flows.routed mf
  obtain ⟨n, s, at', slot, read⟩ := FalconEnds.read recv
  obtain ⟨i, there⟩ := List.getElem?_of_mem md
  have index : f.target.val = i := by rw [← target]; exact a.dense _ _ there
  rw [index, there] at at'
  cases Option.some.inj at'
  rw [id] at read
  exact ⟨⟨f, tx, rx, _, s, flow, id, source, target, apart, md, role, slot, send, read, good⟩⟩

end DispatchProof.Accept
