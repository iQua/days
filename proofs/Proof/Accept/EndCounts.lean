import Proof.Accept.Receivers
import Proof.Dispatch.OnSpec.FalconInitialRows

/-! # Every local Falcon receiver belongs to the pair found for its flow

The validator compares the number of pairs with the number of receiver
entries. Keep the host slot in each entry while using this count. Two
slots with identical state would still count twice. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (flowOf receiversOf fixedOf)
open FalconProof (senderAt receiverAt)

variable {im : Image} {s : image.HostState} {g : image.FlowGeneratorState}
  {h : image.FalconHandle} {f : image.FlowDescriptor} {tx : falcon.FalconSender}
  {rx : falcon.FalconReceiver} {id : event.FlowId}

namespace FalconEnds

def sends (g : image.FlowGeneratorState) : Bool :=
  match g.kind with
  | .Falcon _ => true
  | _ => false

def flows (im : Image) : List event.FlowId :=
  im.host_states.val.flatMap fun s => (s.generators.val.filter sends).map (·.flow)

def rows (im : Image) : List (event.FlowId × Nat × falcon.FalconReceiver) :=
  im.host_states.val.zipIdx.flatMap fun (s, i) =>
    (receiversOf s).falcon.map fun (f, r) => (f, i, r)

theorem flow_mem : id ∈ flows im ↔ ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val,
    g.flow = id ∧ ∃ h, g.kind = .Falcon h := by
  simp only [flows, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨s, ms, g, ⟨mg, tag⟩, eq⟩
    refine ⟨s, ms, g, mg, eq, ?_⟩
    cases k : g.kind <;> simp_all [sends]
  · rintro ⟨s, ms, g, mg, eq, h, tag⟩
    exact ⟨s, ms, g, ⟨mg, by simp [sends, tag]⟩, eq⟩

theorem nodup (lone : Lone im) : (flows im).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun s mem => ?_, List.pairwise_iff_getElem.mpr ?_⟩
  · obtain ⟨i, at'⟩ := List.getElem?_of_mem mem
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.filter
    refine List.pairwise_iff_getElem.mpr fun m n hm hn lt eq => ?_
    exact lt.ne (lone at' at' (List.getElem?_eq_getElem hm) (List.getElem?_eq_getElem hn) eq).2
  · intro i j hi hj lt f one two
    obtain ⟨g, mg, fg⟩ := List.mem_map.mp one
    obtain ⟨h, mh, fh⟩ := List.mem_map.mp two
    obtain ⟨m, a⟩ := List.getElem?_of_mem (List.mem_filter.mp mg).1
    obtain ⟨n, b⟩ := List.getElem?_of_mem (List.mem_filter.mp mh).1
    exact lt.ne (lone (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) a b (fg.trans fh.symm)).1

theorem row_mem {i : Nat} (slot : im.host_states.val[i]? = some s) (row : (id, rx) ∈ (receiversOf s).falcon) :
    (id, i, rx) ∈ rows im :=
  List.mem_flatMap.mpr ⟨(s, i), List.mem_zipIdx_iff_getElem?.mpr slot, List.mem_map.mpr ⟨_, row, rfl⟩⟩

theorem read (found : falconReceiver im f = some rx) :
    ∃ d s, im.nodes.val[f.target.val]? = some d ∧ im.host_states.val[d.state_slot.val]? = some s ∧
      receiverAt s.swift_receivers f.id = some rx := by
  obtain ⟨d, at', rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨s, slot, lookup⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨d, s, at', slot, lookup⟩

/-- The parts of the generator loop used in the counting argument. -/
structure Counts (im : Image) : Prop where
  size : (rows im).length = (flows im).length
  pair : ∀ id ∈ flows im, ∃ f rx, flowOf im id = some f ∧ falconReceiver im f = some rx

theorem Counts.perm (a : Counts im) (lone : Lone im) : (flows im).Perm ((rows im).map (·.1)) := by
  refine (List.subperm_of_subset (nodup lone) ?_).perm_of_length_le (by simp [a.size])
  intro id mem
  obtain ⟨f, rx, flow, found⟩ := a.pair id mem
  obtain ⟨d, s, _, slot, lookup⟩ := read found
  exact List.mem_map.mpr ⟨_, row_mem slot (OnSpec.Falcon.receiver_mem lookup), (Wiring.flow_known flow).2⟩

theorem Counts.returned (a : Counts im) (lone : Lone im) {i : Nat}
    (slot : im.host_states.val[i]? = some s) (row : (id, rx) ∈ (receiversOf s).falcon) :
    id ∈ flows im ∧ ∃ f d, flowOf im id = some f ∧ falconReceiver im f = some rx ∧
      im.nodes.val[f.target.val]? = some d ∧ d.state_slot.val = i := by
  have perm := a.perm lone
  have here := row_mem slot row
  have mem := perm.mem_iff.mpr (List.mem_map.mpr ⟨_, here, rfl⟩)
  obtain ⟨f, r, flow, found⟩ := a.pair id mem
  obtain ⟨d, t, at', host, lookup⟩ := read found
  have there := row_mem host (OnSpec.Falcon.receiver_mem lookup)
  have eq := List.inj_on_of_nodup_map (perm.nodup_iff.mp (nodup lone)) there here (Wiring.flow_known flow).2
  obtain ⟨-, rfl, rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  exact ⟨mem, f, d, flow, found, at', rfl⟩

theorem Counts.sources (a : Counts im) (lone : Lone im) : OnSpec.FalconSources im := by
  rintro t mt ⟨id, rx⟩ row
  obtain ⟨i, slot⟩ := List.getElem?_of_mem mt
  obtain ⟨s, ms, g, mg, eq, h, tag⟩ := flow_mem.mp (a.returned lone slot row).1
  exact ⟨s, ms, g, mg, eq, by simp [fixedOf, tag]; rfl⟩

end FalconEnds

end DispatchProof.Accept
