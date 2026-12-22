import Proof.Dispatch.Edges

/-! # Sprayed images have no Go-back-N pair

The shipped handlers of Go-back-N data and feedback release the stages with spraying switched
off, so a TCP sender among these stages would send its first window without paths. No compiled
image reaches this: with spraying the compiler refuses each Go-back-N flow. `Selecting` states it. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

/-- **No pair of the image is Go-back-N.** No host has a cumulative receiver, and each RoCE sender has a selective record. -/
def Selecting (net : image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, (receiversOf h).roce = [] ∧
    ∀ g ∈ h.generators.val, ∀ r, g.kind = .Roce r → ¬Edges.Unrecorded h.roce_selective g.flow

/-- No host of a reached state has a cumulative receiver. -/
theorem Selecting.unheard {net : image.SimulationImage} {x : Rust} (selecting : Selecting net) (still : Still net x) {slot : Nat}
    {h : image.HostState} (at' : (states x.hosts)[slot]? = some h) : (receiversOf h).roce = [] := by
  have same := congrArg (·[slot]?) still.replies
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, at', Option.map_some] at same
  obtain ⟨h0, first, same⟩ := Option.map_eq_some_iff.mp same.symm
  have none' := (selecting h0 (List.mem_of_getElem? first)).1
  simp only [Receivers.fixed, Prod.mk.injEq, List.cons.injEq] at same
  have same := same.1.2.2.1
  rw [none', List.map_nil] at same
  exact List.map_eq_nil_iff.mp same.symm

/-- No RoCE sender of a reached state has cumulative feedback. -/
theorem Selecting.recorded {net : image.SimulationImage} {x : Rust} (selecting : Selecting net) (still : Still net x) {slot : Nat}
    {h : image.HostState} (at' : (states x.hosts)[slot]? = some h) {g : image.FlowGeneratorState} (sender : g ∈ h.generators.val)
    {r : image.RoceGenerator} (kind : g.kind = .Roce r) : ¬Edges.Cumulative net g.flow := by
  intro cumulative
  have gens := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, at', Option.map_some] at gens
  obtain ⟨h0, first, gens⟩ := Option.map_eq_some_iff.mp gens.symm
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := gens ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  have flow : g0.flow = g.flow := congrArg Prod.fst eq
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  split at eq <;> try cases eq
  rename_i r0 kind0
  have mem := List.mem_of_getElem? first
  exact (selecting h0 mem).2 g0 there r0 kind0 (flow ▸ cumulative h0 mem)

end DispatchProof.HostArm
