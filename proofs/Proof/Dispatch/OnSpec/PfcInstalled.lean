import Proof.Dispatch.OnSpec.PfcPost
import Proof.Dispatch.OnSpec.Neighbours

/-! # The actual monitor table after installation

The selected queue supplies its entire monitor table. The other
indices are unchanged, including those outside a routing comparison.
This lets the shared request rule refer to both concrete rows. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime FelProof.Live
open Model Completion SwitchArm Assembly
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

variable {s w : View} {st next : State} {site : Site} {via : HostArm.Paths}
    {n : Node} {q : image.SwitchQueueState} {j : Nat} {slot : U32} {engine : adaptive.AdaptiveState}

private theorem installed_here (at' : w.privateState.rest.queues[j]? = some q) :
    q ∈ (localAt w j).privateState.rest.queues := by
  unfold localAt
  split
  · exact List.mem_of_getElem? at'
  · rename_i ps _
    cases ps[j]? with
    | none => exact List.mem_of_getElem? at'
    | some p =>
      change q ∈ w.privateState.rest.queues[j]?.toList
      rw [at']; exact List.mem_singleton.mpr rfl

theorem Scan.installed (pre : Scan st site s.privateState.rest.queues)
    (width : w.privateState.rest.queues.length = s.privateState.rest.queues.length)
    (one : s.privateState.layout = none → s.privateState.rest.queues.length = 1)
    (port : site.ports[j]? = some n) (post : Matches next via n (localAt w j))
    (away : DifferentPort st next n)
    (others : ∀ ps, s.privateState.layout = some ps → Neighbours s w ps j) :
    Scan next site w.privateState.rest.queues := by
  refine ⟨pre.distinct, width.trans pre.length, ?_⟩
  intro k q out at' there
  by_cases same : j = k
  · subst k
    cases port.symm.trans there
    obtain ⟨u, sole, _, _, cells⟩ := post.physical
    have mem := installed_here at'
    rw [sole] at mem
    cases List.mem_singleton.mp mem
    exact cells
  have ne : out ≠ n := fun eq => by
    subst out
    exact same ((index pre.distinct port).symm.trans (index pre.distinct there))
  rw [(away out ne).2.2.2]
  refine pre.reads k q out ?_ there
  cases layout : s.privateState.layout with
  | none =>
    have len := pre.length.symm.trans (one layout)
    have a := (List.getElem?_eq_some_iff.mp port).1
    have b := (List.getElem?_eq_some_iff.mp there).1
    omega
  | some ps =>
    obtain ⟨_, _, _, intact⟩ := others ps layout
    have eq := congrArg (fun k : Kept => k.queues) (intact k same).2.1
    change w.privateState.rest.queues[k]?.toList = s.privateState.rest.queues[k]?.toList at eq
    simpa only [Option.head?_toList, at'] using congrArg List.head? eq.symm

theorem ported (length : s.privateState.rest.queues.length = site.ports.length) :
    (current site via slot engine s).Ported site := by
  intro n l p m hit
  by_contra missing
  have end' : s.privateState.rest.queues[site.ports.length]? = none :=
    List.getElem?_eq_none length.le
  simp only [current, readAt, List.idxOf_eq_length missing, end', Option.map_none, Option.getD_none] at hit
  cases hit

end DispatchProof.OnSpec.Adaptive.Pause
