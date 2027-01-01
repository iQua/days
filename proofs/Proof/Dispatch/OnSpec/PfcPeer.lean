import Proof.Dispatch.OnSpec.PfcHops
import Proof.Dispatch.OnSpec.AdaptiveAir

/-! # Physical endpoints and LP numbers on an adaptive path

There is one LP per physical switch in an accepted adaptive image.
Consequently the source selected for the next hop is the physical
target of the current cable. The last hop reaches its flow's host. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime
open AdaptiveProof Completion AdaptiveArm
open SprayProof (decodedLinks)
open RailSpec (Node)

variable {H M A Y : Type} {r : Assembly.Setting H M A Y} {plan : spray.SprayImage}
    {im : image.SimulationImage} {f : spray.SprayFabric} {src dst : Usize} {rank : U32}
    {path : Trip.Path} {j : Nat} {id : event.LinkId} {l : image.LinkDescriptor}

theorem same_place (net : Network r plan) {x y : event.NodeId} {n : Node}
    (one : Completion.placeOf r.net x = some n) (two : Completion.placeOf r.net y = some n) : x = y := by
  unfold Completion.placeOf at two
  obtain ⟨m, row, here⟩ := Option.bind_eq_some_iff.mp two
  have mem := List.mem_of_getElem? row
  have named : m.id = y := UScalar.eq_of_val_eq (net.prepared.placing.nodes _ _ row)
  refine Eq.trans ?_ named
  cases kind : m.kind with
  | Host =>
    simp only [kind, Option.some.injEq] at here
    rw [← here] at one
    exact net.prepared.placing.only mem kind one
  | Switch =>
    simp only [kind] at here
    obtain ⟨s, at', rfl⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨_, _, initial⟩ := Initial.initial_row net.checked at'
    rw [initial.number] at one
    exact (net.prepared.point net.checked mem kind).only one

theorem link_target (joined : Completion.Joined im f) (hs : src.val < f.host_switch.length)
    (hd : dst.val < f.host_switch.length) (run : spray.decode_path_links f src dst rank = ok (some path))
    (here : (decodedLinks path)[j]? = some id) (found : HostArm.linkOf im id = some l) :
    Completion.placeOf im l.target = some (endsOf im id).2 := by
  have mem := List.mem_of_getElem? here
  obtain ⟨k, row, own, source⟩ := Start.decoded_source joined hs hd run mem
  cases Option.some.inj (found.symm.trans (Start.link_found row own))
  obtain ⟨xs, _, route⟩ := Start.decoded_links joined hs hd run
  have valid := Start.links_switched (route ▸ List.mem_map_of_mem (f := endsOf im) mem)
  generalize eq : (endsOf im id).1 = m at source
  cases dest : Completion.placeOf im l.target with
  | none => exact (valid (by simp [endsOf, row, own, source, dest])).elim
  | some n => simp [endsOf, row, own, source, dest]

theorem peer_at {t last : event.NodeId} (net : Network r plan)
    (hs : src.val < plan.fabric.host_switch.length) (hd : dst.val < plan.fabric.host_switch.length)
    (run : spray.decode_path_links plan.fabric src dst rank = ok (some path))
    (here : (decodedLinks path)[j]? = some id) (found : HostArm.linkOf r.net id = some l)
    (terminal : ∀ u, Completion.placeOf r.net u = some (.host dst.val) → u = last)
    (next : (match (decodedLinks path)[j+1]? with
      | some k => (HostArm.linkOf r.net k).map (·.source)
      | none => some last) = some t) :
    l.target = t := by
  have dest := link_target net.woven.joined hs hd run here found
  rw [next_end net.woven.joined hs hd run here] at dest
  cases at' : (decodedLinks path)[j+1]? with
  | none =>
    rw [at'] at next dest
    exact (terminal _ dest).trans (Option.some.inj next)
  | some k =>
    obtain ⟨edge, row, own, source⟩ := Start.decoded_source net.woven.joined hs hd run
      (List.mem_of_getElem? at')
    simp only [at', Start.link_found row own, Option.map_some] at next
    rw [at'] at dest
    exact (same_place net dest source).trans (Option.some.inj next)

end DispatchProof.OnSpec.Adaptive.Pause
