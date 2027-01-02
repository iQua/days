import Proof.Dispatch.OnSpec.PfcLabels

/-! # Adjacent links of a decoded path

A switch receives over the link just before its egress. The
physical destination of a hop is the source of the next one,
or the destination host at the end. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime
open AdaptiveProof Completion AdaptiveArm
open SprayProof (decodedLinks)
open RailSpec (Node)

private theorem hops_to (first : Nat) (rest : List Nat) :
    (RailSpec.hops (first :: rest)).map Prod.snd = rest.map Node.switch := by
  induction rest generalizing first with
  | nil => rfl
  | cons next rest ih =>
    rw [RailSpec.hops, List.map_cons, ih, List.map_cons]

private theorem chain {src dst : Nat} {xs : List Nat} (nonempty : xs ≠ []) :
    SprayRoute.stops (RailSpec.links src dst xs) dst =
      Node.host src :: (RailSpec.links src dst xs).map Prod.snd := by
  rw [SprayRoute.links_stops nonempty]
  obtain ⟨last, at'⟩ : ∃ last, xs.getLast? = some last :=
    ⟨_, List.getLast?_eq_getLast_of_ne_nil nonempty⟩
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  simp only [RailSpec.links, List.head?_cons, at', List.map_append, List.map_cons, hops_to,
    List.map_nil, List.cons_append]

variable {im : image.SimulationImage} {f : spray.SprayFabric} {src dst : Usize} {rank : U32}
    {path : Trip.Path} {j : Nat} {id : event.LinkId}

theorem next_end (joined : Completion.Joined im f) (hs : src.val < f.host_switch.length)
    (hd : dst.val < f.host_switch.length) (run : spray.decode_path_links f src dst rank = ok (some path))
    (here : (decodedLinks path)[j]? = some id) :
    (endsOf im id).2 = (((decodedLinks path)[j+1]?).map fun l => (endsOf im l).1).getD (.host dst.val) := by
  obtain ⟨xs, nonempty, route⟩ := Start.decoded_links joined hs hd run
  have eq := chain (src := src.val) (dst := dst.val) nonempty
  rw [← route, SprayRoute.stops, List.map_map, List.map_map] at eq
  have pos := congrArg (·[j+1]?) eq
  rw [List.getElem?_cons_succ, List.getElem?_map, here, Option.map_some, Function.comp_apply] at pos
  have lt := (List.getElem?_eq_some_iff.mp here).1
  by_cases another : j + 1 < (decodedLinks path).length
  · rw [List.getElem?_append_left (by simpa only [List.length_map] using another),
      List.getElem?_map] at pos
    exact congrArg (fun o => o.getD (.host dst.val)) pos.symm
  · have len : (decodedLinks path).length = j + 1 := by omega
    rw [List.getElem?_append_right (by simp [len]), List.length_map, len, Nat.sub_self] at pos
    rw [List.getElem?_eq_none (by omega)]
    exact Option.some.inj pos.symm

theorem after_host {s : Nat} (joined : Completion.Joined im f) (hs : src.val < f.host_switch.length)
    (hd : dst.val < f.host_switch.length) (run : spray.decode_path_links f src dst rank = ok (some path))
    (here : (decodedLinks path)[j]? = some id) (from' : (endsOf im id).1 = .switch s) : 0 < j := by
  cases j with
  | succ => exact Nat.succ_pos _
  | zero =>
    obtain ⟨first, rest, way, host⟩ := Start.decoded_head joined hs hd run
    rw [way, List.getElem?_cons_zero] at here
    cases here
    cases host.symm.trans from'

end DispatchProof.OnSpec.Adaptive.Pause
