import Proof.Spray.Path
import Proof.Dispatch.Completion

/-! # A sprayed path visits every switch once

`Route.lean` covers the stored route of a flow. A sprayed packet follows the
path of its choice, which `spray::decode_path_links` decodes. The spray row
proves which links that path has (`decode_path_links_refines`). Here: the
physical nodes that the links leave, and the terminal, are all different. -/

namespace DispatchProof.SprayRoute

open Aeneas Aeneas.Std Result RustTime SprayProof
open RailSpec (Node hops links)
open SpraySpec (Fabric)

/-- The physical nodes of a route: where each link starts, then the terminal. -/
def stops (route : List (Node × Node)) (terminal : Nat) : List Node :=
  route.map Prod.fst ++ [.host terminal]

theorem switches_distinct {f : Fabric} {src dst rank : Nat} {path : List Nat}
    (found : f.switchPath src dst rank = some path) : path.Nodup ∧ path ≠ [] := by
  cases f with
  | fatTree t =>
    simp only [Fabric.switchPath] at found
    split at found
    · rename_i bounds
      split at found
      · split at found <;> cases found; simp
      · rename_i differ
        split at found
        · split at found
          · cases found
            have low : t.leaves ≤ t.agg (t.pod src) rank := by unfold FatTreeSpec.Tree.agg; omega
            generalize t.agg (t.pod src) rank = up at low
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true, ne_eq, reduceCtorEq]
            omega
          · cases found
        · rename_i pods
          split at found
          · rename_i room
            cases found
            have wide : 0 < t.width := by
              rcases Nat.eq_zero_or_pos t.width with none' | pos
              · simp [none'] at room
              · exact pos
            have top : ∀ e, e < t.leaves → ∀ g, g < t.width →
                t.pod e * t.width + g < t.leaves := by
              intro e he g hg
              have : t.pod e < t.k := by
                unfold FatTreeSpec.Tree.pod
                exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
              calc t.pod e * t.width + g < t.pod e * t.width + t.width := by omega
                _ = (t.pod e + 1) * t.width := by ring
                _ ≤ t.k * t.width := Nat.mul_le_mul_right _ this
            have g : rank / t.width < t.width := Nat.div_lt_of_lt_mul room
            have s := top src bounds.1 _ g
            have d := top dst bounds.2 _ g
            have apart : t.pod src * t.width ≠ t.pod dst * t.width :=
              fun eq => pods (Nat.eq_of_mul_eq_mul_right wide eq)
            have one : t.agg (t.pod src) (rank / t.width) =
                t.leaves + (t.pod src * t.width + rank / t.width) := Nat.add_assoc ..
            have two : t.agg (t.pod dst) (rank / t.width) =
                t.leaves + (t.pod dst * t.width + rank / t.width) := Nat.add_assoc ..
            have high : 2 * t.leaves ≤ t.core (rank / t.width) (rank % t.width) := by
              unfold FatTreeSpec.Tree.core; omega
            generalize t.core (rank / t.width) (rank % t.width) = top' at high ⊢
            generalize t.agg (t.pod src) (rank / t.width) = up at one ⊢
            generalize t.agg (t.pod dst) (rank / t.width) = down at two ⊢
            generalize rank / t.width = lane at one two s d g
            generalize t.pod src * t.width = a at one apart s
            generalize t.pod dst * t.width = b at two apart d
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true, ne_eq, reduceCtorEq]
            omega
          · cases found
    · cases found
  | rail asws psws =>
    simp only [Fabric.switchPath] at found
    split at found
    · split at found
      · split at found <;> cases found; simp
      · split at found
        · cases found
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true, ne_eq, reduceCtorEq]
          omega
        · cases found
    · cases found

theorem hops_from : ∀ {path : List Nat} {last : Nat}, path.getLast? = some last →
    (hops path).map Prod.fst ++ [Node.switch last] = path.map Node.switch
  | [], _, eq => by cases eq
  | [a], last, eq => by cases eq; rfl
  | a :: b :: rest, last, eq => by
    have := hops_from (path := b :: rest) (last := last) (by simpa using eq)
    simp only [hops, List.map_cons, List.cons_append] at this ⊢
    rw [this]

/-- The stops of a specified route are its host, its switches and its terminal. -/
theorem links_stops {src dst : Nat} {path : List Nat} (some' : path ≠ []) :
    stops (links src dst path) dst = .host src :: path.map .switch ++ [.host dst] := by
  obtain ⟨last, at'⟩ : ∃ last, path.getLast? = some last :=
    ⟨_, List.getLast?_eq_getLast_of_ne_nil some'⟩
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil some'
  have body := hops_from at'
  simp only [stops, links, at', List.head?_cons]
  rw [← body]; simp

/-- **A decoded path visits every physical node once.** `ep` gives the
    physical ends of each link, as the fabric's wiring says. -/
theorem decoded_distinct (fabric : spray.SprayFabric)
    (ep : event.LinkId → Node × Node) (wired : FabricWired fabric ep)
    {source target : Usize} {rank : U32} {path : spray.DecodedPath}
    (here : source.val < fabric.host_switch.length) (there : target.val < fabric.host_switch.length)
    (apart : source.val ≠ target.val)
    (run : spray.decode_path_links fabric source target rank = ok (some path)) :
    (stops ((decodedLinks path).map ep) target.val).Nodup := by
  obtain ⟨res, ran, eq⟩ := decode_path_links_refines fabric ep wired source target rank here there
  cases Completion.same (run.symm.trans ran)
  simp only [Option.map_some, Fabric.routeLinks] at eq
  obtain ⟨switches, found, eq⟩ := Option.map_eq_some_iff.mp eq.symm
  obtain ⟨distinct, some'⟩ := switches_distinct found
  rw [← eq, links_stops some']
  have inner : (switches.map Node.switch).Nodup :=
    distinct.map fun a b same => Node.switch.inj same
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_map,
    List.mem_singleton]
  simp [inner, apart]

end DispatchProof.SprayRoute
