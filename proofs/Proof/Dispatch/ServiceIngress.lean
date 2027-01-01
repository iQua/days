import Proof.Dispatch.AdaptiveIngress

/-! # A packet in the queue already knows its ingress

The outgoing prefix fixes both the egress and the link immediately
before it. Draining the monitor is independent of later route choices. -/

namespace DispatchProof.Trip

open Aeneas Aeneas.Std Result RustTime SprayProof Route
open SwitchReady HostArm

variable {net : Network} {x y : Path} {link : event.LinkId} {l : image.LinkDescriptor}

private def predecessor (xs : List event.LinkId) (id : event.LinkId) : Option event.LinkId :=
  let i := xs.idxOf id
  if 0 < i ∧ i < xs.length then xs[i-1]? else none

private theorem previous (simple : Simple net x) (found : linkOf net link = some l) :
    let i := (sources net x).idxOf l.source.val
    predecessor (decodedLinks x) link =
      if 0 < i ∧ (decodedLinks x)[i]? = some link then (decodedLinks x)[i-1]? else none := by
  intro i
  let xs := decodedLinks x
  by_cases hit : xs[i]? = some link
  · have eq : xs.idxOf link = i := index_at (List.Nodup.of_map _ simple.distinct) hit
    have inside := (List.getElem?_eq_some_iff.mp hit).1
    simp only [predecessor, ← show xs = decodedLinks x from rfl, eq, hit, inside]
  · have miss : ¬ xs.idxOf link < xs.length := by
      intro lt
      have at' : xs[xs.idxOf link]? = some link := by
        rw [List.getElem?_eq_getElem lt, List.getElem_idxOf]
      have here := simple.index found (by rw [(Wiring.link_known found).2]; exact at')
      have eq : i = xs.idxOf link := index_at simple.distinct here
      exact hit (eq.symm ▸ at')
    simp only [predecessor, ← show xs = decodedLinks x from rfl, hit, miss, and_false, ite_false]

private theorem Common.predecessor_eq (agree : Common net (.outgoing l.source.val) x y)
    (found : linkOf net link = some l) :
    predecessor (decodedLinks x) link = predecessor (decodedLinks y) link := by
  let i := (sources net x).idxOf l.source.val
  have eq : i = (sources net y).idxOf l.source.val := Nat.succ.inj agree.length
  have through (j : Nat) (lt : j ≤ i) : (decodedLinks x)[j]? = (decodedLinks y)[j]? := by
    have bound : j < span net x (.outgoing l.source.val) := Nat.lt_succ_of_le lt
    have same := congrArg (·[j]?) agree.same.links
    rwa [List.getElem?_take_of_lt bound, List.getElem?_take_of_lt bound] at same
  rw [previous agree.left found, previous agree.right found]
  simp only [← eq]
  rw [through i le_rfl, through (i-1) (Nat.sub_le _ _)]

theorem lane_same {u v : Option Path} (packet : image.PacketDescriptor)
    (same : Matches (Shares net) (.outgoing l.source.val) u v)
    (found : linkOf net link = some l) :
    SwitchReady.laneOf net u link packet = SwitchReady.laneOf net v link packet := by
  rcases same with rfl | ⟨_, x, y, rfl, rfl, common⟩
  · rfl
  have eq := common.predecessor_eq found
  simp only [predecessor, decodedLinks] at eq
  simp only [SwitchReady.laneOf]
  congr 1
  funext f
  congr 1
  funext b
  exact congrArg (Prod.mk b) eq

end DispatchProof.Trip
