import Proof.Dispatch.AdaptiveSamples
import Proof.Dispatch.AdaptiveTally
import Proof.Dispatch.AdaptiveRoute

/-! # A DRILL choice on the actual pre-admission queues

Only the ports sampled or remembered are required. A repeated read of
one of those ports is a read in the same state. The selected port and
the next memory are given by the routing part of AdaptiveSpec.Switch.step. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec AdaptiveProof Completion SwitchArm
open RailSpec (Node)

def Occupied (a : Arrival) (m : U32) (port : QueueSpec.Port) : Prop :=
  ∃ l s j q, Cable a m l ∧ a.x.switch_states.val[a.slot.val]? = some s ∧
    s.queues.val[j]? = some q ∧ q.egress_link = some l ∧
    Balanced a.x a.slot.val j q ∧ port = view a.x s q

structure Comparison (a : Arrival) (i j p : U32) (next : adaptive.AdaptiveState)
    (ports : Node → QueueSpec.Port) : Prop extends Sampled a i j where
  different : i.val ≠ j.val
  measured : ∀ m, Asked a i j m → Occupied a m (ports (.switch m.val))
  reads : Measures a i j (a.sw ports).load
  route : (a.sw ports).route (model a.plan.fabric) a.x.image.seed.val (target a) =
    some (.switch p.val, asSwitch a.node.state_slot ports next)
  selected : Asked a i j p
  chosen : p.val = AdaptiveSpec.choose (a.sw ports).load i.val j.val (a.st.memory.map (·.val))
  saved : next.memory = some p
  count : next.decisions.val = a.st.decisions.val + 1

variable {S : StateFamily} {im : SimulationImage S} {s : MachineState S}
  {a : Arrival} {i j p m : U32} {next : adaptive.AdaptiveState} {ports : Node → QueueSpec.Port}

theorem Comparison.least (c : Comparison a i j p next ports) (asked : Asked a i j m) :
    (a.sw ports).load p.val ≤ (a.sw ports).load m.val := by
  rw [c.chosen]
  obtain ⟨left, right, remembered⟩ :=
    AdaptiveSpec.choose_least (a.sw ports).load i.val j.val (a.st.memory.map (·.val))
  rcases asked with rfl | rfl | mem
  · exact left
  · exact right
  · exact remembered _ (by simp [mem])

theorem Poll.comparison (h : Poll a i j p next) (joined : Joined a.x.image a.plan.fabric)
    (shape : Shape a.plan.fabric) (store : StoreProof.StoreInv StoreProof.payloadOf a.x.packets)
    (copies : SavedCopies im a.x s)
    (charged : ∀ sw, a.x.switch_states.val[a.slot.val]? = some sw → sw.queues.val.length ≠ 1 →
      ∀ k q, sw.queues.val[k]? = some q → Balanced a.x a.slot.val k q) :
    ∃ ports, Comparison a i j p next ports := by
  classical
  have one (d : Node) : ∃ v : QueueSpec.Port, ∀ m : U32, d = .switch m.val → Asked a i j m →
      Occupied a m v ∧ ∀ n, a.measure m = ok (.Ok n) →
        v.depth + (v.busy.map (·.bytes)).getD 0 = n.val := by
    by_cases needed : ∃ m : U32, d = .switch m.val ∧ Asked a i j m
    · obtain ⟨m, rfl, seen⟩ := needed
      obtain ⟨l, cable⟩ := h.cable joined shape seen
      obtain ⟨n, read⟩ := h.read seen
      obtain ⟨sw, k, q, _, _, _, atSlot, found, link, row, cached, onWire, sum⟩ := reading cable.1 read
      have valid := charged sw atSlot (h.many_ports joined shape atSlot) _ _ found
      refine ⟨view a.x sw q, fun u same _ => ?_⟩
      cases UScalar.eq_of_val_eq (RailSpec.Node.switch.inj same)
      refine ⟨⟨l, sw, k.val, q, cable, atSlot, found, link, valid, rfl⟩, ?_⟩
      intro w again
      cases Completion.same (read.symm.trans again)
      rw [valid.depth row cached, onWire.busy store copies, sum]
    · exact ⟨AdaptiveSpec.emptyPort, fun m eq seen => (needed ⟨m, eq, seen⟩).elim⟩
  choose ports atPort using one
  have reads : Measures a i j (a.sw ports).load := fun m seen => (atPort _ m rfl seen).2
  obtain ⟨pick, remember, count⟩ := h.compare reads
  refine ⟨ports, h.toSampled, h.toSampled.distinct shape, fun m seen => (atPort _ m rfl seen).1,
    reads, h.route reads, ?_, pick, remember, count⟩
  rcases AdaptiveSpec.choose_mem (a.sw ports).load i.val j.val (a.st.memory.map (·.val)) with eq | eq | mem
  · exact .inl (UScalar.eq_of_val_eq (pick.trans eq))
  · exact .inr (.inl (UScalar.eq_of_val_eq (pick.trans eq)))
  · obtain ⟨m, stored, val⟩ := Option.map_eq_some_iff.mp mem
    exact .inr (.inr (stored.trans (congrArg some (UScalar.eq_of_val_eq (val.trans pick.symm)))))

end DispatchProof.AdaptiveArm
