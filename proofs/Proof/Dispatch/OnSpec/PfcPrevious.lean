import Proof.Dispatch.OnSpec.PfcHops
import Proof.Dispatch.AdaptiveIngress

/-! # The ingress of the routing decision

Read the previous link on the path before admission. It is
unchanged by the outgoing choice and is an indexed incoming cable
of the switch. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime
open AdaptiveProof Completion AdaptiveArm
open SprayProof (decodedLinks)
open RailSpec (Node)

variable {im : image.SimulationImage} {a : Arrival} {old value : U32}
    {x y : Trip.Path} {k : Nat} {id : event.LinkId} {out : Node}

theorem egress_of_passage (pass : Passage im a old value x y k id out)
    (point : Point im a.plan a.node) (joined : Completion.Joined im a.plan.fabric) :
    ∃ l, HostArm.linkOf im id = some l ∧ l.source = a.node.id := by
  obtain ⟨l, row, own, place⟩ := Start.decoded_source joined
    (List.getElem?_eq_some_iff.mp pass.attached.1).1 (List.getElem?_eq_some_iff.mp pass.attached.2).1
    pass.after (List.mem_of_getElem? pass.link)
  exact ⟨l, Start.link_found row own, point.only (by rw [place, pass.physical])⟩

theorem previous (pass : Passage im a old value x y k id out)
    (shape : Shape a.plan.fabric) (joined : Completion.Joined im a.plan.fabric) :
    0 < k ∧ ∃ prev, (decodedLinks x)[k-1]? = some prev ∧
      table a.plan.fabric (endsOf im) prev = ((endsOf im prev).1, .switch a.node.state_slot.val) := by
  have hs := (List.getElem?_eq_some_iff.mp pass.attached.1).1
  have hd := (List.getElem?_eq_some_iff.mp pass.attached.2).1
  have pos := after_host joined hs hd pass.after pass.link (congrArg Prod.fst pass.physical)
  have inside := (List.getElem?_eq_some_iff.mp pass.link).1
  have lt : k - 1 < k := by omega
  have same := congrArg (·[k-1]?) pass.earlier.links
  rw [List.getElem?_take_of_lt lt, List.getElem?_take_of_lt lt] at same
  obtain ⟨prev, hit⟩ : ∃ l, (decodedLinks y)[k-1]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have dest := next_end joined hs hd pass.after hit
  rw [Nat.sub_add_cancel pos, pass.link, Option.map_some, Option.getD_some, pass.physical] at dest
  exact ⟨pos, prev, same.trans hit, (in_table shape joined.wired pass.attached pass.after
    (List.mem_of_getElem? hit)).trans (Prod.ext rfl dest)⟩

theorem entered {via : Option Trip.Path} {flow : image.FlowDescriptor} {kind : image.PacketKind}
    (pass : Passage im a old value x y k id out)
    (point : Point im a.plan a.node) (joined : Completion.Joined im a.plan.fabric)
    (commit : Trip.Matches (Trip.Shares im) (.incoming a.node.id.val) (some x) via)
    (terminal : (if HostArm.forward kind then flow.target else flow.source) ≠ a.node.id) :
    ∃ prev, SwitchArrive.enteredOver im via a.node.id (some id) flow kind = some prev ∧
      table a.plan.fabric (endsOf im) prev = ((endsOf im prev).1, .switch a.node.state_slot.val) := by
  obtain ⟨l, found, home⟩ := egress_of_passage pass point joined
  obtain ⟨pos, prev, hit, edge⟩ := previous pass point.shape joined
  have simple := AdaptiveArm.simple point.placing joined pass.attached pass.before
  refine ⟨prev, ?_, edge⟩
  rw [← Trip.entered_same commit found home terminal, simple.entered found home terminal]
  simp only [Trip.index_at simple.distinct pass.here, pass.here, Nat.ne_of_gt pos,
    reduceCtorEq, or_self, ite_false, hit]

end DispatchProof.OnSpec.Adaptive.Pause
