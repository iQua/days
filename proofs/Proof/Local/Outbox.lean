import Proof.Local.SwitchComplete

/-! # The outbox of a call

In a run with HPCC the start of a transmission puts the telemetry record of the packet into an outbox. Both calls put the same record
for the same LP there. The descriptor that comes with it may differ in the congestion bit, as every copy of a packet. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

abbrev Outgoing := alloc.vec.Vec scalar.hpcc.OutboundHpccInt

/-- What two calls did to their outboxes: nothing, or one more record in each. Only a run with HPCC sends one. -/
inductive Boxed (H : Bool) : Option Outgoing → Option Outgoing → Option Outgoing → Option Outgoing → Prop
  | none {out out'} : Boxed H out out' out out'
  | one {v w v' w' : Outgoing} {t a b r} : H = true → Near a b → v'.val = v.val ++ [⟨t, a, r⟩] → w'.val = w.val ++ [⟨t, b, r⟩] → Boxed H (some v) (some w) (some v') (some w')

/-- In a run with HPCC both calls have an outbox. -/
def Boxes (H : Bool) (out out' : Option Outgoing) : Prop := H = true → ∃ v w, out = some v ∧ out' = some w

theorem Boxes.off {out out'} : Boxes false out out' := nofun
theorem Boxes.on {v w : Outgoing} : Boxes true (some v) (some w) := fun _ => ⟨v, w, rfl, rfl⟩

theorem Boxed.off {out x y} (B : Boxed false out out x y) : x = y := by
  cases B with
  | none => rfl
  | one h => cases h

@[agree] theorem box_agree {v w : Outgoing} {t a b r} (near : Near a b) :
    Agree (fun x y => x.val = v.val ++ [⟨t, a, r⟩] ∧ y.val = w.val ++ [⟨t, b, r⟩])
      (alloc.vec.Vec.push v (⟨t, a, r⟩ : scalar.hpcc.OutboundHpccInt)) (alloc.vec.Vec.push w (⟨t, b, r⟩ : scalar.hpcc.OutboundHpccInt)) :=
  fun _ _ x y => ⟨DispatchProof.Route.pushed x, DispatchProof.Route.pushed y⟩

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

@[agree] theorem deliver_box_agree {t a b r} {v w : Outgoing} (T : Twin n A o g l) (near : Near a b) :
    Agree (Step fun _ _ x y => Twin n A o x.1 y.1 ∧ Boxed true (some v) (some w) x.2 y.2 ∧ y.1.hosts = l.hosts ∧ y.1.packets = l.packets)
      (scalar.TransitionState.deliver_hpcc_int g t a r (some v)) (scalar.TransitionState.deliver_hpcc_int l t b r (some w)) := by
  unfold scalar.TransitionState.deliver_hpcc_int
  walk

end LocalProof
