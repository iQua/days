import Proof.Dispatch.Choices

/-! # The packets that a call injects

A run with spraying draws a choice when it injects a packet. `DrawsAll x y ps` says that a call injects the packets `ps`, in this order. -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime StoreProof

/-- **The call injects the packet `d`**: the shipped injection wrote the sprayer, and nothing
    else did. A run without spraying leaves the sprayer alone. -/
def Draws (SPRAY : Bool) (x y : scalar.TransitionState) (d : image.PacketDescriptor) : Prop :=
  y.image = x.image ∧ if SPRAY then ∃ w z now, w.image = x.image ∧ w.spray = x.spray ∧
    scalar.TransitionState.spray_commit_injection w d.flow d.id now = ok (.Ok (), z) ∧ y.spray = z.spray else y.spray = x.spray

/-- The part of the call before the injection leaves the sprayer alone. -/
theorem Draws.before {SPRAY : Bool} {x w y : scalar.TransitionState} {d : image.PacketDescriptor} (draws : Draws SPRAY w y d)
    (net : w.image = x.image) (spray : w.spray = x.spray) : Draws SPRAY x y d := by
  obtain ⟨net', draws⟩ := draws
  refine ⟨net'.trans net, ?_⟩
  cases SPRAY with
  | false => exact Eq.trans draws spray
  | true =>
    obtain ⟨v, z, now, netV, sprayV, rest⟩ := draws
    exact ⟨v, z, now, netV.trans net, sprayV.trans spray, rest⟩

/-- **The call injects the packets `ps`, in this order**, and does nothing else to the sprayer. -/
def DrawsAll : scalar.TransitionState → scalar.TransitionState → List image.PacketDescriptor → Prop
  | x, y, [] => y.image = x.image ∧ y.spray = x.spray
  | x, y, d :: ps => ∃ z, Draws true x z d ∧ DrawsAll z y ps

/-- The packets of `ps` that a call injects: all of them in a run with spraying, and none in another run. -/
def drawing (SPRAY : Bool) (ps : List image.PacketDescriptor) : List image.PacketDescriptor := if SPRAY then ps else []

theorem drawing_append (SPRAY : Bool) (ps qs : List image.PacketDescriptor) :
    drawing SPRAY (ps ++ qs) = drawing SPRAY ps ++ drawing SPRAY qs := by cases SPRAY <;> rfl

@[simp] theorem drawing_nil (SPRAY : Bool) : drawing SPRAY [] = [] := by cases SPRAY <;> rfl

theorem DrawsAll.image {ps : List image.PacketDescriptor} : ∀ {x y : scalar.TransitionState}, DrawsAll x y ps → y.image = x.image := by
  induction ps with
  | nil => exact fun I => I.1
  | cons d ps more => rintro x y ⟨z, draws, rest⟩; exact (more rest).trans draws.1

theorem DrawsAll.before {ps : List image.PacketDescriptor} {x w y : scalar.TransitionState} (I : DrawsAll w y ps)
    (net : w.image = x.image) (spray : w.spray = x.spray) : DrawsAll x y ps := by
  cases ps with
  | nil => exact ⟨I.1.trans net, I.2.trans spray⟩
  | cons d ps => obtain ⟨z, draws, rest⟩ := I; exact ⟨z, draws.before net spray, rest⟩

theorem DrawsAll.trans {ps qs : List image.PacketDescriptor} : ∀ {x y z : scalar.TransitionState}, DrawsAll x y ps → DrawsAll y z qs →
    DrawsAll x z (ps ++ qs) := by
  induction ps with
  | nil => exact fun one two => two.before one.1 one.2
  | cons d ps more => rintro x y z ⟨w, draws, rest⟩ two; exact ⟨w, draws, more rest two⟩

theorem DrawsAll.after {ps : List image.PacketDescriptor} {x w y : scalar.TransitionState} (I : DrawsAll x w ps)
    (net : y.image = w.image) (spray : y.spray = w.spray) : DrawsAll x y ps :=
  List.append_nil ps ▸ I.trans (qs := []) ⟨net, spray⟩

/-- One call after the other. Only the image and the sprayer have to agree in between. -/
theorem DrawsAll.join {SPRAY : Bool} {ps qs : List image.PacketDescriptor} {x w u z y : scalar.TransitionState}
    (one : DrawsAll w u (drawing SPRAY ps)) (two : DrawsAll z y (drawing SPRAY qs)) (net : w.image = x.image) (spray : w.spray = x.spray)
    (net' : z.image = u.image) (spray' : z.spray = u.spray) : DrawsAll x y (drawing SPRAY (ps ++ qs)) :=
  drawing_append SPRAY ps qs ▸ (one.before net spray).trans (two.before net' spray')

/-- One packet. -/
theorem Draws.injects {SPRAY : Bool} {x y : scalar.TransitionState} {d : image.PacketDescriptor} (draws : Draws SPRAY x y d) :
    DrawsAll x y (drawing SPRAY [d]) := by
  cases SPRAY with
  | false => exact draws
  | true => exact ⟨y, draws, rfl, rfl⟩

/-- **The call treats the packets `ps` in this order**: it injects a packet, or the flow of the packet is not sprayed and the call leaves the
    sprayer alone. The timer of a Go-back-N queue pair has the second form. -/
def DrawsEach : scalar.TransitionState → scalar.TransitionState → List image.PacketDescriptor → Prop
  | x, y, [] => y.image = x.image ∧ y.spray = x.spray
  | x, y, d :: ps => ∃ z, (Draws true x z d ∨ (∀ f, entryNow x d.flow = some f → usesPaths f ≠ true) ∧ z.image = x.image ∧ z.spray = x.spray) ∧
      DrawsEach z y ps

theorem DrawsAll.each {ps : List image.PacketDescriptor} : ∀ {x y : scalar.TransitionState}, DrawsAll x y ps → DrawsEach x y ps := by
  induction ps with
  | nil => exact id
  | cons d ps more => rintro x y ⟨z, draws, rest⟩; exact ⟨z, .inl draws, more rest⟩

theorem DrawsEach.after {ps : List image.PacketDescriptor} {w y : scalar.TransitionState} (net : y.image = w.image) (spray : y.spray = w.spray) :
    ∀ {x : scalar.TransitionState}, DrawsEach x w ps → DrawsEach x y ps := by
  induction ps with
  | nil => exact fun I => ⟨net.trans I.1, spray.trans I.2⟩
  | cons d ps more => rintro x ⟨z, one, rest⟩; exact ⟨z, one, more rest⟩

end DispatchProof.Completion
