import Proof.Dispatch.AdaptiveRead
import Proof.Dispatch.AdaptiveWiring

/-! # The physical egress of each comparison

The two positions differ. The fabric orders the uplinks without
repetition, and two different neighbours cannot share a queue. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion

variable {a : Arrival} {i j p m : U32} {next : adaptive.AdaptiveState}

theorem Sampled.distinct (samples : Sampled a i j) (shape : Shape a.plan.fabric) : i.val ≠ j.val := by
  obtain ⟨h, _, order, _⟩ := next_hops_refines a.plan.fabric a.node.state_slot a.ends.last shape
  have eq : a.hops = expand h := order.symm
  obtain ⟨hi, hj, ne⟩ := AdaptiveSpec.samples_valid a.x.image.seed.val a.node.state_slot.val
    a.st.decisions.val a.hops.length samples.many
  have atIndex (k : Nat) (lt : k < a.hops.length) : a.hops[k]! = h.first.val + k := by
    rw [eq] at lt
    rw [eq, getElem!_pos _ _ (by exact lt)]
    simp [expand]
  rw [← samples.first, ← samples.second, draws, atIndex _ hi, atIndex _ hj]
  exact fun same => ne (Nat.add_left_cancel same)

def Cable (a : Arrival) (m : U32) (l : event.LinkId) : Prop :=
  adaptive.uplink a.plan.fabric a.node.state_slot m = ok (some l) ∧
    endsOf a.x.image l = (.switch a.node.state_slot.val, .switch m.val)

theorem Poll.cable (poll : Poll a i j p next) (joined : Joined a.x.image a.plan.fabric)
    (shape : Shape a.plan.fabric) (seen : Asked a i j m) : ∃ l, Cable a m l := by
  obtain ⟨_, l, _, _, link, ends⟩ := uplink_refines (p := m) (s := a.node.state_slot) (d := a.ends.last)
    (wiring shape joined.wired) poll.many (poll.candidate seen)
  exact ⟨l, link, physical ends⟩

theorem Poll.many_ports (poll : Poll a i j p next) (joined : Joined a.x.image a.plan.fabric)
    (shape : Shape a.plan.fabric) {s : image.SwitchState}
    (atSlot : a.x.switch_states.val[a.slot.val]? = some s) : s.queues.val.length ≠ 1 := by
  have hit (m : U32) (seen : Asked a i j m) :
      ∃ q ∈ s.queues.val, ∃ l, q.egress_link = some l ∧ Cable a m l := by
    obtain ⟨l, link⟩ := poll.cable joined shape seen
    obtain ⟨_, ran⟩ := poll.read seen
    obtain ⟨_, _, q, _, _, _, own, got, feeds, _⟩ := reading link.1 ran
    cases Option.some.inj (own.symm.trans atSlot)
    exact ⟨q, List.mem_of_getElem? got, l, feeds, link⟩
  obtain ⟨x, left, l, first, _, one⟩ := hit i (.inl rfl)
  obtain ⟨y, right, k, second, _, two⟩ := hit j (.inr (.inl rfl))
  intro single
  obtain ⟨q, eq⟩ := List.length_eq_one_iff.mp single
  rw [eq, List.mem_singleton] at left right
  cases left
  cases right
  cases Option.some.inj (first.symm.trans second)
  have same := one.symm.trans two
  exact poll.toSampled.distinct shape (by simpa using same)

end DispatchProof.AdaptiveArm
