import Proof.Dispatch.OnSpec.PortAdmission

/-! # The contribution of a new high-priority packet

The high FIFO grows by the size that enters it, including when the
switch trims this packet at this very arrival. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchArrive

variable {port next : trim.TrimQueueState} {id : event.PayloadId} {n limit : U64}
  {net : image.SimulationImage} {link : Option event.LinkId} {d : image.PacketDescriptor}
  {decision : Option QueueSpec.Action} {request : trim.TrimArrival} {out : trim.TrimOutcome}
  {cut : Option U64}

private theorem accounted_join (join : trim.join_high port id n limit = ok (true, next)) :
    next.high_bytes.val = port.high_bytes.val + n.val := by
  obtain ⟨p, ran, spec⟩ := TrimProof.join_spec port id n limit
  obtain ⟨fits, rfl⟩ := Prod.mk.inj (same (ran.symm.trans join))
  rw [ite_eq_left (of_decide_eq_true fits)] at spec
  exact spec.2.1

private theorem high_charge (ask : asked net decision d = some request)
    (ran : trim.arrive port d.id d.size_bytes request = ok (out, next))
    (joined : gateOf next out = .high (highView next) cut) :
    next.high_bytes.val = port.high_bytes.val + (reshaped net link d cut).size_bytes.val := by
  cases request with
  | Data action trimmable =>
    cases action <;> cases trimmable <;> try (cases same ran; cases joined)
    have selective' : selective net d = true := by
      unfold SwitchArrive.asked at ask
      split at ask
      · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp ask
        exact (Bool.and_eq_true_iff.mp (trim.TrimArrival.Data.inj eq).2).2
      · split at ask <;> cases ask
    obtain ⟨h, kind⟩ : ∃ h, d.kind = .RoceData h := by
      unfold selective at selective'
      split at selective'
      · exact ⟨_, by assumption⟩
      · cases selective'
    simp only [trim.arrive, ite_true] at ran
    obtain ⟨size, _, ran⟩ := bound ran
    obtain ⟨⟨b, p⟩, join, ran⟩ := bound ran
    cases b
    · cases same ran; cases joined
    simp only [lift, bind_ok] at ran
    cases same ran
    cases joined
    simp only [reshaped, kind]
    exact accounted_join join
  | _ =>
    simp only [trim.arrive] at ran
    obtain ⟨⟨b, p⟩, join, ran⟩ := bound ran
    cases b <;> cases same ran <;> cases joined
    exact accounted_join join

theorem AdmissionAt.high_change {j count : Nat} {k : Kept} {q : image.SwitchQueueState}
    {a : Raw} {mark : Bool} {bytes : U64}
    (h : AdmissionAt j k q bytes count d a mark (.high port cut)) :
    ∃ t, trimOf q.pfc = some t ∧ port.high.contents = t.high.contents ++ [d.id] ∧
      port.high_bytes.val = t.high_bytes.val + (reshaped k.net q.egress_link d cut).size_bytes.val := by
  have trims := h.2
  cases which : trimOf q.pfc <;> rw [which] at trims
  · obtain ⟨_, _, eq⟩ := trims
    cases eq
  rename_i t
  obtain ⟨ask, out, next, asked, ran, eq, _⟩ := trims
  have contents := arrive_joins ran
  cases out <;> cases eq <;> refine ⟨t, rfl, ?_, high_charge (next := next) asked ran rfl⟩ <;> exact contents.1

end DispatchProof.OnSpec
