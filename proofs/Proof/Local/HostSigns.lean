import Proof.Local.HostService
import Proof.Local.NsccWrite

/-! # Moving the NSCC stamp to the end of a host start

The service and the target use the packet's size, flow, path and direction.
A change to the time in the ACK leaves all four alone. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (AfterStamp nsccAck nsccWrite nsccKind)
open DispatchProof.Completion (bound same)
open StoreProof (StoreInv payloadOf specOf storeView)

variable {n : Node} {x y : State} {parent : event.Event} {children c : alloc.vec.Vec event.Event}
  {H S : Bool} {slot position : Usize} {out out' : Option Outgoing}

/-- HPCC runs with selective recovery off. Otherwise this is the write on
    the packet in service, if the call put one there. -/
def Timed (hpcc on : Bool) (slot : Usize) (now : U64) (z w : State) : Prop :=
  (hpcc = true → w = z) ∧ (hpcc = false → ∀ s, (HostArm.states z.hosts)[slot.val]? = some s →
    AfterStamp on now (s.in_service.map (·.val)) z w)

private theorem target_after {on : Bool} {now : U64} {left : Option Nat} (d : Packet) (link : event.LinkId)
    (stamp : AfterStamp on now left x y) :
    scalar.TransitionState.packet_remote_target_for_mode S y (nsccWrite on now d) link =
      scalar.TransitionState.packet_remote_target_for_mode S x d link := by
  obtain ⟨_, _, rfl⟩ := stamp.alone
  by_cases no : nsccAck on d.kind = false
  · rw [HostArm.nscc_untouched no]; rfl
  obtain ⟨i, flow, size, mark, kind⟩ := d
  cases kind <;> try exact absurd rfl no
  simp only [nsccWrite, nsccKind]
  split
  · split <;> rfl
  · rfl

/-- Moving the stamp over the send and the sequence-number increment. -/
theorem signs_before (store : StoreInv payloadOf x.packets) (off : H = true → x.has_selective_roce = false)
    (run : signs H S x n parent slot position children out = ok (.Ok (), y, c, out')) :
    ∃ z, serves H S x n parent slot position children out = ok (.Ok (), z, c, out') ∧
      Timed H x.has_selective_roce slot parent.key.time_ns z y := by
  unfold signs serves servesWith at *
  refine Tails run fun ⟨r, x₁⟩ taken run => ?_
  opens at run
  cases r with
  | Err => ended at run
  | Ok link =>
  obtain ⟨link, p⟩ := link
  obtain ⟨_, _, table, _, _, _, frame⟩ := HostArm.service_at store taken
  have flag := (service_table taken).2
  goes at run
  refine Tails run fun r _ run => ?_
  cases r with
  | Err => ended at run
  | Ok d =>
  goes at run
  refine Tails run fun b _ run => ?_
  cases b with
  | true => ended at run
  | false =>
  goes at run
  obtain ⟨⟨r, x₂⟩, begun, run⟩ := bound run
  opens at run
  cases r with
  | Err => ended at run
  | Ok packet =>
  have kept : StoreInv payloadOf x₁.packets := table.symm ▸ store
  obtain ⟨z, packet, start, rfl, stamp⟩ := HostArm.host_start kept begun
  rw [start, bind_ok]
  dsimp only [uncurry]
  goes at run
  rw [flag] at stamp run
  cases H with
  | true =>
    have no : nsccAck x.has_selective_roce packet.kind = false := by
      rw [off rfl]; cases packet.kind <;> rfl
    obtain ⟨e, _, is, _, _, _, at'⟩ := HostArm.begun kept start
    have here : packets z p.val = some { e with resident := { e.resident with transmitters := e.resident.transmitters + 1 } } :=
      (congrFun at' _).trans (ite_eq_left rfl)
    have same' := (stamp.action rfl here).1 (by rw [is] at no; exact no)
    rw [same', HostArm.nscc_untouched no] at run
    exact ⟨y, run, fun _ => rfl, nofun⟩
  | false =>
  refine Tails run fun r _ run => ?_
  cases r with
  | Err => ended at run
  | Ok arrival =>
  goes at run
  refine Tails run fun o _ run => ?_
  refine Tails run fun r _ run => ?_
  cases r with
  | Err => ended at run
  | Ok departure =>
  goes at run
  rw [target_after packet _ stamp] at run
  refine Tails run fun target _ final => ?_
  simp only [scalar.host.TransitionState.send_host_int, Bool.false_eq_true, ite_false, bind_ok, uncurry] at final ⊢
  obtain ⟨_, _, _, _, ⟨ps, rfl⟩, _, _⟩ := HostArm.begun kept start
  obtain ⟨ps', os, rfl⟩ := stamp.alone
  refine Tails final fun ⟨o, back⟩ lent final => ?_
  cases o with
  | none => obtain ⟨_, _, final⟩ := bound final; ended at final
  | some pair =>
  obtain ⟨s, i⟩ := pair
  opens at final
  obtain ⟨⟨r, v, c'⟩, emit, final⟩ := bound final
  rw [emit, bind_ok]
  cases same final
  refine ⟨_, rfl, nofun, fun _ t at' => ?_⟩
  have E := HostArm.entered lent
  cases (HostArm.borrowed lent { s with next_origin_seq := v }).now.symm.trans at'
  cases frame.now.symm.trans E.state
  exact stamp.frame rfl rfl rfl rfl rfl

/-- Choosing no packet means no write. A sender and a waiting packet
    both reach the same service above. -/
theorem start_before (store : StoreInv payloadOf x.packets) (off : H = true → x.has_selective_roce = false)
    (where' : scalar.TransitionState.local_state_slot x n = ok (.Ok slot))
    (run : startOf (signs H S) S x n parent children out = ok (.Ok (), y, c, out')) :
    ∃ z, startOf (serves H S) S x n parent children out = ok (.Ok (), z, c, out') ∧
      Timed H x.has_selective_roce slot parent.key.time_ns z y := by
  refine start_over (R := fun _ => Timed H x.has_selective_roce slot parent.key.time_ns)
    ?_ store ?_ (fun _ _ _ h => h) run
  · intro _ inv k pos idle
    cases same (where'.symm.trans pos)
    refine ⟨fun _ => rfl, fun _ s at' => ?_⟩
    rw [idle s at']
    exact .empty _ _ inv
  · intro w k j mid inv pos flag _ go
    cases same (where'.symm.trans pos)
    rw [← flag]
    exact signs_before inv (flag.symm ▸ off) go

end LocalProof
