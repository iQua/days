import Proof.Local.FalconReply
import Proof.Dispatch.FalconLanded
import Proof.Dispatch.FalconAnswerCall
import Proof.Dispatch.FalconReaction

/-! # A successful Falcon handler needs an endpoint on this host -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)
open scalar.host.falcon.TransitionState

variable {S : Bool} {n : Node} {A : Owned} {o : State × State} {g l : State} {p : Packet}
  {parent : event.Event} {children : alloc.vec.Vec event.Event}
  {y : State} {c : alloc.vec.Vec event.Event}

open DispatchProof.HostArm
open StoreProof (StoreInv payloadOf)

def NoFalcon (n : Node) (g : State) : Prop :=
  ∀ s, (states g.hosts)[n.state_slot.val]? = some s →
    (receiversOf s).falcon = [] ∧ ∀ v ∈ s.generators.val, ∀ h, v.kind ≠ .Falcon h

private theorem no_receiver {s : image.HostState} {flow r}
    (empty : (receiversOf s).falcon = []) : FalconProof.receiverAt s.swift_receivers flow ≠ some r := by
  rcases port : s.swift_receivers with _ | ⟨_, _ | ends⟩ <;>
    simp [receiversOf, falconReceivers, FalconProof.receiverAt, FalconProof.endsOf, port] at empty ⊢
  rw [empty]; intro e; cases e

theorem no_falcon_data {header} (whole : g.local_node = none) (inv : StoreInv payloadOf g.packets)
    (W : NoFalcon n g) : host_falcon_data S g n parent p header children ≠ ok (.Ok (), y, c) := by
  intro run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, step, deliver, _⟩ := falcon_data_call run
  obtain ⟨s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, put, _, _, _, _, T, _⟩ :=
    falcon_landed whole inv step deliver
  exact no_receiver (W s T.host).1 put.changed.1

theorem no_falcon_ack {flow} (whole : g.local_node = none) (W : NoFalcon n g) :
    host_falcon_ack_due S g n parent flow children ≠ ok (.Ok (), y, c) := by
  intro run
  obtain ⟨_, _, _, _, read, _⟩ := falcon_held_call run
  obtain ⟨s, _, _, _, _, _, _, _, _, lend, _, _, _, put, _⟩ := falcon_held read
  exact no_receiver (W s (state_lent whole lend).1).1 put.changed.1

theorem no_falcon_timeout (whole : g.local_node = none) (W : NoFalcon n g) :
    host_falcon_timeout g n parent children ≠ ok (.Ok (), y, c) := by
  intro run
  unfold host_falcon_timeout at run
  obtain ⟨⟨r, _, _⟩, alarm, run⟩ := bound run
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    obtain ⟨_, _, _, _, _, h, _, _, _, lend, kind, _⟩ := FalconProof.expired_ran alarm
    obtain ⟨s, i, w, L, rfl⟩ := lent whole lend
    exact (W s L.state).2 _ (List.mem_of_getElem? L.generator) h kind

private theorem position_keeps {flow pos} (whole : g.local_node = none)
    (run : scalar.TransitionState.source_position g n flow = ok (.Ok (some pos), y)) :
    y.local_node = none ∧ states y.hosts = states g.hosts ∧
    ∀ i, (indices y.hosts)[n.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index flow = ok (some pos, i.index) := by
  unfold scalar.TransitionState.source_position at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  cases same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨_ | ⟨s, i⟩, back⟩, read, run⟩ := bound run
  · cases same run
  have E := entered read
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨_, index⟩, first, run⟩ := bound run
  cases index_same first
  cases same run
  refine ⟨whole, ?_, ?_⟩
  · obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.state
    exact (E.stored s i).trans ((congrArg _ eq.symm).trans (List.set_getElem_self fits))
  · intro j at'
    have here : (indices (back (some (s, i))))[n.state_slot.val]? = some i := by
      rw [show indices _ = _ from congrArg Prod.fst (E.kept s)]
      simpa [layout] using E.index
    cases Option.some.inj (here.symm.trans at')
    exact first

theorem no_falcon_reply {k header} (host : n.kind = .Host) (whole : g.local_node = none)
    (inv : StoreInv payloadOf g.packets) (W : NoFalcon n g) :
    host_falcon_reply S g n parent p (k, header) children ≠ ok (.Ok (), y, c) := by
  intro run
  obtain ⟨x₀, _, _, _, _, _, _, _, _, _, pick, gone, reply, _⟩ := falcon_reply_call run
  have took := took_bits whole host pick
  obtain ⟨hs, rfl⟩ : ∃ hs, x₀ = { g with hosts := hs } := ⟨_, took.fields⟩
  have C := consumed (x := { g with hosts := hs }) inv gone
  obtain ⟨_, other, pos, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, place, _, _, look, kind, _⟩ :=
    FalconProof.replied_ran reply
  obtain ⟨all', kept, first⟩ := position_keeps (C.whole.trans whole) place
  obtain ⟨s', i, v, L, rfl⟩ := lent_at all' first look
  have read := L.state
  rw [kept, C.hosts] at read
  obtain ⟨s, here, shape, _⟩ := took.host read
  generalize s'.swift_receivers = both at shape
  subst s'
  exact (W s here).2 _ (List.mem_of_getElem? L.generator) h kind

end LocalProof
