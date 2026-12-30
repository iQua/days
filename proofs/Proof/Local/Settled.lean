import Proof.Local.Spray
import Proof.Dispatch.Injection

/-! # The path choice of a packet that a host sends

The engine decodes the path of a sprayed packet from its choice and direction. After the commit of an injection the packet has a choice, because
the table of flows says the same about a flow as the image. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm (sprays)
open DispatchProof.Completion (bound same choiceOf choiceInst choiceCopy choice_reads flow_borrowed aimed aim)
open StoreProof (StoreInv)

variable {n : Node} {A : Owned} {o : State × State} {g l x y : State}

/-- The packet has its path choice, if it needs one. -/
def Settled (l : State) (p : Nat) : Prop := ∀ z, packets l p = some z → sprays l.image z.descriptor = true → l.spray.isSome = true → picked l.spray p ≠ none

/-- **After the commit the packet has its choice**, if its flow is sprayed. -/
theorem commit_picks {flow : event.FlowId} {p : event.PayloadId} {now : U64} (table : ∀ r, x.spray = some r → StoreInv choiceOf r.packets)
    (steered : DispatchProof.Completion.Steered x) (run : scalar.TransitionState.spray_commit_injection x flow p now = ok (.Ok (), y))
    {d : Packet} (its : d.flow = flow) (needs : sprays x.image d = true) (on : x.spray.isSome = true) : picked y.spray p.val ≠ none := by
  subst its
  unfold scalar.TransitionState.spray_commit_injection at run
  cases is : x.image.spray with
  | none => simp [sprays, is] at needs
  | some plan =>
  cases has : x.spray with
  | none => rw [has] at on; cases on
  | some runtime =>
  have inv := table _ has
  simp only [is, has, StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ inv, bind_ok] at run
  cases entry : StoreProof.storeMap choiceOf runtime.packets p.val with
  | some e =>
    simp only [entry, core.option.Option.is_some, ite_true] at run
    cases same run
    simp only [picked, has, Option.bind_some, entry]; nofun
  | none =>
  simp only [entry, core.option.Option.is_some, Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  obtain ⟨flows, caches, dense, size, aims, -⟩ := steered plan runtime is has
  rw [dense] at lent
  obtain ⟨rfl, missing, _⟩ | ⟨f, c, rfl, atF, -, -⟩ := flow_borrowed size lent
  · simp only [sprays, is, Option.any_some, (aimed aims _).1 missing, Option.any_none, Bool.and_false, Bool.false_eq_true] at needs
  obtain ⟨f', atF', aimF⟩ := (aimed aims _).2 f atF
  have routed : Completion.usesPaths f = true := by
    have eq : Completion.usesPaths f' = Completion.usesPaths f := (by simpa [aim] using aimF : _ ∧ _).1
    simp only [sprays, is, Option.any_some, atF', eq, Bool.and_eq_true] at needs
    exact needs.2
  have put : ∀ {v fl o' ps}, packet_store.PacketStore.insert choiceInst choiceCopy runtime.packets ⟨p, v⟩ = ok (o', ps) →
      picked (some { runtime with flows := fl, packets := ps }) p.val ≠ none := fun run => by
    obtain ⟨_, i, _, m, _⟩ := StoreProof.store_insert choiceInst choiceCopy choiceOf choice_reads _ inv _ (StoreProof.store_insert_room choiceInst choiceCopy choiceOf choice_reads _ inv _ run)
    cases same (run.symm.trans i)
    simp only [picked, Option.bind_some, m, StoreSpec.Map.put, choiceOf, ite_true]; nofun
  revert run
  suffices all : ∀ {m : Result (core.result.Result Unit scalar.ExecutionError × State)}, Sizes.Holds m (fun res => res.1 = .Ok () → picked res.2.spray p.val ≠ none) →
      m = ok (.Ok (), y) → picked y.spray p.val ≠ none by
    refine all ?_
    dsimp only [uncurry]
    simp only [HostArm.routed_read, bind_ok]
    rw [routed, ite_eq_left rfl]
    unwind
    all_goals repeat' first
      | exact fun _ => put ‹_›
      | (intro h; cases h; done)
      | (dsimp only [uncurry]; unwind)
  exact fun all run => all _ run rfl

theorem settled_target_agree {S : Bool} {a b : Packet} {e} (T : Twin n A o g l) (near : Near a b) (here : packets l b.id.val ≠ none)
    (settled : S = true → sprays l.image b = true → l.spray.isSome = true → picked l.spray b.id.val ≠ none) :
    Agree Eq (scalar.TransitionState.packet_remote_target_for_mode S g a e) (scalar.TransitionState.packet_remote_target_for_mode S l b e) := by
  obtain ⟨_, rfl, _⟩ := near
  unfold scalar.TransitionState.packet_remote_target_for_mode scalar.TransitionState.packet_remote_target_for scalar.TransitionState.next_lp
    scalar.TransitionState.flow
  cases S
  · walk
  · have := fun (a b : Packet) same' (here : packets l b.id.val ≠ none) => settled_path_agree (a := a) (b := b) T same' fun _ => here
    have picks := settled rfl
    walk
    exact picks ‹_› ‹_›

end LocalProof
