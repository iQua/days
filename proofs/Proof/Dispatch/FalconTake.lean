import Proof.Dispatch.FalconReplyCall

/-! # Taking the bitmap of a reply

Only the live row of the arriving packet disappears. Writing its sender
later overwrites this same host slot and keeps all the other live rows. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm OnSpec

variable {x y z : Rust} {node : image.NodeDescriptor} {p : image.PacketDescriptor} {b : Array U64 2#usize}

structure TookBits (x y : Rust) (node : image.NodeDescriptor) (p : image.PacketDescriptor) (b : Array U64 2#usize) :
    Prop where
  fields : y = { x with hosts := y.hosts }
  slots : layout y.hosts = layout x.hosts
  host : ∀ {s'}, (states y.hosts)[node.state_slot.val]? = some s' →
    ∃ s, (states x.hosts)[node.state_slot.val]? = some s ∧
      s' = { s with swift_receivers := s'.swift_receivers } ∧
      withoutBitmaps s'.swift_receivers = withoutBitmaps s.swift_receivers ∧
      FalconBits p.kind (replyIn (bitmapsOf s.swift_receivers) p.id.val) b ∧
      (∀ q, q ≠ p.id.val → replyIn (bitmapsOf s'.swift_receivers) q = replyIn (bitmapsOf s.swift_receivers) q) ∧
      (∀ s₁, (states y.hosts).set node.state_slot.val s₁ = (states x.hosts).set node.state_slot.val s₁)

theorem took_bits (whole : x.local_node = none) (host : node.kind = .Host) (pick : FalconOption x node p y b) :
    TookBits x y node p b := by
  cases pick with
  | empty plain =>
    have tag := same ((SackTable.carries_eq p.kind).symm.trans plain)
    exact ⟨rfl, rfl, fun {_} here => ⟨_, here, rfl, rfl, by simp [FalconBits, tag], fun _ _ => rfl, fun _ => rfl⟩⟩
  | took tag run bitmap =>
    have carry := same ((SackTable.carries_eq p.kind).symm.trans tag)
    unfold scalar.sack.TransitionState.take_sack at run
    obtain ⟨⟨r, back⟩, read, run⟩ := bound run
    cases r with
    | Err _ => cases same run
    | Ok old =>
    obtain ⟨⟨o, next⟩, remove, run⟩ := bound run
    obtain ⟨r, get, run⟩ := bound run
    cases same run
    cases o with
    | none => cases same get
    | some v =>
    cases same get
    have change := SackTable.removed remove
    unfold scalar.sack.TransitionState.live_sack at read
    obtain ⟨r, place, read⟩ := bound read
    simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at place
    cases same place
    have slotted : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
    rw [host] at read
    dsimp only at read
    obtain ⟨⟨o, put⟩, enter, read⟩ := bound read
    cases o with
    | none => simp [scalar.invalid_slot] at read
    | some pair =>
    obtain ⟨s, i⟩ := pair
    have E := entered enter
    have here := E.state
    rw [slotted] at here
    obtain ⟨⟨o, putT⟩, loan, read⟩ := bound read
    cases o with
    | none => obtain ⟨_, _, read⟩ := bound read; cases same read
    | some f =>
    cases same read
    change image.HostState.falcon_mut s = _ at loan
    unfold image.HostState.falcon_mut at loan
    rcases port : s.swift_receivers with _ | ⟨rows, _ | ends⟩ <;> rw [port] at loan <;> cases same loan
    let t := { s with swift_receivers := some ⟨rows, some { f with live := next }⟩ }
    have write := E.stored t i
    rw [slotted] at write
    refine ⟨rfl, E.kept t, ?_⟩
    intro s' at'
    change (states (put (some (t, i))))[node.state_slot.val]? = some s' at at'
    rw [write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at at'
    cases at'
    refine ⟨s, here, rfl, by rw [port]; rfl, ?_, ?_, ?_⟩
    · rw [FalconBits, ite_eq_left carry, port]
      exact ⟨_, change.was, bitmap⟩
    · rw [port]
      exact change.other
    · intro s₁
      change (states (put (some (t, i)))).set _ _ = _
      rw [write, List.set_set]

theorem TookBits.consumed {a : Raw} (pick : TookBits x y node p b) (C : Consumed y z a p) :
    Consumed x { z with hosts := x.hosts } a p := by
  obtain ⟨hs, eq⟩ : ∃ hs, y = { x with hosts := hs } := ⟨_, pick.fields⟩
  subst y
  exact ⟨rfl, C.net, C.whole, C.segments, C.timers, C.flag, C.switches, C.store, C.ends,
    C.paths.around rfl rfl rfl rfl rfl, C.lengths, C.wrote.frame rfl rfl⟩

end DispatchProof.HostArm
