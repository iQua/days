import Proof.Dispatch.FalconAnswerCall

/-! # The live row and the reverse route of a Falcon reply -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {x y w : Rust} {n : image.NodeDescriptor} {p : event.PayloadId}
  {s : image.HostState} {row : Option image.SackReply}

/-- Attaching the bitmap of a new reply changes just the live table of
    its host. The endpoint maps survive this write. -/
theorem PutBits.attached (put : PutBits x y n p row) (whole : x.local_node = none)
    (host : n.kind = .Host) (here : (states x.hosts)[n.state_slot.val]? = some s)
    (tag : ∀ v ∈ row, v.acknowledged_bytes = 0#u64) :
    ∃ receivers, y = { x with hosts := y.hosts } ∧ layout y.hosts = layout x.hosts ∧
      states y.hosts = (states x.hosts).set n.state_slot.val { s with swift_receivers := receivers } ∧
      AddsReply (bitmapsOf s.swift_receivers) (bitmapsOf receivers) (some p.val) row ∧
      withoutBitmaps receivers = withoutBitmaps s.swift_receivers := by
  cases row with
  | none =>
    obtain rfl : y = x := put
    refine ⟨s.swift_receivers, rfl, rfl, ?_, rfl, rfl⟩
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp here
    exact ((congrArg _ eq.symm).trans (List.set_getElem_self inside)).symm
  | some v =>
    rw [PutBits] at put
    simp only [scalar.sack.TransitionState.put_sack, image.SackReply.is_bitmap, tag v rfl, decide_true, bind_ok] at put
    obtain ⟨⟨r, back⟩, read, put⟩ := bound put
    cases r with
    | Err _ => cases same put
    | Ok old =>
    obtain ⟨⟨o, next⟩, insert, put⟩ := bound put
    cases o with
    | some _ => cases same put
    | none =>
    cases same put
    have change := SackTable.inserted insert
    unfold scalar.sack.TransitionState.live_sack at read
    obtain ⟨r, place, read⟩ := bound read
    simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at place
    cases same place
    have slotted : (UScalar.cast .Usize n.state_slot).val = n.state_slot.val := by simp
    rw [host] at read
    dsimp only at read
    obtain ⟨⟨o, give⟩, enter, read⟩ := bound read
    cases o with
    | none => simp [scalar.invalid_slot] at read
    | some pair =>
    obtain ⟨s₀, i⟩ := pair
    have E := entered enter
    have found := E.state
    rw [slotted] at found
    obtain rfl := Option.some.inj (found.symm.trans here)
    obtain ⟨⟨o, putT⟩, loan, read⟩ := bound read
    cases o with
    | none => obtain ⟨_, _, read⟩ := bound read; cases same read
    | some f =>
    cases same read
    change image.HostState.falcon_mut s₀ = _ at loan
    unfold image.HostState.falcon_mut at loan
    rcases port : s₀.swift_receivers with _ | ⟨rows, _ | ends⟩ <;> rw [port] at loan <;> cases same loan
    let receivers : Option image.SwiftHostReceivers := some ⟨rows, some { f with live := next }⟩
    let t := { s₀ with swift_receivers := receivers }
    have write := E.stored t i
    rw [slotted] at write
    refine ⟨receivers, rfl, E.kept t, write, ?_, rfl⟩
    rw [AddsReply]
    refine ⟨?_, fun q ne => change.other q (fun eq => ne (congrArg some eq.symm))⟩
    intro q eq
    obtain rfl := Option.some.inj eq
    exact change.now

/-- Reading a live input label agrees with the entry fixed by the run.
    The separate log of departed choices cannot supply a label here. -/
theorem echoed_label {S : Bool} {label : Option U32} (choosing : Choosing x)
    (current : ¬Spent x p.val) (read : scalar.host.TransitionState.echoed_choice S x p = ok label) :
    label = if S then replyLabel x.image (drawnFor x p) else none := by
  cases S with
  | false => exact (same (show ok (none : Option U32) = ok label from read)).symm
  | true =>
  rw [echo_choice] at read
  unfold replyLabel
  split at read
  · rename_i on
    rw [ite_eq_left on]
    exact (same read).symm
  rename_i off
  rw [ite_eq_right off]
  rw [scalar.TransitionState.spray_packet_choice] at read
  simp only [ite_true, drawnFor]
  cases has : x.spray with
  | none => rw [has] at read; exact (same read).symm
  | some rt =>
    have live : newest rt.departed.val p = none := by_contra fun held => current ⟨_, rfl, rt, has, held⟩
    rw [has] at read
    dsimp only at read
    rw [StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (choosing.table rt has), bind_ok] at read
    simp only [Option.bind_some, choiceAt]
    cases entry : StoreProof.storeMap choiceOf rt.packets p.val <;> rw [entry] at read <;>
      simpa [core.option.Option.map, live,
        scalar.TransitionState.spray_packet_choice.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SprayPacketEntryU32.call_once] using read.symm

def ReverseAck (k : image.PacketKind) : Prop :=
  (∃ h, k = .FalconAck h) ∨ (∃ h, k = .FalconExtendedAck h) ∨ (∃ h, k = .FalconNack h)

theorem ReverseAck.fields {k} (ack : ReverseAck k) : kindOf k = .feedback ∧ falconPacket k = true ∧ forward k = false := by
  rcases ack with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

variable {S : Bool} {ack : Ack} {value : Option U32}

theorem LabelFor.echoes {e} (label : LabelFor S w ack value) (net : w.image = x.image)
    (stored : packets x p.val = some e)
    (kind : e.descriptor.kind = .FalconAckTimer ∨ ∃ h, e.descriptor.kind = .FalconData h)
    (flow : ack.packet.flow = e.descriptor.flow) (reply : ReverseAck ack.packet.kind)
    (chosen : S = true ∧ value ≠ none) : Echoes x p ack.packet := by
  obtain ⟨rfl, used⟩ := chosen
  simp only [LabelFor, ite_true] at label
  obtain ⟨b, has, rfl⟩ := label
  cases b
  · exact absurd rfl used
  refine ⟨e, stored, flow, .inr ⟨kind, reply, ?_⟩⟩
  unfold scalar.TransitionState.has_label at has ⊢
  rw [net] at has
  exact has

/-- The decoder uses the receiver's label on a PLB flow. A routed
    Falcon flow without PLB takes its descriptor's reverse route. -/
theorem LabelFor.reverse (label : LabelFor S w ack value) (net : w.image = x.image) (after : y.image = x.image)
    (steers : Steers S x) (before : KeepsPaths x w)
    (paths : KeepsPaths w y (fun p => (S = true ∧ value ≠ none) ∧ p = ack.packet.id))
    (copy : Copied S w y ack.packet value) (reply : ReverseAck ack.packet.kind)
    (bare : drawnFor x ack.packet.id = none) : HasPath S x y ack.packet := by
  intro sprayed
  obtain ⟨on, need⟩ := Bool.and_eq_true_iff.mp sprayed
  subst S
  obtain ⟨eligible, plan, f, is, at', routed⟩ := Start.sprays_iff.mp need
  have prior := before.choosing steers.choosing
  have live := before.sprays.trans (steers.on rfl)
  obtain ⟨rt, has⟩ := Option.isSome_iff_exists.mp (paths.sprays.trans live)
  have decoded := Start.decodes_choice (paths.choosing prior) (after ▸ is) has eligible at' routed
  simp only [LabelFor, ite_true] at label
  obtain ⟨b, read, rfl⟩ := label
  unfold Start.entryOf at at'
  simp only [scalar.TransitionState.has_label, net, is, lift, bind_ok, flow_read, at'] at read
  cases plb : f.plb with
  | some row =>
    rw [plb] at read
    cases same read
    have assigned := copy rfl prior live ack.label rfl
    simp only [drawnFor, has, Option.bind_some] at assigned
    left
    rw [decoded, assigned, after]
    exact (steers.charted rfl plan is).labelled (List.mem_of_getElem? at') routed _ _ plb _
  | none =>
    rw [plb] at read
    cases same read
    have absent : drawnFor y ack.packet.id = none := by
      by_contra now
      rcases paths.noted prior _ now with old | ⟨⟨_, used⟩, _⟩
      · exact ((before.noted steers.choosing _ old).resolve_right id) bare
      · exact used rfl
    simp only [drawnFor, has, Option.bind_some] at absent
    exact .inr ⟨by
      simp only [ordinaryReply, reply.fields.2, eligible, is, Option.any_some, at', plb]
      rfl, by rw [decoded, absent]⟩

end DispatchProof.HostArm
