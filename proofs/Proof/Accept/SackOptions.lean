import Proof.Accept.SackGather

/-! # Each live reply row belongs to an acknowledgment of the image

`settle` removes a row for each TCP SACK or Falcon extended ACK. It refuses a SACK row
with a zero byte count, so a bitmap from a Falcon host has an extended ACK. -/

namespace DispatchProof.Accept.Options

open Aeneas Aeneas.Std Result RustTime Completion SwitchArm
open DispatchProof.Start (optioned)
open DispatchProof.Route (next_step)

private theorem whole {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref, Slice.from_val]

private def Belongs (bitmap : Bool) (kind : image.PacketKind) : Prop :=
  if bitmap then ∃ h, kind = .FalconExtendedAck h else optioned kind = true

private theorem settle_run {A X D : Type} {extended : core.ops.function.Fn X (image.PacketDescriptor × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)} {x : X}
    {ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)}
    {data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)} {a : A} {d : D}
    {packets : Slice image.PacketDescriptor} {bit : Bool} (left : ℕ) : ∀ {live : Live} {i : Usize}, packets.val.length - i.val = left →
    validate.sack.settle_loop ack extended data packets live a x d i = ok (.Ok ()) → ∀ j, Present live j bit → ∃ q ∈ packets.val, q.id.val = j ∧ Belongs bit q.kind := by
  induction left with
  | zero =>
    intro live i gap run j has
    rw [validate.sack.settle_loop] at run
    have stop : ¬ i < packets.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    obtain ⟨b, empty, run⟩ := bound run
    have empty := same empty
    cases b with
    | false => simp at run
    | true =>
      obtain ⟨e, hit, _⟩ := has
      rw [List.isEmpty_iff.mp empty] at hit
      simp at hit
  | succ left ih =>
    intro live i gap run j has
    rw [validate.sack.settle_loop] at run
    have here : i < packets.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨q, read, run⟩ := bound run
    have onward {live : Live} (run : (do let k ← i + 1#usize; validate.sack.settle_loop ack extended data packets live a x d k) = ok (.Ok ())) (has : Present live j bit) :
        ∃ q ∈ packets.val, q.id.val = j ∧ Belongs bit q.kind := by
      obtain ⟨k, add, run⟩ := bound run
      have := next_step add
      exact ih (by omega) run j has
    cases kind : q.kind with
    | TcpSackAck header =>
      rw [kind] at run
      simp only at run
      obtain ⟨⟨row, live1⟩, take, run⟩ := bound run
      obtain ⟨r, checked, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        -- After `ack` the loop refuses a bitmap.
        have onward (run : (do let k ← i + 1#usize; validate.sack.settle_loop ack extended data packets live1 a x d k) = ok (.Ok ())) (has : Present live1 j bit) := onward run has
        rcases removed take has with ⟨rfl, owner, value, rfl, bitmap⟩ | has
        · have mem := List.mem_of_getElem? (Route.slice_at read)
          cases bit with
          | false => exact ⟨q, mem, rfl, by rw [kind]; rfl⟩
          | true =>
            simp [bitmap rfl] at run
        · cases row with
          | none => exact onward run has
          | some row =>
            obtain ⟨b, _, run⟩ := bound run
            cases b with
            | true => simp at run
            | false => exact onward run has
    | FalconExtendedAck header =>
      rw [kind] at run
      simp only at run
      obtain ⟨⟨row, live1⟩, take, run⟩ := bound run
      obtain ⟨r, _, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        rcases removed take has with ⟨rfl, _⟩ | has
        · exact ⟨q, List.mem_of_getElem? (Route.slice_at read), rfl, by cases bit <;> simp [Belongs, kind, optioned]⟩
        · exact onward run has
    | TcpData header =>
      rw [kind] at run
      simp only at run
      obtain ⟨r, _, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        exact onward run has
    | _ => rw [kind] at run; exact onward run has

/-- The returns of both checks of the live options. -/
structure Checked {A D : Type} (ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str))
    (data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)) (im : RustTime.image.SimulationImage) (a : A) (d : D) : Prop where
  run : ∃ (X : Type) (extended : core.ops.function.Fn X (image.PacketDescriptor × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)) (x : X),
    ∃ ports ports' live live', validate.sack.gather im.nodes.deref im.host_states.deref im.switch_states.deref ports live = ok (.Ok (), ports', live') ∧
    validate.sack.settle ack extended data im.initial_packets.deref live' a x d = ok (.Ok ())

/-- The bitmap iterator visited keys in increasing order at every host. -/
theorem bitmap_order {A D : Type} {ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)}
    {data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)} {im : RustTime.image.SimulationImage} {a : A} {d : D}
    (checked : Checked ack data im a d)
    (hosted : ∀ k s, im.host_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Host ∧ (UScalar.cast .Usize n.state_slot).val = k) :
    ∀ s ∈ im.host_states.val, (HostArm.bitmapsOf s.swift_receivers).entries.Pairwise (·.1.val < ·.1.val) := by
  obtain ⟨_, _, _, _, _, _, _, gather, _⟩ := checked.run
  have all := (gather_run _ rfl gather).2
  simp only [whole] at all
  intro s mem
  obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨n, inside, kind, slot⟩ := hosted k s at'
  obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
  have c := all i (Nat.zero_le _) n place
  unfold Covered at c
  rw [kind] at c
  simp only [whole] at c
  exact (c s (slot ▸ at')).2.2.1

/-- **Each table of SACK blocks lists its replies in ascending order of the packet**, at the hosts and at the switches. -/
theorem option_order {A D : Type} {ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)}
    {data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)} {im : RustTime.image.SimulationImage} {a : A} {d : D}
    (checked : Checked ack data im a d)
    (hosted : ∀ k s, im.host_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Host ∧ (UScalar.cast .Usize n.state_slot).val = k)
    (switched : ∀ k s, im.switch_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ (UScalar.cast .Usize n.state_slot).val = k) :
    (∀ s ∈ im.host_states.val, (HostArm.optionsOf s.tcp_receivers).entries.Pairwise (·.1.val < ·.1.val)) ∧
      ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, (SwitchArm.optionsOf u.pfc).entries.Pairwise (·.1.val < ·.1.val) := by
  obtain ⟨_, _, _, _, _, _, _, gather, _⟩ := checked.run
  have all := (gather_run _ rfl gather).2
  simp only [whole] at all
  constructor
  · intro s mem
    obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, inside, kind, slot⟩ := hosted k s at'
    obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
    have c := all i (Nat.zero_le _) n place
    unfold Covered at c
    rw [kind] at c
    simp only [whole] at c
    exact (c s (slot ▸ at')).2.2.2
  · intro s mem u mu
    obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, inside, kind, slot⟩ := switched k s at'
    obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
    have c := all i (Nat.zero_le _) n place
    unfold Covered at c
    rw [kind] at c
    simp only [whole] at c
    exact (c s (slot ▸ at') u mu).2.2

/-- **Each live option belongs to a SACK acknowledgment or an extended ACK of the image.** `hosted` and `switched` say that each state has an LP. -/
theorem all_known {A D : Type} {ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)}
    {data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)} {im : RustTime.image.SimulationImage} {a : A} {d : D}
    (checked : Checked ack data im a d)
    (hosted : ∀ k s, im.host_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Host ∧ (UScalar.cast .Usize n.state_slot).val = k)
    (switched : ∀ k s, im.switch_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ (UScalar.cast .Usize n.state_slot).val = k) :
    (∀ s ∈ im.host_states.val, ∀ p, replyIn (HostArm.optionsOf s.tcp_receivers) p ≠ none → ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true) ∧
    (∀ s ∈ im.host_states.val, ∀ p, replyIn (HostArm.bitmapsOf s.swift_receivers) p ≠ none →
      ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ ∃ h, q.kind = .FalconExtendedAck h) ∧
    ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, ∀ p, replyIn (SwitchArm.optionsOf u.pfc) p ≠ none → ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true := by
  obtain ⟨_, _, _, _, _, _, live', gather, settle⟩ := checked.run
  have all := (gather_run _ rfl gather).2
  have ends (b : Bool) := settle_run (bit := b) (packets := im.initial_packets.deref)
    _ rfl settle
  simp only [whole] at ends
  simp only [whole] at all
  have row {t : ReplyTable} {p : ℕ} (some' : replyIn t p ≠ none) : Has t p := has_iff.mpr fun no => some' (by simp [replyIn, no])
  refine ⟨?_, ?_, ?_⟩
  · intro s mem p some'
    obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, inside, kind, slot⟩ := hosted k s at'
    obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
    have c := all i (Nat.zero_le _) n place
    unfold Covered at c
    rw [kind] at c
    simp only [whole] at c
    exact ends false p ((c s (slot ▸ at')).1 p (row some'))
  · intro s mem p some'
    obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, inside, kind, slot⟩ := hosted k s at'
    obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
    have c := all i (Nat.zero_le _) n place
    unfold Covered at c
    rw [kind] at c
    simp only [whole] at c
    exact ends true p ((c s (slot ▸ at')).2.1 p (row some'))
  · intro s mem u mu p some'
    obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨n, inside, kind, slot⟩ := switched k s at'
    obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
    have c := all i (Nat.zero_le _) n place
    unfold Covered at c
    rw [kind] at c
    simp only [whole] at c
    exact ends false p ((c s (slot ▸ at') u mu).2.1 p (row some'))

/-- **Each live option belongs to a packet with a reply row of the image.** `hosted` and `switched` say that each state has an LP. -/
theorem known {A D : Type} {ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)}
    {data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)} {im : RustTime.image.SimulationImage} {a : A} {d : D}
    (checked : Checked ack data im a d)
    (hosted : ∀ k s, im.host_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Host ∧ (UScalar.cast .Usize n.state_slot).val = k)
    (switched : ∀ k s, im.switch_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ (UScalar.cast .Usize n.state_slot).val = k) :
    (∀ s ∈ im.host_states.val, ∀ p, replyIn (HostArm.optionsOf s.tcp_receivers) p ≠ none → ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true) ∧
    ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, ∀ p, replyIn (SwitchArm.optionsOf u.pfc) p ≠ none → ∃ q ∈ im.initial_packets.val, q.id.val = p ∧ optioned q.kind = true := by
  have all := all_known checked hosted switched
  exact ⟨all.1, all.2.2⟩

/-- **No port with SACK mixes trimming with PFC or telemetry.** -/
theorem compatible {A D : Type} {ack : core.ops.function.Fn A (image.PacketDescriptor × image.TcpSackAckHeader × Option (event.NodeId × image.SackReply)) (core.result.Result Unit Str)}
    {data : core.ops.function.Fn D (image.PacketDescriptor × image.TcpDataHeader) (core.result.Result Unit Str)} {im : RustTime.image.SimulationImage} {a : A} {d : D}
    (checked : Checked ack data im a d)
    (switched : ∀ k s, im.switch_states.val[k]? = some s → ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ (UScalar.cast .Usize n.state_slot).val = k) :
    ∀ s ∈ im.switch_states.val, ∀ u ∈ s.queues.val, Compatible u.pfc := by
  obtain ⟨_, _, _, _, _, _, live', gather, _⟩ := checked.run
  have all := (gather_run _ rfl gather).2
  simp only [whole] at all
  intro s mem u mu
  obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨n, inside, kind, slot⟩ := switched k s at'
  obtain ⟨i, place⟩ := List.mem_iff_getElem?.mp inside
  have c := all i (Nat.zero_le _) n place
  unfold Covered at c
  rw [kind] at c
  simp only [whole] at c
  exact (c s (slot ▸ at') u mu).1

end DispatchProof.Accept.Options
