import Proof.Dispatch.Counters
import Proof.Dispatch.Sizes
import Proof.Roce.Peer
import Proof.Selective.Bits
import Proof.Tcp.Admission

/-! # The packets of an image end at packet boundaries

The validator checks each RoCE and HPCC packet of the image against the sender of
its flow: data starts at a packet boundary and has the size of the packet there, and
a reply names a boundary. The header of a cut packet starts at a boundary too. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime HostArm

/-- **The validator's check of each packet of a queue pair returned without a refusal.** `f`
    reads the frontier and the reply size of the flow's receiver. A sender with a selective
    record has a check of its own. -/
def Fit (im : Image) : Prop :=
  ∀ q ∈ im.initial_packets.val, ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, g.flow = q.flow →
    match q.kind with
    | .RoceData _ | .RoceAck _ | .RoceNack _ =>
        (∃ (T : Type) (f : core.ops.function.FnOnce T Unit (Option (U64 × U64))) (arg : T) (peer : Option (U64 × U64)),
          f.call_once arg () = ok peer ∧ validate.qp.packet f q g arg = ok (.Ok ())) ∨
        ∃ record receiver trim first ack, validate.selective.packet q g record receiver trim first ack = ok (.Ok ())
    | .RoceTrimmed _ => ∃ record receiver trim first ack, validate.selective.packet q g record receiver trim first ack = ok (.Ok ())
    | .HpccData _ | .HpccAck _ | .HpccNack _ => ∃ h, g.kind = .Hpcc h ∧
        ∃ (T : Type) (f : core.ops.function.FnOnce T Unit (Option (U64 × U64))) (arg : T),
          validate.hpcc.packet f q h arg = ok (.Ok ())
    | _ => True

/-- A packet that starts at a boundary and is as long as the packet there ends at one. -/
theorem next_edge {size total psn n : Nat} (start : Edge size total psn) (length : n = min size (total - psn))
    (within : psn ≤ total) : Edge size total (psn + n) := by
  by_cases last : total - psn ≤ size
  · exact .inl (by omega)
  · rcases start with rfl | grid
    · omega
    · refine .inr ?_
      rw [show psn + n = psn + size by omega, Nat.add_mod_right]
      exact grid

theorem aligned_edge {mtu total psn : Nat} (run : RoceSpec.aligned mtu total psn = true) : Edge mtu total psn ∧ psn ≤ total := by
  simp only [RoceSpec.aligned, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at run
  unfold Edge
  omega

/-- The HPCC data packet starts at a boundary and carries the bytes to the next one. -/
theorem hpcc_fits {T : Type} {f : core.ops.function.FnOnce T Unit (Option (U64 × U64))} {q : Packet}
    {h : hpcc.HpccGenerator} {arg : T} (mine : match q.kind with | .HpccData _ | .HpccAck _ | .HpccNack _ => True | _ => False)
    (run : validate.hpcc.packet f q h arg = ok (.Ok ())) {n : Nat}
    (ends : SwitchArm.edgeOf q = some n) : Edge h.pacer.mtu_bytes.val h.pacer.total_bytes.val n := by
  unfold validate.hpcc.packet at run
  unfold SwitchArm.edgeOf at ends
  have reply {ack : U64} {m : Result (core.result.Result Unit validate.hpcc.PacketRefusal)}
      (run : (do let b ← validate.roce_boundary ack h.pacer.mtu_bytes h.pacer.total_bytes
                 if b then m else ok (core.result.Result.Err validate.hpcc.PacketRefusal.Reply)) = ok (.Ok ())) :
      Edge h.pacer.mtu_bytes.val h.pacer.total_bytes.val ack.val := by
    obtain ⟨b, edge, run⟩ := bound run
    cases b with
    | true => exact roce_edge edge
    | false => exact nomatch same run
  cases kind : q.kind <;> simp only [kind, reduceCtorEq, Option.some.injEq] at ends run mine
  case HpccData d =>
    subst ends
    simp only [lift, bind_ok] at run
    obtain ⟨_, run⟩ := passed run
    obtain ⟨more, run⟩ := passed run
    obtain ⟨b, grid, run⟩ := bound run
    cases b with
    | false => exact nomatch same run
    | true =>
      obtain ⟨n, size, run⟩ := bound run
      obtain ⟨equal, _⟩ := passed run
      have within : ¬ h.pacer.total_bytes.val ≤ d.psn.val := more
      have length : d.payload_bytes.val = n.val := by
        simpa using equal
      refine next_edge (.inr ?_) (length.trans (Sizes.hpcc_payload size)) (by omega)
      simpa [core.num.U64.is_multiple_of, UScalar.is_multiple_of] using grid
  all_goals
    subst ends
    obtain ⟨o, _, run⟩ := bound run
    cases o with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | some p =>
      simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
      exact reply run

/-- Data of a selective sender, or the header of such data. Its sender takes no other reply that names a boundary. -/
theorem selective_fits {q : Packet} {g : image.FlowGeneratorState} {record : roce_selective.RoceSelectiveSenderState}
    {receiver : roce_selective.RoceSelectiveReceiverState} {trim : Option trim.TrimConfig}
    {first : U64} {ack : Option (U64 × Bool)}
    (mine : match q.kind with | .RoceData _ | .RoceAck _ | .RoceNack _ | .RoceTrimmed _ => True | _ => False)
    (run : validate.selective.packet q g record receiver trim first ack = ok (.Ok ())) {n : Nat} (ends : SwitchArm.edgeOf q = some n) :
    ∃ r, g.kind = .Roce r ∧ Edge r.pacer.mtu_bytes.val r.pacer.total_bytes.val n := by
  unfold validate.selective.packet at run
  unfold SwitchArm.edgeOf at ends
  cases sender : g.kind <;> simp only [sender] at run <;> try exact nomatch same run
  rename_i r
  refine ⟨r, rfl, ?_⟩
  obtain ⟨controlled, _, run⟩ := bound run
  cases kind : q.kind <;> simp only [kind, reduceCtorEq, Option.some.injEq] at ends run mine <;>
    try exact nomatch same run
  case RoceTrimmed d =>
    subst ends
    cases config : trim with
    | none => rw [config] at run; exact nomatch same run
    | some config' =>
      rw [config] at run
      dsimp only at run
      cases controlled <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
      case' true => split at run <;> [exact nomatch same run; skip]
      all_goals
        split at run
        · exact nomatch same run
        obtain ⟨rest, cut, run⟩ := bound run
        split at run
        · exact nomatch same run
        next zero =>
          refine .inr ?_
          have value := remainder cut
          have zero : rest.val = 0 := by simpa using zero
          rw [← value, zero]
  rename_i d
  subst ends
  cases controlled <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  case' true => split at run <;> [exact nomatch same run; skip]
  all_goals
    rw [SelectiveProof.valid_data_packet_refines, bind_ok] at run
    rcases either run with ⟨good, _⟩ | ⟨_, run⟩
    · simp only [SelectiveSpec.validDataPacket, SelectiveSpec.sizeOfOrd, Bool.and_eq_true, decide_eq_true_eq] at good
      obtain ⟨⟨⟨_, within⟩, start⟩, length⟩ := good
      have length := of_decide_eq_true length
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero start)] at length
      exact next_edge (.inr start) length within.le
    · exact nomatch same run

/-- **What the validator checks of the packets of a TCP flow** (`validate_tcp_sequences`): it reads
    all packets of the flow, in some order. A TCP packet belongs to a TCP sender, and only a
    TCP packet does. -/
def Sequenced (im : Image) : Prop :=
  (∀ q ∈ im.initial_packets.val, ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, g.flow = q.flow →
    match g.kind with
    | .Tcp t => SwitchArm.edgeOf q = none ∨ (∃ h, q.kind = .TcpData h) ∧
        ∃ (P : Type) (next : core.ops.function.FnMut P Unit (Option Packet)) (all : P) (packets : List Packet),
          TcpProof.Bank.Reads next all packets ∧ q ∈ packets ∧
            validate.tcp.sequences next t g.next_emission all = ok (.Ok ())
    | _ => ∀ h, q.kind ≠ .TcpData h) ∧
  ∀ q ∈ im.initial_packets.val, ∀ h, q.kind = .TcpData h →
    ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow

/-- **Each packet of the image ends at a packet boundary of its flow**, and a TCP segment within
    the flow. -/
theorem Fit.edged {im : Image} (fit : Fit im) (sequenced : Sequenced im) {q : Packet}
    (mem : q ∈ im.initial_packets.val) {n : Nat} (ends : SwitchArm.edgeOf q = some n) : Edged im q.flow n := by
  intro s host g sends flow
  have tcp := sequenced.1 q mem s host g sends flow
  refine ⟨fun size total grid' => ?_, fun t sender => ?_⟩
  swap
  · simp only [sender] at tcp
    rcases tcp with none' | ⟨⟨h, kind⟩, P, next, all, packets, reads, inside, run⟩
    · exact nomatch none'.symm.trans ends
    · obtain ⟨r, run', iff⟩ := TcpProof.Admit.sequences t g.next_emission reads
      cases same (run'.symm.trans run)
      have allowed := iff.mp rfl q inside
      simp only [TcpProof.Admit.Allowed, kind, TcpHost.PacketAllowed] at allowed
      simp only [SwitchArm.edgeOf, kind, Option.some.injEq] at ends
      omega
  have check := fit q mem s host g sends flow
  unfold SwitchArm.edgeOf at ends
  have roce (run : ∃ (T : Type) (f : core.ops.function.FnOnce T Unit (Option (U64 × U64)))
      (arg : T) (peer : Option (U64 × U64)), f.call_once arg () = ok peer ∧ validate.qp.packet f q g arg = ok (.Ok ())) :
      ∃ r peer, g.kind = .Roce r ∧ RoceProof.packetOk q g r peer ∧ size = r.pacer.mtu_bytes.val ∧
        total = r.pacer.total_bytes.val := by
    obtain ⟨T, f, arg, peer, read, run⟩ := run
    obtain ⟨r, kind, good⟩ := (RoceProof.packet_refines f q g arg peer read).mp run
    unfold grid at grid'
    simp only [kind, Option.some.injEq, Prod.mk.injEq] at grid'
    exact ⟨r, peer, kind, good, grid'.1.symm, grid'.2.symm⟩
  cases kind : q.kind <;> simp only [kind, reduceCtorEq, Option.some.injEq] at ends check
  case TcpData h =>
    unfold grid at grid'
    cases sender : g.kind <;> simp only [sender, reduceCtorEq] at tcp grid' <;> exact absurd kind (tcp h)
  case RoceData h =>
    rcases check with check | ⟨record, receiver, trim, first, ack, check⟩
    swap
    · obtain ⟨r, sender, edge⟩ := selective_fits (by rw [kind]; trivial) check
        (show SwitchArm.edgeOf q = some n by simp only [SwitchArm.edgeOf, kind, ends])
      unfold grid at grid'
      simp only [sender, Option.some.injEq, Prod.mk.injEq] at grid'
      rw [← grid'.1, ← grid'.2]
      exact edge
    subst ends
    obtain ⟨r, peer, _, good, rfl, rfl⟩ := roce check
    simp only [RoceProof.packetOk, kind, RoceSpec.dataAllowed, RoceProof.senderConfig, Bool.and_eq_true,
      decide_eq_true_eq] at good
    obtain ⟨start, within⟩ := aligned_edge good.1.1
    exact next_edge start (by have := good.2; exact of_decide_eq_true this) within
  case RoceAck h =>
    rcases check with check | ⟨record, receiver, trim, first, ack, check⟩
    swap
    · obtain ⟨r, sender, edge⟩ := selective_fits (by rw [kind]; trivial) check
        (show SwitchArm.edgeOf q = some n by simp only [SwitchArm.edgeOf, kind, ends])
      unfold grid at grid'
      simp only [sender, Option.some.injEq, Prod.mk.injEq] at grid'
      rw [← grid'.1, ← grid'.2]
      exact edge
    subst ends
    obtain ⟨r, peer, _, good, rfl, rfl⟩ := roce check
    simp only [RoceProof.packetOk, kind, RoceSpec.replyAllowed, RoceProof.senderConfig, Bool.and_eq_true] at good
    obtain ⟨_, _, _, _, good⟩ := good
    exact (aligned_edge good.1).1
  case RoceNack h =>
    rcases check with check | ⟨record, receiver, trim, first, ack, check⟩
    swap
    · obtain ⟨r, sender, edge⟩ := selective_fits (by rw [kind]; trivial) check
        (show SwitchArm.edgeOf q = some n by simp only [SwitchArm.edgeOf, kind, ends])
      unfold grid at grid'
      simp only [sender, Option.some.injEq, Prod.mk.injEq] at grid'
      rw [← grid'.1, ← grid'.2]
      exact edge
    subst ends
    obtain ⟨r, peer, _, good, rfl, rfl⟩ := roce check
    simp only [RoceProof.packetOk, kind, RoceSpec.replyAllowed, RoceProof.senderConfig, Bool.and_eq_true] at good
    obtain ⟨_, _, _, _, good⟩ := good
    exact (aligned_edge good.1).1
  case RoceTrimmed h =>
    obtain ⟨record, receiver, trim, first, ack, check⟩ := check
    obtain ⟨r, sender, edge⟩ := selective_fits (by rw [kind]; trivial) check
      (show SwitchArm.edgeOf q = some n by simp only [SwitchArm.edgeOf, kind, ends])
    unfold grid at grid'
    simp only [sender, Option.some.injEq, Prod.mk.injEq] at grid'
    rw [← grid'.1, ← grid'.2]
    exact edge
  case HpccData h | HpccAck h | HpccNack h =>
    obtain ⟨r, sender, T, f, arg, run⟩ := check
    unfold grid at grid'
    simp only [sender, Option.some.injEq, Prod.mk.injEq] at grid'
    rw [← grid'.1, ← grid'.2]
    exact hpcc_fits (by rw [kind]; trivial) run (by simp only [SwitchArm.edgeOf, kind, ends])

end DispatchProof.Start
