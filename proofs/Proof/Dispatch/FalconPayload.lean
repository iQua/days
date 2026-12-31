import Proof.Dispatch.FalconFrame
import Proof.Dispatch.FalconLoss

/-! # The size of a Falcon transmission

The sender uses a packet ordinal multiplied by the MTU. A successful
service at phase two implies that the result is nonempty. This gives
the lower bound checked by the validator, also for a retransmission and
without a history of the retransmission ring. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof Sizes

variable {g : image.FlowGeneratorState} {h : image.FalconHandle} {s s' : falcon.FalconSender}
  {now : U64} {sent : falcon.FalconFrame}

private theorem bytes_lower {mtu total psn start bytes : U64}
    (at' : psn * mtu = ok start) (run : swift.packet_size mtu total start = ok bytes)
    (positive : 0 < bytes.val) : Sizes.least total.val mtu.val ≤ bytes.val := by
  have product := UScalar.mul_equiv psn mtu
  rw [show UScalar.mul psn mtu = ok start from at'] at product
  simp only [Result.match.ok] at product
  have edge : Edge mtu.val total.val start.val := .inr (product.2.1 ▸ Nat.mul_mod_left _ _)
  have size := swift_size run
  exact edge.least (by omega) size

theorem frame_bytes (run : falcon.on_frame s now = ok (.Ok sent, s')) :
    streamOf s'.control = streamOf s.control ∧
    (0 < sent.bytes.val → Sizes.least s.control.total_bytes.val s.control.mtu_bytes.val ≤ sent.bytes.val) := by
  have all : Holds (falcon.on_frame s now) fun res =>
      ∀ f, res.1 = .Ok f → streamOf res.2.control = streamOf s.control ∧
        (0 < f.bytes.val → Sizes.least s.control.total_bytes.val s.control.mtu_bytes.val ≤ f.bytes.val) := by
    unfold falcon.on_frame
    unwind
    all_goals intro f eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact ⟨rfl, bytes_lower ‹_ * s.control.mtu_bytes = ok _› ‹_›⟩)
  exact all _ run _ rfl

def SameStream (h : image.FalconHandle) (s : falcon.FalconSender) : Prop :=
  streamOf s.control = (h.mtu_bytes, h.total_bytes)

theorem falcon_data_made (kind : g.kind = .Falcon h) (same : SameStream h s)
    (run : falcon.on_frame s now = ok (.Ok sent, s')) (p : event.PayloadId) (positive : 0 < sent.bytes.val) :
    Edges.Made (fixedOf g).2 ⟨p, g.flow, sent.bytes, false, .FalconData sent.header⟩ := by
  obtain ⟨mtu, total⟩ := Prod.mk.inj same
  simp only [fixedOf, kind]
  refine ⟨rfl, ?_, by simp [edgeOf], (fun _ _ eq => nomatch eq), nofun, by simp [edgeOf], rfl⟩
  change Sizes.least h.total_bytes.val h.mtu_bytes.val ≤ sent.bytes.val
  rw [← mtu, ← total]
  exact (frame_bytes run).2 positive

theorem Placement.falcon {net : image.SimulationImage} {host : image.HostState} {a : Raw}
    {place : Usize} {class' : U8} {before out : Children} {link : image.LinkDescriptor}
    {count : U64} {token : event.PayloadId} {o : Shipment} {port : Option image.HostPfcState} {cursor : U64}
    (P : Placement net host a.target a place class' before out link g count token o port cursor)
    (waits : scalar.card.waits g = ok true) (kind : g.kind = .Falcon h)
    (order : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (found : FalconProof.senderAt host.swift_receivers g.flow = some s) (same : SameStream h s) :
    Submitted net host a class' link g count o := by
  obtain ⟨full, rows, rows', run⟩ := P.builds
  have frame := frame_endpoint (o := o) kind order run
  have advanced := frame.advanced kind waits
  obtain ⟨_, s', sent, _, _, put, call, packet, _⟩ := frame.emits
  cases found.symm.trans put.changed.1
  have flow : o.packet.flow = g.flow := by rw [packet]
  have plain : o.packet.ecn_marked = false := by rw [packet]
  refine ⟨frame.privateCall, advanced.fixed, frame.numbered, flow, by rw [packet]; rfl, ?_,
    PutTx.receivers (old := erase host) put.private_part.2.2, frame.kept.1, ?_, fun _ _ => frame.separate,
    fun other => (other h kind).elim⟩
  · intro pos
    refine ⟨advanced, flow, plain, frame.numbered.1, frame.numbered.2, ?_⟩
    change Edges.Made (fixedOf g).2 o.packet
    rw [packet] at pos ⊢
    exact falcon_data_made kind same call _ pos
  · simp only [Shipment.visible, erase, swift_withoutBitmaps, frame.kept.2.2]

end DispatchProof.HostArm
