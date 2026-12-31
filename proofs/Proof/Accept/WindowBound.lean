import Proof.Accept.WindowStorage
import Proof.Accept.FalconStart
import Proof.Dispatch.FalconCapacity
import Proof.Dispatch.FalconPayload

/-! # The bound on the interval of sequence numbers at the cut

The new sender built by the validator supplies the physical window
size, even if the saved controller has already reacted to replies.
`sender_shape` checks its current fabric window against the same
maximum. The NIC window can restrict the choice further. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (flowOf receiversOf fixedOf)
open FalconProof (senderAt receiverAt)

variable {im : Image} {s : image.HostState} {g : image.FlowGeneratorState}
  {h : image.FalconHandle} {f : image.FlowDescriptor} {tx : falcon.FalconSender}
  {rx : falcon.FalconReceiver} {id : event.FlowId}

namespace FalconEnds

open Protocols FalconProof
open OnSpec.Falcon (configOf start_valid)
open CardProof (ran)
variable {new : falcon.FalconSender} {stop : U64} {hops : U32} {waits : Bool}

theorem allocated (made : falcon.new_sender tx.control tx.config = ok new)
    (config : TxConfig (configOf tx.control tx.config none)) :
    new.packets.val ≤ 2 ^ 32 ∧ ∃ k, Holds new.window k 0 [] ∧
      min new.packets.val (min tx.control.max_cwnd_packets.val tx.config.tx_window.val) ≤ 2 ^ k := by
  unfold falcon.new_sender at made
  obtain ⟨n, total, made⟩ := ran made
  obtain ⟨n', calc', size⟩ := SelectiveProof.total_packets_refines tx.control.mtu_bytes tx.control.total_bytes config.mtu
  cases same (total.symm.trans calc')
  have packets : n.val ≤ 2 ^ 32 := by
    exact (size.trans (packets_same config.mtu)).le.trans config.packets.le
  simp only [lift, bind_ok] at made
  obtain ⟨r, room, made⟩ := ran made
  obtain ⟨p, smallest, made⟩ := ran made
  obtain ⟨win, build, made⟩ := ran made
  have cast : (UScalar.cast .U64 tx.config.tx_window).val = tx.config.tx_window.val := by simp
  have m : r.val = min tx.control.max_cwnd_packets.val tx.config.tx_window.val := by
    split at room <;> cases same room <;> scalar_tac
  have eq : p.val = min n.val r.val := by
    split at smallest <;> cases same smallest <;> scalar_tac
  have cap : tx.config.tx_window.val ≤ 1024 := config.txWindow.2
  obtain ⟨v, result, k, empty, fits⟩ := success (new_window_spec p (by omega))
  cases same (build.symm.trans result)
  cases same made
  rw [eq, m] at fits
  exact ⟨packets, k, empty, fits⟩

theorem stream (check : validate.falcon.sender_shape g h tx new = ok true) :
    HostArm.SameStream h tx ∧ tx.packets = new.packets ∧ tx.window.next.val ≤ tx.packets.val ∧
    tx.control.fcwnd_q16.val ≤ tx.control.max_cwnd_packets.val * SwiftSpec.Q16 := by
  unfold validate.falcon.sender_shape at check
  split at check
  case isFalse => cases same check
  rename_i mtu
  split at check
  case isFalse => cases same check
  rename_i total
  obtain ⟨b, _, check⟩ := ran check
  cases b with
  | false => cases same check
  | true =>
  obtain ⟨b, _, check⟩ := ran check
  cases b with
  | false => cases same check
  | true =>
  simp only [↓reduceIte] at check
  split at check
  case isFalse => cases same check
  rename_i packets
  split at check
  case isFalse => cases same check
  rename_i next
  obtain ⟨n, mul, check⟩ := ran check
  have product := UScalar.mul_equiv tx.control.max_cwnd_packets swift.SWIFT_Q16
  rw [show UScalar.mul _ _ = ok n from mul] at product
  have size : n.val = tx.control.max_cwnd_packets.val * SwiftSpec.Q16 := by
    simpa [swift.SWIFT_Q16, SwiftSpec.Q16] using product.2.1
  exact ⟨by rw [HostArm.SameStream, mtu, total], packets, next, size ▸ (show tx.control.fcwnd_q16.val ≤ n.val from of_decide_eq_true (same check))⟩

theorem bounded (start : validate.falcon.start (stop, hops, waits) g h tx rx = ok (.Ok new))
    (shape : validate.falcon.sender_shape g h tx new = ok true) (rows : WindowRows.Checked tx.window new.window) :
    ∃ k, Window.Bounded tx k := by
  obtain ⟨cfg, _⟩ := start_valid (plb := none) start rfl
  obtain ⟨_, _, made, _⟩ := start_ran start
  obtain ⟨_, packets, sent, limit⟩ := stream shape
  obtain ⟨size, k, empty, room⟩ := allocated made cfg
  rw [← packets] at size room
  exact ⟨k, rows.tracks empty (sent.trans size), ⟨cfg.max_pos, cfg.min_le, limit⟩, room, sent, size⟩

end FalconEnds

end DispatchProof.Accept
