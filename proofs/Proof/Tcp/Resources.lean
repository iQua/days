import Proof.Tcp.Enqueue
import Proof.Pfc.ValidatedPayload

/-! Reuse the executor's checked host reservations. The generator
counter includes the scheduled packet. That packet's payload ID was
already allocated, so it is excluded from future cursor demand. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std Result RustTime Host

set_option maxHeartbeats 800000

theorem timer_emissions (s : Sender) (e : Emit) (stop : U64) (triggers : ℕ) :
    Admit.installations s e stop triggers ≤ attemptLimit s e triggers := by
  unfold Admit.installations TcpStream.installBound TcpStream.installs attemptLimit TcpStream.attemptBound
  split
  · rename_i enabled
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at enabled
    simp [enabled.1.1,enabled.1.2.not_ge]
    omega
  · exact Nat.zero_le _

theorem cursor_space {node : Node} {nodes next consumed allocations cursor : U64}
    {owned : Slice (U64 × event.PayloadId)}
    (run : validate.pfc.reserve.payload node nodes next consumed allocations owned = ok (.Ok ()))
    {used batch : ℕ} (position : cursor.val = next.val + used)
    (room : used + batch ≤ allocations.val) :
    Space node nodes cursor batch ∧
      ∀ i, i < batch → ∀ p ∈ owned.val, p.1.val ≠ cursor.val + i := by
  have slots := (PfcControl.Validated.payload_valid run).2
  have endpoint : cursor.val + batch ≤ word := by
    cases batch with
    | zero => exact fits cursor
    | succ b =>
      have en := (slots (used+b) (by omega)).1
      unfold word TcpStream.word
      omega
  refine ⟨⟨endpoint,fun i hi => ?_⟩,fun i hi => ?_⟩
  · have cap := (slots (used+i) (by omega)).2.1
    rw [TcpHost.payload,position,Nat.add_assoc,Nat.mul_comm,Nat.add_comm]
    unfold word TcpStream.word
    omega
  · rw [position,Nat.add_assoc]
    exact (slots (used+i) (by omega)).2.2

theorem emitted_space {node : Node} {nodes next consumed allocations : U64}
    {owned : Slice (U64 × event.PayloadId)}
    (run : validate.pfc.reserve.payload node nodes next consumed allocations owned = ok (.Ok ()))
    {prior scheduled limit : ℕ} (booked : prior + scheduled ≤ consumed.val)
    (future : limit - scheduled ≤ allocations.val) :
    prior + limit ≤ word := by
  have valid := PfcControl.Validated.payload_valid run
  have reserved := valid.1
  by_cases tail : scheduled < limit
  · have space := (valid.2 (limit - scheduled - 1) (by omega)).1
    unfold word TcpStream.word
    omega
  · have := fits next
    omega

theorem origin_space {node : image.NodeDescriptor} {nodes next controls seq : U64}
    {maximum : Option U64} {owned : Slice U64} {transmissions emissions : U128}
    (run : validate.pfc.reserve.origin node nodes next maximum owned (transmissions,emissions)
      controls = ok (.Ok ())) {used count : ℕ} (position : seq.val = next.val + used)
    (inside : used + count ≤ 3 * transmissions.val + emissions.val + controls.val) :
    seq.val + count ≤ U64.max := by
  cases count with
  | zero => rw [Nat.add_zero,U64.max_eq]; exact fits seq
  | succ n =>
    have cap := ((PfcControl.Validated.origin_valid run).2.2 (used+n) (by omega)).1
    rw [U64.max_eq]
    omega

end TcpProof.Runtime
