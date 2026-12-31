import Proof.Plb.Admit
import Proof.Dispatch.Completion
import Proof.Hpcc.Arith

/-! # What the validator says about a row of PLB

`PlbProof.labelled_row_valid` gives the ranges of the parameters and of the counters. `labelled` adds what `validate::spray::labelled_row` compares with the
sender of the flow: the keys of both labels, the hosts, and the room of the counters until the end of the flow. -/

namespace DispatchProof.Accept.PlbRows

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Completion

/-- The packets of the sender that PLB can still count. -/
def remaining (sender : image.SwiftGenerator) : ℕ := (sender.total_bytes.val - sender.snd_una.val - 1) / sender.mtu_bytes.val

/-- The common packet and window limits passed to `labelled_row`. -/
structure Limits (seed : U64) (fabric : spray.SprayFabric) (flow : spray.SprayFlowState) (row : plb.PlbFlow) (bytes mtu windowMax choice : U64) : Prop where
  config : (PlbProof.configOf row.config).valid = true
  slots : flow.src_slot.val < fabric.host_switch.length ∧ flow.dst_slot.val < fabric.host_switch.length
  forward : spray.flow_key seed choice spray.DIR_FORWARD row.src_host row.dst_host = ok flow.flow_key
  back : plb.feedback_key seed choice row.src_host row.dst_host = ok row.feedback_key
  window : row.state.acked.val < windowMax.val
  /-- An acknowledgment adds one to `moves` at most, also the last one. -/
  room : row.state.moves.val + row.state.acked.val + (bytes.val - 1) / mtu.val + 1 < 2 ^ 64

def swiftBounds (sender : image.SwiftGenerator) : U64 × U64 × U64 :=
  (core.num.U64.saturating_sub sender.total_bytes sender.snd_una, sender.mtu_bytes, sender.max_cwnd_packets)

abbrev Row (seed : U64) (fabric : spray.SprayFabric) (flow : spray.SprayFlowState) (row : plb.PlbFlow)
    (sender : image.SwiftGenerator) (choice : U64) :=
  Limits seed fabric flow row (swiftBounds sender).1 sender.mtu_bytes sender.max_cwnd_packets choice

private theorem wide {ty : UScalarTy} (x : UScalar ty) (h : ty.numBits ≤ 128) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (x.hBounds.trans_le (Nat.pow_le_pow_right (by decide) h))

private theorem plus {ty : UScalarTy} {x y z : UScalar ty} (run : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [run] at this
  exact this.2.1

theorem limits {seed choice : U64} {fabric : spray.SprayFabric} {flow : spray.SprayFlowState} {row : plb.PlbFlow} {bytes mtu windowMax : U64}
    (run : validate.spray.labelled_row seed fabric flow row (bytes, mtu, windowMax) choice = ok true) :
    Limits seed fabric flow row bytes mtu windowMax choice := by
  unfold validate.spray.labelled_row at run
  simp only [lift, bind_ok] at run
  obtain ⟨left, div, run⟩ := bound run
  obtain ⟨answer, accept, run⟩ := bound run
  obtain ⟨key, forward, run⟩ := bound run
  obtain ⟨good, test, run⟩ := bound run
  cases answer with
  | Err e => simp only [core.result.Result.is_ok] at test; cases same test; simp at run
  | Ok _ =>
  simp only [core.result.Result.is_ok] at test
  cases same test
  simp only [↓reduceIte] at run
  split at run
  swap
  · simp at run
  rename_i first
  obtain ⟨second, back, run⟩ := bound run
  split at run
  swap
  · simp at run
  rename_i answer
  split at run
  swap
  · simp at run
  rename_i window
  obtain ⟨a, one, run⟩ := bound run
  obtain ⟨b, two, run⟩ := bound run
  have most := same run
  simp only [decide_eq_true_eq, UScalar.lt_equiv] at most window
  have av := plus one
  have bv := plus two
  simp only [wide _ (by decide : UScalarTy.U64.numBits ≤ 128), wide _ (by decide : UScalarTy.U32.numBits ≤ 128)] at av bv most
  have room := PlbProof.u64_lt core.num.U64.MAX
  have small : (UScalar.cast .U64 row.state.acked).val = row.state.acked.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (row.state.acked.hBounds.trans (by decide))
  have rest : left.val = (bytes.val - 1) / mtu.val := by
    have sv := HpccProof.u64_saturating_sub_val bytes 1#u64
    have one : (1#u64).val = 1 := rfl
    have some' : mtu.val ≠ 0 := fun zero => by
      have : mtu = 0#u64 := UScalar.eq_of_val_eq zero
      rw [this] at div
      simp [HDiv.hDiv, UScalar.div] at div
    obtain ⟨z, div', zv⟩ := UScalar.div_spec (core.num.U64.saturating_sub bytes 1#u64) (y := mtu) some'
    cases same (div.symm.trans div')
    rw [zv, sv, one]
  have config : (PlbProof.configOf row.config).valid = true := by
    cases ok' : (PlbProof.configOf row.config).valid with
    | true => rfl
    | false => unfold plb.accept at accept; rw [PlbProof.config_valid_refines, ok'] at accept; simp at accept
  refine ⟨config, ?_, first ▸ forward, answer ▸ back, by rw [small] at window; exact window, by omega⟩
  by_contra out
  rw [PlbProof.accept_outside row.config fabric _ _ config (by
    have a : (UScalar.cast .Usize flow.src_slot).val = flow.src_slot.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have b : (UScalar.cast .Usize flow.dst_slot).val = flow.dst_slot.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [a, b]; omega)] at accept
  simp at accept

theorem labelled {seed choice : U64} {fabric : spray.SprayFabric} {flow : spray.SprayFlowState}
    {row : plb.PlbFlow} {sender : image.SwiftGenerator}
    (run : validate.spray.labelled_row seed fabric flow row (swiftBounds sender) choice = ok true) :
    Row seed fabric flow row sender choice := limits run

theorem Row.room {seed choice : U64} {fabric : spray.SprayFabric} {flow : spray.SprayFlowState}
    {row : plb.PlbFlow} {sender : image.SwiftGenerator} (checked : Row seed fabric flow row sender choice) :
    row.state.moves.val + row.state.acked.val + remaining sender + 1 < 2 ^ 64 := by
  simpa [remaining, swiftBounds, HpccProof.u64_saturating_sub_val] using Limits.room checked

end DispatchProof.Accept.PlbRows
