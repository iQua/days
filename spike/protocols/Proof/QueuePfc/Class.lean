import Proof.QueuePfc.Access

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image
open RustQueuePfc.device_pfc (flow_class_word)
open LeanGuard.Shared.Witness (Packet)
open LeanGuard.Days.MechanismEventLog.EcmpLog (RunFlow)
open private LeanGuard.Days.LinkReplay.priority from LeanGuard.Days.LinkReplay

def packed (data feedback : BitVec 8) : BitVec 64 :=
  data.setWidth 64 ||| (((feedback ^^^ data).setWidth 64) <<< 8)

theorem class_word_refines (flow : FlowDescriptor) :
    flow_class_word flow = ok ⟨packed flow.priority.bv flow.feedback_priority.bv⟩ := by
  have shift (x : U64) : x <<< 8#i32 = ok (⟨x.bv <<< 8⟩ : U64) := by
    change UScalar.shiftLeft_IScalar x (8#i32) = _
    rw [UScalar.shiftLeft_IScalar, ite_eq_left (show (8#i32).val ≥ 0 by decide),
      UScalar.shiftLeft, ite_eq_left (show (8#i32).toNat < UScalarTy.U64.numBits by decide)]
    rfl
  simp only [flow_class_word, lift, bind_ok, shift]
  rfl

/-- Both host encoders OR the ECN bit into a zero-extended packet code
    (metal.rs:3832 and cuda.rs:4759). These formulas are hand-composed. -/
def kindWord (code : U8) (marked : Bool) : BitVec 64 :=
  code.bv.setWidth 64 ||| (if marked then (1#64 <<< 63) else 0#64)

def alternate (kind : BitVec 64) : Bool :=
  let tag := kind &&& ~~~(1#64 <<< 63)
  tag == 5#64 || tag == 8#64 || tag == 9#64

/-- The packet code, ECN bit and the kernels' kind mask select the
    same byte as the Rust priority function for every packet variant. -/
theorem class_tag_refines (flow : FlowDescriptor) (k : PacketKind) (marked : Bool) :
    ∃ code alt, k.code = ok code ∧ k.is_roce_control = ok alt ∧
      alternate (kindWord code marked) = alt ∧
      flow.packet_priority k = ok (if alt then flow.feedback_priority else flow.priority) := by
  cases k <;> cases marked <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- The arithmetic in metal_kernels.metal:2696–2701 and
    cuda_kernels.cu:2741–2746. This is a formula for the two kernels,
    independent of how the device reads its packet and class words. -/
def decodeClass (word : BitVec 64) (alt : Bool) : BitVec 64 :=
  (if alt then word ^^^ (word >>> 8) else word) &&& 255#64

/-- The extra high bits are the optional host queue-pair position
    added at device_pfc.rs:464. All 64-bit positions are allowed. -/
theorem decode_class_refines (data feedback : BitVec 8) (pos : BitVec 64) (alt : Bool) :
    decodeClass (packed data feedback ||| (pos <<< 16)) alt =
      (if alt then feedback else data).setWidth 64 := by
  have low (word : BitVec 64) : word &&& 255#64 = (word.setWidth 8).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [show 255#64 = (BitVec.allOnes 8).setWidth 64 from rfl]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
      hj, decide_true, Bool.true_and, Bool.and_comm]
  unfold decodeClass
  rw [low]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have b : j < 16 := by omega
  have c : j < 64 := by omega
  have d : 8 + j < 16 := by omega
  have e : 8 + j < 64 := by omega
  have f : ¬ 8 + j < 8 := by omega
  cases alt <;> simp only [Bool.false_eq_true, ite_false, ite_true, packed,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_of_ge data (8 + j) (by omega),
    hj, b, c, d, e, f, Nat.add_sub_cancel_left, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or]
  cases data.getLsbD j <;> cases feedback.getLsbD j <;> rfl

theorem device_priority_refines (flow : FlowDescriptor) (k : PacketKind) (marked : Bool)
    (pos : BitVec 64) (p : Packet) (f : RunFlow) (named : p.kind = packetName k)
    (primary : f.priority = flow.priority.val) (feedback : f.feedback = flow.feedback_priority.val) :
    ∃ word code i, flow_class_word flow = ok word ∧ k.code = ok code ∧
      flow.packet_priority k = ok i ∧
      decodeClass (word.bv ||| (pos <<< 16)) (alternate (kindWord code marked)) = i.bv.setWidth 64 ∧
      i.val = LeanGuard.Days.LinkReplay.priority p f := by
  obtain ⟨code, alt, tag, _, alt_eq, value⟩ := class_tag_refines flow k marked
  obtain ⟨i, _, _, run, reference⟩ := priority_refines flow k p f named primary feedback
  refine ⟨_, code, i, class_word_refines flow, tag, run, ?_, reference⟩
  rw [value, Result.ok.injEq] at run
  rw [alt_eq, decode_class_refines, ← run]
  cases alt <;> rfl

end QueuePfcProof
