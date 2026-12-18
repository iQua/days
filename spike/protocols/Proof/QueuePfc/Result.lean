import Proof.QueuePfc.Apply
import Proof.QueuePfc.Class
import Proof.QueuePfc.Device
import Proof.QueuePfc.Port
import Proof.QueuePfc.Transit

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image
open RustQueuePfc.device_pfc (PfcRow flow_class_word)
open LeanGuard.Shared.Witness (Packet)
open LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open private LeanGuard.Days.LinkReplay.eligible from LeanGuard.Days.LinkReplay

/-- At one resolved waiting position the device class decoder formula,
    scalar pause lookup and replay use the same priority. Only that one
    controller list must correspond. No order assumption is needed. -/
theorem device_eligibility_refines (flow : FlowDescriptor) (k : PacketKind) (marked : Bool)
    (pos : BitVec 64) (p : Packet) (f : RunFlow) (named : p.kind = packetName k)
    (primary : f.priority = flow.priority.val) (feedback : f.feedback = flow.feedback_priority.val)
    (net : Network) (packets : Packets) (ps : Pauses) (id : Nat) (waiting : Position)
    (found : lookup packets waiting.1 "waiting packet" = .ok p)
    (resolved : lookup net.flows p.flow "flow" = .ok f)
    (r : PfcRow) (sets : Sets) (count : Usize) (active : rowState r = some (sets, count))
    (i : U8) (chosen : flow.packet_priority k = ok i) (hi : i.val < 8)
    (held : (ps.getD (id, i.val) {}).controllers = names (selected sets i hi)) :
    ∃ word code paused, flow_class_word flow = ok word ∧ k.code = ok code ∧
      decodeClass (word.bv ||| (pos <<< 16)) (alternate (kindWord code marked)) = i.bv.setWidth 64 ∧
      scalarBlocked r i = ok paused ∧
      LeanGuard.Days.LinkReplay.eligible net packets ps id waiting = .ok (!paused) := by
  obtain ⟨word, code, j, packed, tag, classified, decoded, ref⟩ :=
    device_priority_refines flow k marked pos p f named primary feedback
  rw [chosen, Result.ok.injEq] at classified
  subst j
  have read := (row_access_refines r).2
  simp only [active, Option.map_some, Result.ofOption] at read
  refine ⟨word, code, !(selected sets i hi).isEmpty, packed, tag, decoded, ?_, ?_⟩
  · rw [row_blocked_refines, read, bind_ok, blocked, dite_eq_left hi]
  · simp only [LeanGuard.Days.LinkReplay.eligible, found, Bind.bind, Except.bind, resolved, ← ref,
      held, names, List.isEmpty_map, Bool.not_not]
    rfl

end QueuePfcProof
