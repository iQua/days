import Proof.Queue.Row
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace EcnProof

open Aeneas Aeneas.Std Result RustTime LeanGuard.Shared.Witness
open LeanGuard.Days Semantics.Aqm LinkReplay
open private LeanGuard.Days.LinkReplay.admit LeanGuard.Days.LinkReplay.isData
  LeanGuard.Days.LinkReplay.candidate LeanGuard.Days.LinkReplay.candidates from LeanGuard.Days.LinkReplay

/-- The unchanged replay suffix, including the possible downstream
    scheduler errors on a non-drop. No queue mutation is extracted here. -/
def finish (packets : Packets) (q : Queue) (p : Packet) (line hop time rate : Nat)
    (action : Action) : Except String (Queue × Action) := do
  if action == .drop then return (q, action)
  match q.scheduler with
  | .sp .. | .wfq .. =>
    let (scheduler, i) ← q.scheduler.enqueue line rate time (LeanGuard.Days.LinkReplay.candidate p)
      (← LeanGuard.Days.LinkReplay.candidates packets q.waiting)
    return ({q with scheduler, waiting := q.waiting.insertIdx i (p.payload, hop)}, action)
  | _ => return ({q with waiting := q.waiting ++ [(p.payload, hop)]}, action)

theorem replay_data (p : Packet) (k : image.PacketKind) (kind : p.kind = kindName k) :
    LeanGuard.Days.LinkReplay.isData p = data k := by
  unfold LeanGuard.Days.LinkReplay.isData
  rw [kind]
  cases k <;> rfl

/-- LinkReplay supplies queue slot zero. The monitor veto runs before
    either call site can use the ECN decision. -/
theorem link_replay_refines (policy : model.EcnRampPolicy) (pkt : image.PacketDescriptor)
    (seed id depth : U64) (packets : Packets) (q : Queue) (p : Packet)
    (line hop time rate : Nat) (m : Option Monitor)
    (gate : m.any (fun x => x.xoff > 0 && x.occupancy + p.bytes > x.capacity) = false)
    (valid : (cfg policy).wellFormed) (ramp : q.ramp = some (cfg policy))
    (kind : p.kind = kindName pkt.kind) (size : p.bytes = pkt.size_bytes.val)
    (payload : p.payload = pkt.id.val) :
    ∃ a, scalar.ecn_ramp_action policy depth pkt seed id 0#u64 pkt.id = ok (admission a) ∧
      LeanGuard.Days.LinkReplay.admit packets q p seed.val line id.val hop time rate depth.val m =
        finish packets q p line hop time rate a := by
  have step := scalar_refines policy depth pkt seed id 0#u64 pkt.id (fun _ => by
    obtain ⟨u, _, h⟩ := callback_refines seed id 0#u64 pkt.id
    rw [← h]
    exact draw_product_fits valid u)
  refine ⟨_, step, ?_⟩
  rw [size] at gate
  simp only [LeanGuard.Days.LinkReplay.admit, finish, gate, Bool.false_eq_true, ite_false, ramp,
    replay_data p _ kind, size, payload, sample]
  rfl

end EcnProof
