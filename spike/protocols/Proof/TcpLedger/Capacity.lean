import Proof.TcpLedger.Burst
import Proof.Tcp.Snapshot
import Proof.Time.Key

namespace TcpSendProof

open Aeneas Aeneas.Std Result RustTcp.tcp
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog LeanGuard.Shared.Witness
open private Flow Flow.state Flow.ledger Flow.sent State State.ack State.next State.control
  State.last allowance from LeanGuard.Days.TcpWitness

/-- A request after the sender lookup and any controller transition. -/
structure Request where
  control : TcpCongestionControl
  node : U64
  count : U64
  flow : U64
  now : U64
  total : U64
  mss : U64
  ack : U64

/-- Fields affected before timer installation. -/
structure SenderWords where
  next : U64
  flight : U64
  packets : U64
  bytes : U64
  last : U64
  cursor : U64

def Matching (r : Request) (src : Source) : Prop :=
  0 < TcpProof.mss r.control ∧ 0 < r.mss.val ∧
  src.node = r.node.val ∧ src.flow = r.flow.val ∧ src.size = r.mss.val ∧ src.total = r.total.val ∧
  (src.algorithm = "CUBIC" ↔ TcpProof.algorithm r.control = .cubic)

def Aligned (r : Request) (x : SenderWords) (f : Flow) : Prop :=
  State.control (Flow.state f) = TcpProof.view r.control ∧ State.ack (Flow.state f) = r.ack.val ∧
  State.next (Flow.state f) = x.next.val ∧ State.last (Flow.state f) = x.last.val ∧
  (Flow.sent f).packets = x.packets.val ∧ x.bytes = x.next ∧ r.ack.val ≤ x.next.val ∧
  r.ack.val ≤ r.total.val ∧ x.flight.val = x.next.val - r.ack.val

/-- The two loop exits and the choice of the next fresh segment at
    scalar.rs:8057–8072. Use the extracted window and the word operations. -/
def offer (r : Request) (x : SenderWords) : Result (Option U64) := do
  let window ← r.control.cwnd_bytes r.mss
  let room := core.num.U64.saturating_sub window x.flight
  if room.val = 0 ∨ r.total.val ≤ x.next.val then ok none
  else do
    let left ← r.total - x.next
    let segment := core.cmp.impls.OrdU64.min r.mss left
    if TcpProof.algorithm r.control = .cubic ∧ room.val < segment.val then ok none
    else ok (some (core.cmp.impls.OrdU64.min segment room))

def amount (r : Request) (next flight : Nat) : Nat :=
  let room := (TcpProof.view r.control).cwndBytes - flight
  let segment := min r.mss.val (r.total.val - next)
  if TcpProof.algorithm r.control = .cubic ∧ room < segment then 0 else min segment room

def budget (r : Request) (x : SenderWords) := amount r x.next.val x.flight.val

theorem budget_refines (r : Request) (x : SenderWords) (src : Source) (f : Flow)
    (config : Matching r src) (sync : Aligned r x f) :
    budget r x = allowance src (Flow.state f) := by
  obtain ⟨_, _, _, _, size, total, algo⟩ := config
  obtain ⟨control, ack, next, _, _, _, _, _, flight⟩ := sync
  simp only [allowance, budget, amount, control, ack, next, flight, size, total,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, algo]

theorem offer_refines (r : Request) (x : SenderWords)
    (internal : 0 < TcpProof.mss r.control) (mtu : 0 < r.mss.val) :
    if budget r x = 0 then offer r x = ok none
    else ∃ n, offer r x = ok (some n) ∧ n.val = budget r x := by
  obtain ⟨_, ⟨window, read, val⟩, _⟩ := TcpProof.getters_refine r.control r.mss internal
  let room := core.num.U64.saturating_sub window x.flight
  have avail : room.val = (TcpProof.view r.control).cwndBytes - x.flight.val := by
    unfold room
    rw [TcpProof.sat_sub, val]
  unfold offer
  rw [read, bind_ok]
  simp only [budget, amount, ← avail]
  by_cases stop : room.val = 0 ∨ r.total.val ≤ x.next.val
  · rw [ite_eq_left stop]
    split_ifs <;> first | rfl | omega
  rw [ite_eq_right stop]
  obtain ⟨left, sub, remaining, _⟩ := Protocols.success (U64.sub_spec
    (x := r.total) (y := x.next) (by omega))
  let segment := core.cmp.impls.OrdU64.min r.mss left
  have count : segment.val = min r.mss.val (r.total.val - x.next.val) := by
    unfold segment
    rw [core.cmp.impls.OrdU64.min_val, remaining]
  rw [sub, bind_ok, ← count]
  have pos : 0 < min segment.val room.val := by omega
  split_ifs <;> first | rfl | exact ⟨_, rfl, core.cmp.impls.OrdU64.min_val _ _⟩ | omega

theorem allocate (r : Request) (x : SenderWords) :
    let id := r.node.val + r.count.val * x.cursor.val
    if x.cursor.val < U64.max ∧ id ≤ U64.max then
      ∃ p, RustTcpLedger.scalar.allocate_payload_id r.node r.count x.cursor = ok (some p) ∧ p.val = id
    else RustTcpLedger.scalar.allocate_payload_id r.node r.count x.cursor = ok none := by
  exact EventProof.from_node_sequence_refines r.node r.count x.cursor

end TcpSendProof
