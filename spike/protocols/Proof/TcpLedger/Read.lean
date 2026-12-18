import Proof.TcpLedger.Install

namespace TcpSendProof

open Aeneas Aeneas.Std Result RustTcpLedger.image TcpLedgerProof
open RustTcpLedger.alloc.collections.btree.map
open LeanGuard.Days.Transport LeanGuard.Shared.Witness
open private Ledger Flow Flow.state Flow.ledger State.next from LeanGuard.Days.TcpWitness
open private TcpLedgerProof.lookup_mem TcpLedgerProof.paired_mem from Proof.TcpLedger.Insert

/-- The nested map reads at scalar.rs:8006–8014, before the total-bytes filter. -/
def readSize (bank : Bank) (flow seq : U64) : Result (Option U64) := do
  let outer ← BTreeMap.get global borrow flowOrder flowOrder bank flow
  match outer with
  | none => ok none
  | some xs =>
    let p ← BTreeMap.get global borrow core.cmp.OrdU64 core.cmp.OrdU64 xs seq
    ok (p.map PacketDescriptor.size_bytes)

private theorem paired_keys {R : PacketDescriptor → Packet → Prop}
    {xs : Segments} {ys : Entries} (paired : Paired R xs ys) :
    xs.map (fun x => x.1.val) = ys.map Prod.fst := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact paired.imp (fun _ _ h => h.1)

theorem read_refines (bank : Bank) (flow seq : U64) (w : Ledger)
    (R : PacketDescriptor → Packet → Prop) (order : Ordered bank)
    (paired : Paired R (atFlow bank flow) w.toList) :
    ∃ n, readSize bank flow seq = ok n ∧ n.map UScalar.val = w[seq.val]?.map Packet.bytes := by
  have sorted := paired_order paired
  have result : readSize bank flow seq = ok ((lookup seq (atFlow bank flow)).map
      PacketDescriptor.size_bytes) := by
    rw [readSize, get_spec flow_order flow bank order, bind_ok]
    unfold atFlow at sorted ⊢
    cases outer : lookup flow bank with
    | none => rfl
    | some xs =>
      rw [outer] at sorted
      simp only [Option.getD_some, get_spec sequence_order seq xs sorted, bind_ok]
  refine ⟨_, result, ?_⟩
  cases hit : lookup seq (atFlow bank flow) with
  | none =>
    cases got : w[seq.val]? with
    | none => rfl
    | some p =>
      have mem := _root_.Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr got
      have key := List.mem_map_of_mem (f := Prod.fst) mem
      rw [← paired_keys paired] at key
      obtain ⟨e, member, eq⟩ := List.mem_map.mp key
      rw [lookup, Option.map_eq_none_iff, List.find?_eq_none] at hit
      exact (hit e member (decide_eq_true eq)).elim
  | some p =>
    obtain ⟨⟨k, q⟩, mem, key, bytes, _⟩ := TcpLedgerProof.paired_mem paired (TcpLedgerProof.lookup_mem hit)
    change seq.val = k at key
    subst k
    rw [_root_.Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem]
    exact congrArg some bytes

/-- MissingTcpSegment is projected to its flow and sequence. Even a
    sequence beyond the end must be looked up before the filter. -/
def selectRetry (bank : Bank) (r : Request) :
    Option U64 → Result (Except (Nat × Nat) (Option U64))
  | none => ok (.ok none)
  | some seq => do
    let p ← readSize bank r.flow seq
    match p with
    | none => ok (.error (r.flow.val, seq.val))
    | some n => ok (.ok (if seq.val < r.total.val then some n else none))

def retrySpec (w : Ledger) (flow total : Nat) : Option Nat → Except (Nat × Nat) (Option Nat)
  | none => .ok none
  | some seq =>
    match w[seq]? with
    | none => .error (flow, seq)
    | some p => .ok (if seq < total then some p.bytes else none)

theorem select_refines (bank : Bank) (r : Request) (w : Ledger)
    (R : PacketDescriptor → Packet → Prop) (order : Ordered bank)
    (paired : Paired R (atFlow bank r.flow) w.toList) (request : Option U64) :
    ∃ result, selectRetry bank r request = ok result ∧
      result.map (Option.map UScalar.val) =
        retrySpec w r.flow.val r.total.val (request.map UScalar.val) := by
  cases request with
  | none => exact ⟨_, rfl, rfl⟩
  | some seq =>
    obtain ⟨p, run, eq⟩ := read_refines bank r.flow seq w R order paired
    rw [selectRetry, run, bind_ok]
    simp only [Option.map_some, retrySpec]
    cases p <;> cases found : w[seq.val]? <;> rw [found] at eq <;> simp at eq
    all_goals refine ⟨_, rfl, ?_⟩
    · rfl
    · split <;> simp [Except.map, eq]

/-- Admission for the highest-ACK request from the witness. Its retry
    flag agrees with the filter when the requested segment is live. -/
theorem retry_at_ack (r : Request) (bank : Bank) (f : Flow) (order : Ordered bank)
    (paired : Paired represents (atFlow bank r.flow) (Flow.ledger f).toList) (retry : Bool)
    (live : retry = true → r.ack.val < r.total.val ∧
      ∃ p, (Flow.ledger f)[r.ack.val]? = some p ∧ 0 < p.bytes) :
    ∃ size, selectRetry bank r (if retry then some r.ack else none) = ok (.ok size) ∧
      size.isSome = retry ∧ RetryAt r f size := by
  cases retry with
  | false => exact ⟨none, rfl, rfl, trivial⟩
  | true =>
    obtain ⟨below, p, hit, positive⟩ := live rfl
    obtain ⟨n, call, eq⟩ := read_refines bank r.flow r.ack (Flow.ledger f) represents order paired
    rw [hit, Option.map_some, Option.map_eq_some_iff] at eq
    obtain ⟨k, rfl, bytes⟩ := eq
    exact ⟨some k, by simp [selectRetry, call, below], rfl, by rw [bytes]; exact positive,
      p, hit, bytes.symm⟩

variable {r : Request} {x z : SenderWords} {fill : Bool} {retry : Option U64}
         {ts : List Segment} {i j : Nat} {t u : Segment}

theorem decode_attempt (plan : Plan r x retry fill ts z) (node : r.node.val < r.count.val)
    (atIndex : ts[i]? = some t) :
    t.id.val % r.count.val = r.node.val ∧ t.id.val / r.count.val = x.cursor.val + i := by
  rw [(cursor_effect plan).2 i t atIndex, Nat.mul_comm r.count.val]
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt node]
  · rw [Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt node), Nat.div_eq_of_lt node, Nat.zero_add]

theorem distinct_attempts (plan : Plan r x retry fill ts z) (node : r.node.val < r.count.val)
    (left : ts[i]? = some t) (right : ts[j]? = some u) :
    t.id = u.id ↔ i = j := by
  constructor
  · intro eq
    have hi := (decode_attempt plan node left).2
    rw [eq, (decode_attempt plan node right).2] at hi
    exact (Nat.add_left_cancel hi).symm
  · rintro rfl
    rw [left] at right
    rw [Option.some.inj right]

/-- Conditional freshness relative to the existing packet store. Other
    origins are unrestricted. This origin must not have allocated a future ID. -/
theorem fresh_attempt (plan : Plan r x retry fill ts z) (node : r.node.val < r.count.val)
    (resident : U64 → Prop)
    (prior : ∀ p, resident p → p.val % r.count.val = r.node.val → p.val / r.count.val < x.cursor.val)
    (mem : t ∈ ts) : ¬resident t.id := by
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨owner, cursor⟩ := decode_attempt plan node atIndex
  intro old
  have earlier := prior t.id old owner
  rw [cursor] at earlier
  omega

end TcpSendProof
