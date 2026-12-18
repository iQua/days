import Proof.Time.Replay

namespace ServiceProof

open Aeneas.Std (U64)
open EventProof RustTime.event LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.transmit LeanGuard.Days.LinkReplay.checkOrigin
  from LeanGuard.Days.LinkReplay

theorem batch_append {parent : Event} {seq next last : U64} {before mid out : Children}
    {first rest : List Recorded} (h : Batch parent seq before first next mid)
    (tail : Batch parent next mid rest last out) :
    Batch parent seq before (first ++ rest) last out := by
  induction h with
  | nil => exact tail
  | cons one _ ih => exact .cons one (ih tail)

variable {s : Service} {before out : Children} {d a next last : U64}
         {frame : Option Recorded} {init : Children} {cursor : U64}

theorem service_origin (sent : Sent s before d a next last out)
    (prior : Batch s.parent cursor init frame.toList s.seq before)
    (control : ∀ c ∈ frame, c.event.kind = .RemoteArrival)
    (line : Nat) (node : Node) (hop : Option Nat) (index : node.origin = cursor.val) :
    let all := frame.toList ++ s.pair d a next
    LeanGuard.Days.LinkReplay.checkOrigin line node (witness s.parent hop)
      (all.map Recorded.witness) = .ok () ∧
    last.val = node.origin + all.length ∧ out.val = init.val ++ all.map Recorded.event ∧
    DaysExecutor.UniqueEventKeys (all.map Recorded.wire) := by
  obtain ⟨keys, count, wrote⟩ := batch_result (batch_append prior sent.2.2)
  dsimp only
  rw [origin_iff, index]
  refine ⟨⟨keys, ?_⟩, count, wrote, keys_unique keys⟩
  intro r mem
  rcases List.mem_append.mp mem with earlier | here
  · exact Or.inl (control r (by simpa using earlier))
  · simp only [Service.pair, List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with rfl | rfl
    · exact Or.inr (.inl rfl)
    · exact Or.inl rfl

theorem service_rows (s : Service) (d a next : U64) (frame : Option Recorded)
    (control : ∀ c ∈ frame, c.event.kind = .RemoteArrival) :
    let rows := (frame.toList ++ s.pair d a next).map Recorded.witness
    let outgoing := (frame.map Recorded.witness).toList ++ (s.pair d a next).map Recorded.witness
    rows.filter (fun c => c.kind == "tx_complete" || c.kind == "remote_arrival") = outgoing ∧
    rows.filter (·.kind == "tx_ready") = [] ∧ rows = outgoing := by
  cases frame with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some c =>
    simp [Service.pair, List.filter, Service.done, Service.arrival, Recorded.witness,
      witness, witnessKind, control c rfl]

/-- The exact origin and transmission checks in the TxReady branch,
    after an optional control child. No assumption of replay success. -/
theorem service_replay (sent : Sent s before d a next last out)
    (prior : Batch s.parent cursor init frame.toList s.seq before)
    (control : ∀ c ∈ frame, c.event.kind = .RemoteArrival)
    (node : Node) (hop : Option Nat) (index : node.origin = cursor.val)
    (net : Network) (cs : Channels) (q : Queue) (l : RunLink) (p : Packet) (line : Nat)
    (origin : l.source = s.parent.target.val) (rate : l.rate = s.link.rate_bps.val)
    (delay : l.delay = s.link.propagation_ns.val) (size : p.bytes = s.bytes.val)
    (payload : p.payload = s.payload.val) :
    let rows := (frame.toList ++ s.pair d a next).map Recorded.witness
    (LeanGuard.Days.LinkReplay.checkOrigin line node (witness s.parent hop) rows = .ok () ∧
     LeanGuard.Days.LinkReplay.transmit net cs q l p s.hop s.start.val
       (node.origin + (frame.map Recorded.witness).toList.length) line =
       .ok ((s.pair d a next).map Recorded.witness) ∧
     last.val = node.origin + rows.length) ↔
    Allows net cs q p s.hop s.target.val s.start.val a.val := by
  obtain ⟨checked, count, _, _⟩ := service_origin sent prior control line node hop index
  have offset : node.origin + (frame.map Recorded.witness).toList.length = s.seq.val := by
    rw [index, (batch_result prior).2.1]
    cases frame <;> rfl
  dsimp only
  rw [List.length_map, offset, and_iff_right checked, and_iff_left count]
  exact transmit_iff sent net cs q l p line origin rate delay size payload

end ServiceProof
