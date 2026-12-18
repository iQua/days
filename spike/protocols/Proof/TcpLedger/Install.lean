import Proof.TcpLedger.Arming

namespace TcpSendProof

open Aeneas Aeneas.Std Result RustTcpLedger.image RustTime.event EventProof TcpLedgerProof
open LeanGuard.Days.Transport
open LeanGuard.Days.LinkReplay (Node)
open private Flow Flow.state Flow.ledger send matchesTimer from LeanGuard.Days.TcpWitness
open private LeanGuard.Days.LinkReplay.checkOrigin from LeanGuard.Days.LinkReplay

/-- The timeout child of install_tcp_attempts, scalar.rs:8181–8193.
    The preceding packet writes and queue operations have already succeeded. -/
def timeout (node : U64) (a : TcpTimerState) (seq : U64) : Recorded :=
  ⟨⟨⟨a.deadline_ns, 1#u16, node, seq⟩, node, .RetransmissionTimeout, a.attempt⟩, none, false⟩

theorem install {r : Request} {z : SenderWords} {c : Clock} {a : TcpTimerState}
    (src : Source) (parent : Event) (seq : U64) (before : Children)
    (line : Nat) (n : Node) (hop : Option Nat)
    (owner : parent.target = r.node) (locality : src.node = r.node.val)
    (cursor : n.origin = seq.val) (now : parent.key.time_ns = r.now)
    (placed : arm r z c false = .install a) (positive : 0 < c.rto.val) :
    let child := timeout r.node a seq
    matchesTimer src (timer a) child.witness = true ∧
    LeanGuard.Days.LinkReplay.checkOrigin line n (witness parent hop) [child.witness] = .ok () ∧
    ((∃ next out, Wrote parent child.event seq before next out) ↔
      seq.val < U64.max ∧ before.val.length < Usize.max) := by
  let child := timeout r.node a seq
  obtain ⟨_, _, _, deadline, _⟩ := ((arm_exact r z c false).2.2.2 a).mp placed
  have keyAt : KeyAt parent child.event seq.val := by
    refine ⟨by rw [owner]; rfl, rfl, rfl, Or.inl ?_⟩
    change parent.key.time_ns.val < a.deadline_ns.val
    rw [now, deadline]
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp [matchesTimer, timer, Recorded.witness, witness, witnessKey, witnessKind, timeout, locality]
  · apply (origin_iff line n parent hop [child]).mpr
    rw [cursor]
    refine ⟨⟨keyAt, trivial⟩, ?_⟩
    intro v mem
    obtain rfl := List.mem_singleton.mp mem
    exact Or.inr (Or.inr ⟨by rw [owner]; rfl, rfl⟩)
  · rw [can_write, and_iff_left keyAt]

/-- The resource condition for a constructed, ordinary (non-preserving)
    send plan. Retry is the optional size after the filter and lookup.
    The clock is supplied after cancellation. Installation in the host's
    queue and the later child calls are outside the plan. -/
theorem prepared_iff (r : Request) (x : SenderWords) (retry : Option U64) (fill : Bool)
    (stamp : LeanGuard.Shared.Witness.Stamp) (src : Source) (f : Flow) (config : Matching r src) (sync : Aligned r x f)
    (stored : RetryAt r f retry) (bank : Bank) (order : Ordered bank)
    (paired : Paired represents (atFlow bank r.flow) (Flow.ledger f).toList)
    (ready : Ready src (Flow.state f) (Flow.ledger f))
    (sourced : U64) (c : Clock) (cancel : Bool) (same : Consistent c f cancel)
    (width : System.Platform.numBits = 64) :
    let empty : Buffer := alloc.vec.Vec.from [] (Nat.zero_le _)
    let k := demand r x.next.val x.flight.val fill
    (∃ ts z buf t after g out,
      Plan r x retry fill ts z ∧ Armed r z c false t ∧ Counted sourced ts after ∧
      Store r empty ts buf ∧ buf.val = ts.map (descriptor r) ∧
      send src r.now.val f (ts.map (packet r stamp)) retry.isSome fill = .ok g ∧
      Complete r z g ∧ Retained f g ∧ t.map timer = expected r.now.val g cancel ∧
      Seeds bank buf.val out ∧ Ordered out ∧
      Paired represents (atFlow out r.flow) (Flow.ledger g).toList ∧
      Ready src (Flow.state g) (Flow.ledger g) ∧
      ∀ other, other ≠ r.flow → atFlow out other = atFlow bank other) ↔
    Capacity r x retry fill ∧ sourced.val + (k.1 + retry.toList.length) ≤ U64.max ∧
      (c.active.isNone = true ∧ x.flight.val + k.2 ≠ 0 →
        c.generation.val < U64.max ∧ r.now.val + c.rto.val ≤ U64.max) := by
  intro empty k
  have can := plan_iff r x retry fill config.1 config.2.1
  constructor
  · rintro ⟨ts, z, _, t, after, _, _, plan, armed, counted, _⟩
    obtain ⟨len, _, _, _, flight⟩ := plan_counts plan config.1 config.2.1
    refine ⟨can.mp ⟨ts, z, plan⟩, ?_, ?_⟩
    · have bound := U64.le_max after
      rwa [← U64.max_eq, (sourced_iff plan _ _).mp counted, len] at bound
    · intro needed
      exact (arming_iff r z c false).mp ⟨t, armed⟩
        ⟨rfl, needed.1, by rw [flight]; exact needed.2⟩
  · rintro ⟨funded, fits, room⟩
    obtain ⟨ts, z, plan⟩ := can.mpr funded
    obtain ⟨len, _, _, _, flight⟩ := plan_counts plan config.1 config.2.1
    obtain ⟨buf, stored', values⟩ := store_plan plan width
    obtain ⟨after, count⟩ := TimeProof.word fits
    obtain ⟨t, armed⟩ := (arming_iff r z c false).mpr fun needed =>
      room ⟨needed.2.1, by rw [← flight]; exact needed.2.2⟩
    obtain ⟨g, out, accepted, complete, carried, seeded⟩ :=
      send_and_seed stamp config sync stored plan bank order paired ready
    refine ⟨ts, z, buf, t, after, g, out, plan, armed, (sourced_iff plan _ _).mpr ?_,
      stored', values, accepted, complete, carried, arming_refines complete carried same armed, ?_⟩
    · rw [len]
      exact count
    · rw [values]
      exact seeded

end TcpSendProof
