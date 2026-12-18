import Proof.TcpLedger.Transmission

namespace TcpSendProof

open Aeneas.Std Result RustTcp.tcp TcpLedgerProof
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog LeanGuard.Shared.Witness
open private Flow Flow.state Flow.ledger Flow.sent State State.ack State.next State.control
  State.last State.timer State.generation State.rto State.srtt State.variation allowance send from LeanGuard.Days.TcpWitness

/-- Status here is the write made when preserve_scheduled_send is false.
    The pre-existing timer and the later arm/install decision are separate. -/
def Complete (r : Request) (x : SenderWords) (f : Flow) : Prop :=
  Aligned r x f ∧ (Flow.sent f).bytes = x.bytes.val ∧
  (Flow.sent f).outstanding = x.flight.val ∧ (Flow.sent f).unacked = x.flight.val ∧
  (Flow.sent f).status = if r.total.val ≤ r.ack.val then "finished" else "blocked"

/-- Sending changes no timer or estimator fields. The dispatcher can
    cancel a prior timer before deciding whether to install another. -/
def Retained (f g : Flow) : Prop :=
  let t := Flow.state g
  let s := Flow.state f
  State.timer t = State.timer s ∧ State.generation t = State.generation s ∧
  State.rto t = State.rto s ∧ State.srtt t = State.srtt s ∧ State.variation t = State.variation s

variable {r : Request} {src : Source} {x y z : SenderWords} {f : Flow}
         {n : U64} {retry : Option U64} {fill : Bool} {ts : List Segment}

theorem finish_matches (config : Matching r src) (sync : Aligned r x f) :
    Complete r x (settle src f) := by
  obtain ⟨control, ack, next, last, count, bytes, seen, endAt, flight⟩ := sync
  exact ⟨⟨control, ack, next, last, count, bytes, seen, endAt, flight⟩, by
    simp only [settle, ack, next, bytes, flight, config.2.2.2.2.2.1, and_self,
      show (r.ack.val = r.total.val) = (r.total.val ≤ r.ack.val) by apply propext; omega]⟩

theorem advance_matches (sync : Aligned r x f) (add : Advance r x n y) (stamp : Stamp) :
    Aligned r y (push f (packet r stamp ⟨y.last, x.next, n, false⟩)
      (State.next (Flow.state f)) n.val false) := by
  obtain ⟨control, ack, next, _, count, bytes, seen, endAt, flight⟩ := sync
  simp only [Advance, checked_iff, show (1#u64).val = 1 from rfl] at add
  obtain ⟨_, seq, carried, sent, total⟩ := add
  refine ⟨control, ack, ?_, rfl, ?_, ?_, by omega, endAt, by omega⟩
  · exact (congrArg (· + n.val) next).trans seq.symm
  · exact (congrArg (· + 1) count).trans sent.symm
  · rw [UScalar.eq_equiv, total, bytes, seq]

theorem retry_matches (sync : Aligned r x f) (stamp : Stamp) (id cursor n : U64) :
    Aligned r {x with last := id, cursor}
      (push f (packet r stamp ⟨id, r.ack, n, true⟩) (State.ack (Flow.state f)) n.val true) := by
  obtain ⟨control, ack, next, _, rest⟩ := sync
  exact ⟨control, ack, next, rfl, rest⟩

/-- Every finite successful path is accepted by the original private
    sender, including mixtures of a retry and a fresh burst. -/
theorem plan_refines (stamp : Stamp) (config : Matching r src) (sync : Aligned r x f)
    (stored : RetryAt r f retry) (plan : Plan r x retry fill ts z) :
    ∃ g, send src r.now.val f (ts.map (packet r stamp)) retry.isSome fill = .ok g ∧
      Complete r z g ∧ Retained f g := by
  induction plan generalizing f with
  | idle x =>
    exact ⟨_, stop_send src _ f false (by simp), finish_matches config sync, rfl, rfl, rfl, rfl, rfl⟩
  | @full x stop =>
    refine ⟨_, stop_send src _ f true ?_, finish_matches config sync, rfl, rfl, rfl, rfl, rfl⟩
    intro _
    rw [← budget_refines _ _ _ _ config sync]
    have spec := offer_refines r x config.1 config.2.1
    split at spec
    · assumption
    · obtain ⟨_, call, _⟩ := spec
      rw [stop, Result.ok.injEq] at call
      contradiction
  | @retry x z n id cursor fill rest alloc tail ih =>
    obtain ⟨positive, old, found, same⟩ := stored
    have ack := sync.2.1
    rw [List.map_cons, Option.isSome_some,
      retry_send _ _ _ _ _ _ (by rw [ack]; rfl) ⟨old, by rwa [ack], same⟩ positive rfl rfl]
    exact ih (retry_matches sync stamp id cursor n) trivial
  | @fresh x y z n phase rest offerStep add read tail ih =>
    obtain ⟨size, positive⟩ := positive_offer config sync offerStep
    obtain ⟨⟨p, getPhase, role⟩, _⟩ := TcpProof.getters_refine r.control r.mss config.1
    rw [read, Result.ok.injEq] at getPhase
    subst p
    have selected : (State.control (Flow.state f)).phase = TcpProof.phase phase := by
      rw [sync.1, role]
    rw [List.map_cons, Option.isSome_none, fresh_send _ _ _ _ _ (by rw [sync.2.2.1]; rfl)
      size positive rfl rfl, selected]
    exact ih (advance_matches sync add stamp) trivial

/-- Compose acceptance with the real Rust ledger calls. No supplied
    post-state, burst shape, packet projection or acceptance hypothesis. -/
theorem send_and_seed (stamp : Stamp) (config : Matching r src) (sync : Aligned r x f)
    (stored : RetryAt r f retry) (plan : Plan r x retry fill ts z) (bank : Bank)
    (order : Ordered bank) (paired : Paired represents (atFlow bank r.flow) (Flow.ledger f).toList)
    (ready : Ready src (Flow.state f) (Flow.ledger f)) :
    ∃ g out, send src r.now.val f (ts.map (packet r stamp)) retry.isSome fill = .ok g ∧
      Complete r z g ∧ Retained f g ∧ Seeds bank (ts.map (descriptor r)) out ∧ Ordered out ∧
      Paired represents (atFlow out r.flow) (Flow.ledger g).toList ∧
      Ready src (Flow.state g) (Flow.ledger g) ∧
      ∀ other, other ≠ r.flow → atFlow out other = atFlow bank other := by
  obtain ⟨g, accepted, matched, held⟩ := plan_refines stamp config sync stored plan
  obtain ⟨out, bank'⟩ := seed_send_refines represents bank r.flow _ _ _ _ _ _ _ _
    accepted order paired ready (descriptors r stamp ts)
  exact ⟨g, out, accepted, matched, held, bank'⟩

end TcpSendProof
