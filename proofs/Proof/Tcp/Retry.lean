import Proof.Tcp.Commit
import Proof.Tcp.Expire

/-! A requested retry is always at SND.UNA in a nonempty flight. It
selects the queued segment, including a suffix left by an interior ACK. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 800000

def Gap (s : Sender) (k : U64) : Prop :=
  k = s.highest_ack ∧ s.highest_ack.val < s.next_sequence.val

theorem ack_gap {s t : Sender} {a : Action} {now : U64} {h : AckHeader} {k : U64}
    (p : ActionResult s t a now.val (onAck s h now)) (retry : a.retry = some k) :
    Gap t k := by
  have r := p.retry
  have d := p.detail
  rw [retry, Option.map_some] at r
  unfold response at r
  have ctrl := p.ctrl
  generalize update s now.val (onAck s h now) = pair at r ctrl
  cases pair
  dsimp only at r ctrl
  rw [← ctrl] at r
  unfold onAck TcpHost.feedback at r d
  dsimp only at r d
  split_ifs at d r <;> simp only [History, respond] at d r
  · split at r
    · rename_i condition
      have := p.state.control.2.2 condition.1
      have := condition.2
      exact ⟨UScalar.eq_of_val_eq ((Option.some.inj r).trans d.1.symm), by have := d.1; omega⟩
    · contradiction
  · split at r
    · rw [Gap, d.1, p.frame.next]
      exact ⟨UScalar.eq_of_val_eq (Option.some.inj r), by omega⟩
    · contradiction
  · contradiction

theorem requested_gap {s t : Sender} {a : Action} {now : U64} {h : AckHeader} {r : Request}
    {reserved : Bool} (p : ActionResult s t a now.val (onAck s h now))
    (q : request a reserved = some r) : ∀ k ∈ r.retry, Gap t k := by
  unfold request at q
  split at q
  · cases q
    exact fun _ h => ack_gap p h
  · contradiction

theorem timeout_gap {g g' : Gen} {node : Node} {e : Expiry} {r : Hit}
    (l : LossResult g node e r g')
    (live : ∀ s, g.kind = .Tcp s → s.active_timer.isSome → 0 < s.bytes_in_flight.val)
    (good : Good g) :
    ∃ t, g'.kind = .Tcp t ∧ Valid t ∧ Gap t r.2.1 ∧ t.active_timer = none ∧ r.1 = g.flow := by
  obtain ⟨s, t, c, rto, k, timer, _, _, rfl, rfl, _, _, valid⟩ := l.effect
  have pos := live s k (by simp [timer])
  have := (good s k).flight
  exact ⟨_, rfl, valid, ⟨rfl, by change s.highest_ack.val < s.next_sequence.val; omega⟩, rfl, rfl⟩

abbrev Retry := Option (U64 × U64)

def Selected (s : Sender) (q : Ledger.Queue) : Retry → Prop
  | none => True
  | some (k,n) => Gap s k ∧ ∃ d, (k.val,d) ∈ q ∧ n = d.size_bytes

theorem select {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Ledger.Queue}
    {read : L → Bank.Flow → Option S}
    (c : Bank.Contract ops view read) (l : L) (f : Bank.Flow) (s : Sender) (r : Option U64)
    (adm : Ledger.Admitted s.highest_ack.val s.next_sequence.val (Bank.content view read l f))
    (gap : ∀ k ∈ r, Gap s k) :
    ∃ choice, scalar.tcp.select ops l f r = ok (.Ok choice) ∧
      choice.map Prod.fst = r ∧ Selected s (Bank.content view read l f) choice := by
  cases r with
  | none => exact ⟨none, rfl, rfl, trivial⟩
  | some k =>
    obtain ⟨rfl', lt⟩ := gap k rfl
    subst k
    obtain ⟨d, mem⟩ := Ledger.segment_at_ack adm lt
    refine ⟨some (s.highest_ack, d.size_bytes), ?_, rfl, ⟨rfl, lt⟩, d, mem, rfl⟩
    simp only [scalar.tcp.select, c.get, bind_ok]
    unfold Bank.content at mem
    cases h : read l f with
    | none => simp [h] at mem
    | some m =>
      simp only [h, Option.map_some, Option.getD_some] at mem
      simp only [c.inner.get, Ledger.find_key (c.inner.sorted m) mem, Option.map_some, bind_ok]

end TcpProof.Host
