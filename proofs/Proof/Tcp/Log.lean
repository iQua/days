import Proof.Tcp.Bridge

/-! Agreement with the actual `TcpEventLog.stepRow` on the TCP v1 transitions.
`Event` describes a controller call, so ignored ACKs and stale timers do
not contribute rows. The before and after columns come from the spec. -/
namespace TcpProof.Guard

open TcpHost TcpSpec LeanGuard.Shared LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 600000

inductive Event (r : Row) : Input → Prop
  | ack (una nxt ack echo : ℕ) (ece : Bool) (i : Input) (hp : r.eventPhase = 0) (hn : nxt ≤ word)
      (h : feedback una nxt ack r.timeNs echo ece = some i) : Event r i
  | timeout (una nxt : ℕ) (hp : r.eventPhase = 1) (ho : r.eventOriginNode = r.nodeId)
      (live : una < nxt) (hn : nxt ≤ word) : Event r (.expiry (nxt - una) nxt)

theorem inputs {r : Row} {b t f k : ℕ} {ece : Bool}
    (e : Event r (.progress b t f k ece)) (ht : r.timeNs ≤ word) :
    0 < b ∧ 0 < t ∧ t ≤ word := by
  cases e with
  | ack una nxt ack echo _ _ hp hn h =>
    simp only [feedback] at h
    split_ifs at h <;> cases h
    have : 1 ≤ word := by decide
    omega

theorem check_expected (c : Control) (r : Row) (i : Input)
    (e : Event r i) (h : Range c) (hf : Floor c) (ht : r.timeNs ≤ word) :
    Expected (project r c i) := by
  let q := project r c i
  cases c with
  | reno s =>
    change RenoRange s at h
    cases i with
    | progress b t f k ece => exact reno_new s q b t f k ece hf
    | duplicate f k => exact reno_dup s q f k
    | expiry f k => exact reno_loss s q f k h.mss
  | cubic s =>
    change CubicRange s at h
    cases i with
    | progress b t f k ece =>
      obtain ⟨bp, tp, tw⟩ := inputs e ht
      exact cubic_new s q b t f k ece rfl rfl rfl bp tp tw h.srtt ht h.cwnd h.maximum hf
    | duplicate f k => exact cubic_dup s q f k rfl rfl rfl
    | expiry f k => exact cubic_loss s q f k rfl rfl rfl
  | dctcp _ => exact False.elim hf

theorem check_domain (c : Control) (r : Row) (i : Input)
    (e : Event r i) (hr : Columns r) (hm : c.smss ≤ word) :
    checkRowDomain (project r c i) = .ok () := by
  let q := { r with
    algorithm := algorithm c, mssBytes := c.smss, before := snapshot c,
    after := snapshot (reaction c r.timeNs i).1 }
  have hq : Columns q := ⟨hr.instant, hr.fits, hr.owner, hr.origin, hr.index, hr.flow, hm⟩
  change checkRowDomain (row q i) = _
  cases e with
  | ack una nxt ack echo ece i hp hn h =>
    exact ack_domain hq hp hn h
  | timeout una nxt hp ho live hn =>
    exact expiry_domain hq hp ho live hn

/-- Agreement for the entire replay step, for any valid previous replay
state and event in the checker domain. No equality with checker output
is assumed. -/
theorem guard_refines (p : ReplayState) (c : Control) (r : Row) (i : Input)
    (e : Event r i) (hr : Columns r) (hm : c.smss ≤ word)
    (hc : c.Admitted) (hb : Range c) (ha : Range (reaction c r.timeNs i).1)
    (hf : Floor c) (hp : Prefix p (project r c i)) :
    stepRow p (project r c i) = .ok (extend p (project r c i)) ∧
    Floor (reaction c r.timeNs i).1 := by
  refine ⟨replay _ _ hp (check_domain c r i e hr hm) ?_ ?_ (check_expected c r i e hb hf hr.fits),
    floor_preserved c _ _ hf hm⟩
  · cases i <;> exact shape c r.srcLine hb
  · have sh := shape _ r.srcLine ha
    obtain ⟨alg, mss⟩ := preserved c r.timeNs i hc
    rewrite [alg, mss] at sh
    cases i <;> exact sh

end TcpProof.Guard
