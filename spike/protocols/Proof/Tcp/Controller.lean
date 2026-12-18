import Proof.Tcp.Rows

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp
open LeanGuard.Days.TcpEventLog

inductive Input where
  | ack (bytes time sample flight number : U64)
  | duplicateAck (flight time high : U64)
  | timeout (flight time high : U64)

def Input.positive : Input → Prop
  | .ack n _ sample _ _ => 0 < n.val ∧ 0 < sample.val
  | _ => True

def Input.row (e : Input) (r : Row) (s : TcpCongestionControl) : Row :=
  match e with
  | .ack n t sample flight a => newRow r s n t sample flight a
  | .duplicateAck flight t high => lossRow r .duplicateAck s flight t high
  | .timeout flight t high => lossRow r .timeout s flight t high

/-- Only the duplicate-ACK entry returns a retransmit flag. -/
def Input.run (e : Input) (s : TcpCongestionControl) : Result (Bool × TcpCongestionControl) := do
  match e with
  | .ack n t sample flight a =>
    let x ← s.on_new_ack n t sample flight a
    ok (false, x)
  | .duplicateAck flight t high => duplicate s flight t high
  | .timeout flight t high =>
    let x ← TcpProof.timeout s flight t high
    ok (false, x)

def Input.flag (e : Input) (s : TcpCongestionControl) : Bool :=
  match e with
  | .duplicateAck .. => trigger s
  | _ => false

def Valid : TcpCongestionControl → Prop
  | .Reno s => 0 < s.mss_bytes.val ∧ RenoBound s
  | .Cubic s => 0 < s.mss_bytes.val ∧ Profile (cubic s)

def initialControl (alg : Algorithm) (raw : U64) : Result TcpCongestionControl :=
  match alg with
  | .reno => TcpCongestionControl.reno raw
  | .cubic => TcpCongestionControl.cubic raw

theorem initialize_refines (alg : Algorithm) (raw : U64) :
    ∃ s, initialControl alg raw = ok s ∧ Valid s ∧ algorithm s = alg ∧
      mss s = max raw.val 1 ∧ view s = initialSnapshot alg (max raw.val 1) := by
  cases alg with
  | reno =>
    obtain ⟨s, hs, hm, hv⟩ := reno_initial raw
    obtain ⟨x, hx, h⟩ := reno_bound_initial raw
    rw [hs] at hx
    have eq := TcpCongestionControl.Reno.inj (Result.ok_injective hx)
    subst x
    exact ⟨_, hs, ⟨by omega, h⟩, rfl, hm, hv⟩
  | cubic =>
    obtain ⟨s, hs, hm, hv⟩ := cubic_initial raw
    exact ⟨_, hs, ⟨by omega, hv.symm ▸ initial_profile _⟩, rfl, hm, hv⟩

theorem valid_shape (s : TcpCongestionControl) (line : Nat) (valid : Valid s) :
    checkSnapshotShape line (algorithm s) (mss s) (view s) = .ok () := by
  cases s with
  | Reno x => exact reno_shape x line valid.1
  | Cubic x => exact cubic_shape x line valid.1 valid.2.estimate

theorem row_data (e : Input) (r : Row) (s : TcpCongestionControl) :
    (e.row r s).before = view s ∧ (e.row r s).after = r.after ∧
    (e.row r s).algorithm = algorithm s ∧ (e.row r s).mssBytes = mss s := by
  cases e <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem cubic_run (e : Input) (r : Row) (s : TcpCubic)
    (valid : Valid (.Cubic s)) (positive : e.positive) :
    ∃ x, e.run (.Cubic s) = ok (e.flag (.Cubic s), .Cubic x) ∧
      x.mss_bytes = s.mss_bytes ∧
      (checkCubic (e.row r (.Cubic s)) = .ok () ↔ r.after = cubic x) := by
  cases e with
  | ack n t sample flight a =>
    obtain ⟨x, run, m, step⟩ := cubic_new_ack r s n t sample flight a valid.1 (ack_domain s n a valid.2)
    simp only [Input.run, run, bind_ok]
    exact ⟨x, rfl, m, step.trans (and_iff_right positive)⟩
  | duplicateAck flight t high =>
    exact cubic_duplicate r s flight t high (fun _ => valid.1) (fun _ => profile_duplicate_fit s valid.2)
  | timeout flight t high =>
    obtain ⟨x, run, m, step⟩ := cubic_timeout r s flight t high valid.1
    simp only [Input.run, run, bind_ok]
    exact ⟨x, rfl, m, step⟩

theorem reno_run (e : Input) (r : Row) (s : TcpReno) (valid : Valid (.Reno s)) :
    ∃ x, e.run (.Reno s) = ok (e.flag (.Reno s), .Reno x) ∧
      x.mss_bytes = s.mss_bytes ∧ RenoBound x ∧
      Total.renoExpected (e.row r (.Reno s)) = .ok (reno x) := by
  cases e with
  | ack n t sample flight a =>
    obtain ⟨x, run, m, bound, step⟩ := reno_new_ack_iff r s n t sample flight a
    simp only [Input.run, run, bind_ok]
    exact ⟨x, rfl, m, bound valid.2, step.mpr (fun fast _ => valid.2 fast)⟩
  | duplicateAck flight t high =>
    obtain ⟨x, run, m, bound, step⟩ := reno_duplicate r s flight t high
    rw [original_eq _ (.inl (by simp [lossRow]))] at step
    exact ⟨x, run, m, bound valid.2, step⟩
  | timeout flight t high =>
    obtain ⟨x, run, m, bound, step⟩ := reno_timeout r s flight t high valid.1
    rw [original_eq _ (.inl (by simp [lossRow]))] at step
    simp only [Input.run, run, bind_ok]
    exact ⟨x, rfl, m, bound, step⟩

end TcpProof
