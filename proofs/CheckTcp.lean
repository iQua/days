import Lean
import Proof.Tcp.Witness

open Lean TcpWitness Aeneas Aeneas.Std RustTime TcpProof

deriving instance FromJson for Capture

def word (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

def tcpPhase : Nat → tcp.TcpPhase
  | 0 => .SlowStart
  | 1 => .CongestionAvoidance
  | _ => .FastRecovery

/-- The Rust controller holding twelve recorded state words. -/
def rust (algorithm : Nat) (s : List Nat) : tcp.TcpCongestionControl :=
  if algorithm = 0 then
    .Reno { mss_bytes := word s[0]!, cwnd_bytes := word s[1]!, ssthresh_bytes := word s[2]!,
            phase := tcpPhase s[3]!, duplicate_acks := word s[4]!,
            recovery_high_sequence := word s[5]!, ca_credit := word s[6]! }
  else
    .Cubic { mss_bytes := word s[0]!, cwnd_scaled := word s[1]!, ssthresh_scaled := word s[2]!,
             phase := tcpPhase s[3]!, duplicate_acks := word s[4]!,
             recovery_high_sequence := word s[5]!, w_max_scaled := word s[6]!,
             w_last_max_scaled := word s[7]!, w_est_scaled := word s[8]!,
             epoch_start_ns := word s[9]!, srtt_ns := word s[10]!, k_ns := word s[11]! }

/-- Replay one recorded transition through the extracted controller, in the handler's order. -/
def replay (r : List Nat) : Except String Unit := do
  let c := rust r[0]! (r.extract 8 20)
  unless controlOf c == before r do throw s!"state words do not round-trip: {r}"
  let step : Result tcp.TcpCongestionControl :=
    match r[1]! with
    | 0 => tcp.TcpCongestionControl.on_ack_mode false c (word r[3]!) (word r[2]!)
        (word r[4]!) (word r[5]!) (word r[6]!) false
    | 1 => do
        let (fast, x) ← c.on_duplicate_ack (word r[5]!) (word r[2]!)
        if fast then x.set_recovery_high_sequence (word r[7]!) else Result.ok x
    | _ => do
        let x ← c.on_timeout (word r[5]!) (word r[2]!) (word r[7]!)
        x.set_recovery_high_sequence (word r[7]!)
  match step.match with
  | .ok x =>
      unless controlOf x == after r do throw s!"extracted controller differs at {r}"
  | _ => throw s!"extracted controller failed at {r}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a TCP transition witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    for r in actual.rows do
      IO.ofExcept (replay r)
    IO.println s!"PASS {actual.rows.length} TCP transitions"
  else
    throw (IO.userError s!"TCP witness mismatch: {repr actual}")
