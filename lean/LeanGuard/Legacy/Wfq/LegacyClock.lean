import LeanGuard.Shared.Cli
import LeanGuard.Shared.Csv

namespace LeanGuard.Legacy.LegacyClock

/-- WFQ service and PFC refresh both use quantize_after in src/utils/time.rs.
The legacy CSV omits time_quantum_ns. Take it from the caller, never from
an observed deadline. Zero is the simulator's default (no quantization). -/
def parseQuantum (args : List String) : Except String (Nat × List String) := do
  match args with
  | "--time-quantum-ns" :: value :: rest =>
      let some q := Shared.parseDecimal? value | throw "invalid time quantum"
      if q > 18446744073709551615 then throw "time quantum exceeds u64"
      pure (q, rest)
  | _ => pure (0, args)

def parseArgs (args : List String) : Except String (Nat × Shared.ParsedArgs) := do
  let (q, rest) ← parseQuantum args
  pure (q, ← Shared.parseCoverageOut rest)

def quantize (quantumNs ns : Nat) : Nat :=
  if quantumNs = 0 then ns else ((ns + quantumNs - 1) / quantumNs) * quantumNs

/-- Match the legacy writer's to_ns, including the multiplication before round. -/
def toNs (seconds : Float) : Nat :=
  (seconds * 1.0e9).round.toUInt64.toNat

/-- src/utils/time.rs converts grid ticks by multiplying by RECIP_NS_PER_SEC. -/
def seconds (ns : Nat) : Float :=
  Float.ofNat ns * 1.0e-9

def quantizeAfter (quantumNs : Nat) (now delta : Float) : Float :=
  let t := now + delta
  if quantumNs = 0 then t else seconds (quantize quantumNs (toNs t))

end LeanGuard.Legacy.LegacyClock
