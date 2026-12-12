import LeanGuard.Shared.Cli

namespace LeanGuard.LegacyClock

/-- WFQ service and PFC refresh both use quantize_after in src/utils/time.rs.
The legacy CSV omits time_quantum_ns. Take it from the caller, never from
an observed deadline. Zero is the simulator's default (no quantization). -/
def parseArgs (args : List String) : Except String (Nat × Shared.ParsedArgs) := do
  match args with
  | "--time-quantum-ns" :: value :: rest =>
      let some q := value.toNat? | throw "invalid time quantum"
      if q > 18446744073709551615 then throw "time quantum exceeds u64"
      pure (q, ← Shared.parseCoverageOut rest)
  | _ => pure (0, ← Shared.parseCoverageOut args)

def quantize (quantumNs ns : Nat) : Nat :=
  if quantumNs = 0 then ns else ((ns + quantumNs - 1) / quantumNs) * quantumNs

end LeanGuard.LegacyClock
