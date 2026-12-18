import LeanGuard.Legacy.PfcEventLog
import LeanGuard.Shared.Cli
import LeanGuard.Shared.Coverage

open LeanGuard.Legacy.PfcEventLog
open LeanGuard.Legacy.Pfc.Semantics
open LeanGuard.Shared

def usage : String :=
  "usage: legacy_pfc_check [--time-quantum-ns <ns>] [--refresh-interval-bits <u64>] " ++
  "[--pause-clock-ns <frame_id>=<cx_ns>[,<frame_bits>]]... [--coverage-out <path>] <pfc_events.csv>\n" ++
  "Bits encode f64 seconds. Defaults assume whole-ns intervals and matching frame and simulator clocks."

private def secondsFromBits (s : String) : Except String Float := do
  let some bits := parseDecimal? s | throw "expected f64 bits as a decimal u64"
  if bits ≥ UInt64.size then throw "f64 bits exceed u64"
  let t := Float.ofBits bits.toUInt64
  if !t.isFinite || t < 0 then throw "expected nonnegative finite seconds"
  return t

private def parseClock (args : List String) : Except String (Clock × ParsedArgs) := do
  let (quantumNs, rest) ← LeanGuard.Legacy.LegacyClock.parseQuantum args
  let rec go (clock : Clock) (args : List String) : Except String (Clock × ParsedArgs) := do
    match args with
    | "--refresh-interval-bits" :: value :: tail =>
      if clock.refreshSeconds.isSome then throw "duplicate refresh interval"
      let interval ← secondsFromBits value
      if interval == 0 || interval ≥ Float.ofNat UInt64.size then
        throw "refresh interval outside positive Duration range"
      go { clock with refreshSeconds := some interval } tail
    | "--pause-clock-ns" :: value :: tail =>
      let [id, times] := value.splitOn "=" | throw "expected frame_id=cx_ns[,frame_bits]"
      let some frame := parseDecimal? id | throw "invalid frame ID"
      if frame ≥ UInt64.size then throw "frame ID exceeds u64"
      if clock.launches.contains frame then throw "duplicate launch clock"
      let (ns, seconds) ← match times.splitOn "," with
        | [ns] => pure (ns, none)
        | [ns, bits] => pure (ns, some (← secondsFromBits bits))
        | _ => throw "invalid launch clock"
      let some cx := parseDecimal? ns | throw "invalid simulator time"
      if cx ≥ UInt64.size then throw "simulator time exceeds u64 nanoseconds"
      go { clock with launches := clock.launches.insert frame ⟨cx, seconds⟩ } tail
    | _ => return (clock, ← parseCoverageOut args)
  go { quantumNs } rest

def main (args : List String) : IO UInt32 := do
  match parseClock args with
  | .error message =>
      IO.eprintln message
      IO.eprintln usage
      pure 2
  | .ok (clock, parsed) =>
      match parsed.inputs with
      | [path] =>
          let content ← IO.FS.readFile path
          match parseCsv content with
          | .error e =>
              let report : CoverageReport :=
                { checker := "legacy_pfc_check"
                  accept := false
                  cover := []
                  rows := 0
                  processedRows := 0
                  error := some e }
              match parsed.coverageOut with
              | none =>
                  IO.eprintln e
                  pure 2
              | some out =>
                  match (← writeCoverageFile out report) with
                  | .ok _ =>
                      IO.eprintln e
                      pure 2
                  | .error we =>
                      IO.eprintln we
                      pure 2
          | .ok rows =>
              let rowCount := rows.length
              match checkRowsWithCoverage rows clock with
              | .ok cov =>
                  let report : CoverageReport :=
                    { checker := "legacy_pfc_check"
                      accept := true
                      cover := covList cov
                      rows := rowCount
                      processedRows := cov.processedRows }
                  match parsed.coverageOut with
                  | none =>
                      IO.println "ACCEPT"
                      pure 0
                  | some out =>
                      match (← writeCoverageFile out report) with
                      | .ok _ =>
                          IO.println "ACCEPT"
                          pure 0
                      | .error we =>
                          IO.eprintln we
                          pure 2
              | .error (e, cov) =>
                  let report : CoverageReport :=
                    { checker := "legacy_pfc_check"
                      accept := false
                      cover := covList cov
                      rows := rowCount
                      processedRows := cov.processedRows
                      error := some e }
                  match parsed.coverageOut with
                  | none =>
                      IO.eprintln s!"REJECT: {e}"
                      pure 1
                  | some out =>
                      match (← writeCoverageFile out report) with
                      | .ok _ =>
                          IO.eprintln s!"REJECT: {e}"
                          pure 1
                      | .error we =>
                          IO.eprintln we
                          pure 2
      | _ =>
          IO.eprintln usage
          pure 2
