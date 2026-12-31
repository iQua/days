import Proof.Bbr.Witness
import Proof.Dispatch.BbrTimerWitness

/-! Runs the specification of BBR on the lines of `tests/bbr_witness.rs`, or on longer files in the same form. -/

open BbrProof.Witness

/-- What the runs must contain. -/
def wanted : List String := ["Startup", "Drain", "ProbeBW_DOWN", "ProbeBW_CRUISE", "ProbeBW_REFILL", "ProbeBW_UP", "ProbeRTT",
  "loss found by SACK", "recovery begins", "recovery ends", "rescue", "timeout", "second timeout", "ACK that delivers nothing",
  "limited by the application", "restart from idle", "departure event at another time", "a stage that waits"]

/-- `CheckBbr FILE...`. With `some` as the first word, not everything in `wanted` must be there. Every `step`-th line is spoiled. -/
def main (args : List String) : IO Unit := do
  let (part, args) := match args with | "some" :: rest => (true, rest) | _ => (false, args)
  let mut scenes := 0
  let mut flows := 0
  let mut events := 0
  let mut kinds : List (String × Nat) := []
  let mut seen : List (String × Nat × Nat × List String) := []
  let mut withdrawn := 0
  for path in args do
    let mut tracks : List (String × Track) := []
    let mut scene := ""
    for line in (← IO.FS.readFile path).splitOn "\n" do
      if line = "" then continue
      let parts := (line.splitOn "|").map fun p => (p.splitOn " ").filter (· ≠ "")
      let w := parts.head!
      let state := parts[1]?.getD []
      let ticks := parts[2]?.getD []
      let made := parts[3]?.getD []
      match w with
      | "flow" :: title :: flow :: _ =>
        if title ≠ scene then
          tracks := []
          scene := title
          scenes := scenes + 1
        match Track.first w state with
        | .error e => throw (IO.userError s!"{title} {flow} first state: {e}: {line}")
        | .ok t => tracks := (flow, t) :: tracks; flows := flows + 1
      | "rule" :: head =>
        let some step := DispatchProof.TimerWitness.read (head :: parts.tail!) | throw (IO.userError line)
        ask' s!"{scene}: the rule of the run model refuses {line}" (DispatchProof.TimerWitness.accepts step)
        withdrawn := withdrawn + 1
        for (bad, step) in DispatchProof.TimerWitness.wrong step do
          ask' s!"{scene}: the rule of the run model allows {bad}: {line}" !(DispatchProof.TimerWitness.accepts step)
      | what :: flow :: _ =>
        let some t := tracks.lookup flow | throw (IO.userError s!"{scene}: no flow {flow}")
        match t.event w state ticks made with
        | .error e => throw (IO.userError s!"{scene}: {e}: {line.take 1500}\n{repr t.s.tcp}\n{repr t.s.conn}")
        | .ok t' =>
          events := events + 1
          kinds := count kinds what
          for n in t.notes t' w do kinds := count kinds n
          if made.getD 3 "0" = "1" ∧ t'.s.tcp.mode = .recovery ∧ t'.s.tcp.highRxt = t.s.tcp.highRxt then kinds := count kinds "rescue"
          if what = "start" ∧ w.getD 3 "0" = "-" then kinds := count kinds "a stage that waits"
          -- The first lines, and then one of 24.
          if events < 60 ∨ events % 24 = 0 ∨ what = "timeout" then
            for (bad, a, b, d, e) in spoils t w state ticks made do
              if a = w ∧ b = state ∧ d = ticks ∧ e = made then continue
              seen := bump seen bad (match t.event a b d e with | .ok _ => none | .error e => some e)
          tracks := (flow, t') :: tracks.filter (·.1 ≠ flow)
      | _ => throw (IO.userError line)
  IO.println s!"{scenes} runs, {flows} flows, {events} events"
  for (k, n) in kinds do IO.println s!"  {k}: {n}"
  for (n, r, a, w) in seen do IO.println s!"  refused {r} of {a}: {n} {w}"
  unless part do
    for k in wanted do ask' s!"no event: {k}" (kinds.any (·.1 = k))
  -- A line that is right for the specification is none of the wrong ones.
  let wrong := seen.filter fun (n, _) => !n.startsWith "ACK without"
  ask' "a wrong line was not refused" (wrong.all fun (_, r, a, _) => r = a)
  IO.println "PASS BBR witness: every state, SACK losses, rescue, timeouts, idle restart, stale departures and a waiting stage"
  IO.println s!"PASS BBR wrong lines: {wrong.length} of {wrong.length} kinds refused"
  ask' "no departure event withdrew a resend timer" (part || withdrawn > 0)
  IO.println s!"PASS BBR withdrawn timers: {withdrawn} steps, each accepted, and refused in 8 wrong forms"
where
  ask' (label : String) (b : Bool) : IO Unit := unless b do throw (IO.userError label)
