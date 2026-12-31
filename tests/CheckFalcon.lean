import Proof.Falcon.Witness

/-! Runs the specification of Falcon on the lines of `tests/falcon_witness.rs`, or on a longer file in the same form. -/

open FalconSpec FalconProof.Witness

/-- What the runs must contain. -/
def wanted : List String := ["found lost by RACK at an ACK", "found lost by RACK at its timer", "found lost by distance",
  "found lost by a timeout", "probe", "NACK, the buffer is full", "extended ACK", "ACK by its timer", "PLB moves the flow",
  "a sender starts again after a reply"]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the lines of the Falcon witness")
  let mut tracks : List (String × Track) := []
  let mut scene := ""
  let mut scenes := 0
  let mut pairs := 0
  let mut kinds : List (String × Nat) := []
  let mut seen : List (String × Nat × Nat × List String) := []
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line = "" then continue
    let parts := (line.splitOn "|").map fun p => (p.splitOn " ").filter (· ≠ "")
    let w := parts.head!
    let state := parts[1]?.getD []
    let extra := parts[2]?.getD []
    let last := parts[3]?.getD []
    match w with
    | "pair" :: title :: flow :: _ =>
      if title ≠ scene then
        tracks := []
        scene := title
        scenes := scenes + 1
      let t := start w
      ask' s!"{title} {flow} Config.valid" (t.c.valid t.stop)
      -- The first state is `Sender.init`, from the tick that the image has.
      let armed := state[1]! = "1"
      let m := if armed then Sender.init t.c (num state[2]!) t.stop false else Sender.init t.c 0 t.stop true
      let m := if ¬armed ∧ state[0]! = "3" then { m with pacer := .stopped (num state[2]!) } else m
      let t := { t with m, dormant := !armed && t.gated }
      match stands t state with
      | .error e => throw (IO.userError s!"{title} {flow} first state: {e}: {line}")
      | .ok _ => tracks := (flow, t) :: tracks; pairs := pairs + 1
    | "leave" :: flow :: now :: id :: meta_ :: _ =>
      let some t := tracks.lookup flow | throw (IO.userError s!"{scene}: no pair {flow}")
      let t := { t with replies := t.replies.map fun r => if r.1 = id then (r.1, r.2.1, r.2.2.1, some (num now), meta_) else r }
      tracks := (flow, t) :: tracks.filter (·.1 ≠ flow)
    | what :: flow :: _ =>
      let some t := tracks.lookup flow | throw (IO.userError s!"{scene}: no pair {flow}")
      match t.event w state extra last with
      | .error e => throw (IO.userError s!"{scene}: {e}: {line}\n{repr t.m}\n{repr t.R}")
      | .ok t' =>
        kinds := count kinds what
        for n in t.notes t' w last do kinds := count kinds n
        for (bad, a, b, d, e) in spoils t w state extra last do
          if a = w ∧ b = state ∧ d = extra ∧ e = last then continue
          seen := bump seen bad (match t.event a b d e with | .ok _ => none | .error e => some e)
        tracks := (flow, t') :: tracks.filter (·.1 ≠ flow)
    | _ => throw (IO.userError line)
  IO.println s!"{scenes} runs, {pairs} pairs"
  for (k, n) in kinds do IO.println s!"  {k}: {n}"
  for (n, r, a, w) in seen do IO.println s!"  refused {r} of {a}: {n} {w}"
  for k in wanted do ask' s!"no event: {k}" (kinds.any (·.1 = k))
  ask' "a wrong line was not refused" (seen.all fun (_, r, a, _) => r = a)
  IO.println "PASS Falcon witness: RACK, distance, probe, timeouts, NACK, extended ACK, ACK timer, PLB and resume"
  IO.println s!"PASS Falcon wrong lines: {seen.length} of {seen.length} kinds refused"
where
  ask' (label : String) (b : Bool) : IO Unit := unless b do throw (IO.userError label)
