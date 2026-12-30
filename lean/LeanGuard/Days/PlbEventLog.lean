import LeanGuard.Days.Spray.Semantics
import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv

/-!
# Protective Load Balancing replay

The Swift transition supplies the pre-update windows, their fabric target and
the new smoothed delay. Replay the byte frontier and PLB rounds, then check
the exact label on every injection. Each reply must echo its triggering
packet even after a move. Check the switches actually reached, including
prefixes of paths at drops and exclusive cuts.
-/

namespace LeanGuard.Days.MechanismEventLog.PlbLog

open LeanGuard.Shared
open LeanGuard.Days.Spray

structure Config where
  multiplier : Nat
  threshold : Nat
  attempts : Nat

structure Counters where
  acked : Nat := 0
  congested : Nat := 0
  rounds : Nat := 0
  moves : Nat := 0
  deriving BEq

structure Sample where
  fcwnd : Nat
  ncwnd : Nat
  delayNs : Nat
  targetNs : Nat

def step (c : Config) (s : Counters) (n : Nat) (v : Sample) : Counters :=
  let acked := s.acked + n
  let congested :=
    if v.delayNs * 65536 > v.targetNs * c.multiplier then s.congested + n else s.congested
  if acked * 65536 < min v.fcwnd v.ncwnd then
    { s with acked, congested }
  else if congested * 65536 < acked * c.threshold then
    { moves := s.moves }
  else if s.rounds + 1 ≥ c.attempts then
    { moves := s.moves + 1 }
  else
    { moves := s.moves, rounds := s.rounds + 1 }

def labelOf (seed key moves : Nat) : Nat :=
  hashWords seed 0x504c425f4c41424c [key, moves] % (2 ^ 20)

structure Flow where
  config : Config
  fabric : Fabric
  seed : Nat
  dataKey : Nat
  feedbackKey : Nat
  src : Nat
  dst : Nat
  mtu : Nat
  total : Nat
  lastTime : Nat := 0
  una : Nat := 0
  counters : Counters := {}
  ended : Bool := false

structure Packet where
  payload : Nat
  t1 : Nat
  label : Nat
  feedback : String
  ack : Nat
  deriving BEq

inductive Action where
  | start (f : Flow)
  | transmit (reply : Bool) (p : Packet) (path : List Nat) (complete : Bool)
  | receive (p : Packet) (v : Sample)
  | finish (s : Counters)

structure Row where
  line : Nat
  id : Nat
  time : Nat
  action : Action

private def number (s : String) : Except String Nat := do
  let n ← parseNat s
  if n ≥ 2 ^ 64 then throw s!"'{s}' exceeds u64"
  pure n

private def parseRow (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let read := getField idx fields
  let num := fun key => read key >>= number
  let packet : Except String Packet := do
    pure { payload := ← num "payload", t1 := ← num "t1_ns", label := ← num "label",
           feedback := ← read "feedback", ack := ← num "acknowledgment" }
  let parse : Except String Row := do
    let id ← num "flow_id"
    let time ← num "time_ns"
    let kind ← read "kind"
    let action : Action ← match kind with
      | "flow" => do
        let a ← num "param_a"
        let b ← num "param_b"
        let fabric : Fabric ← match ← read "fabric" with
          | "fat_tree" => pure (.fatTree (2 * b))
          | "rail" => pure (.rail a b)
          | other => throw s!"unknown fabric '{other}'"
        unless fabric.validBool && fabric.leaves == a do throw "invalid fabric dimensions"
        let seed ← num "seed"
        let semantic ← num "semantic_seed"
        let src ← num "src_host"
        let dst ← num "dst_host"
        let config : Config := {
          multiplier := ← num "multiplier_q16"
          threshold := ← num "threshold_q16"
          attempts := ← num "attempts" }
        pure (.start {
          config, fabric, seed
          dataKey := flowKey seed semantic 0 src dst
          feedbackKey := flowKey seed semantic 1 dst src
          src := ← num "src_sw"
          dst := ← num "dst_sw"
          mtu := ← num "mtu_bytes"
          total := ← num "total_bytes" })
      | "send" | "reply" => do
        let s ← read "switch_path"
        let path ← if s.isEmpty then pure [] else (s.splitOn ";").mapM number
        pure (.transmit (kind == "reply") (← packet) path (← parseBool (← read "complete")))
      | "receive" => do
        pure (.receive (← packet) {
          fcwnd := ← num "fcwnd_q16"
          ncwnd := ← num "ncwnd_q16"
          delayNs := ← num "delay_ns"
          targetNs := ← num "target_ns" })
      | "end" => do
        pure (.finish {
          acked := ← num "acked"
          congested := ← num "congested"
          rounds := ← num "rounds"
          moves := ← num "moves" })
      | other => throw s!"unknown PLB record '{other}'"
    pure { line, id, time, action }
  parse.mapError fun e => s!"line {line}: {e}"

def parseCsv (content : String) : Except String (List Row) :=
  parseCsvRows content [
    "kind", "flow_id", "seed", "semantic_seed", "src_host", "dst_host", "src_sw", "dst_sw",
    "fabric", "param_a", "param_b", "mtu_bytes", "total_bytes", "multiplier_q16",
    "threshold_q16", "attempts", "time_ns", "payload", "t1_ns", "label", "switch_path",
    "complete", "feedback", "acknowledgment", "fcwnd_q16", "ncwnd_q16", "delay_ns",
    "target_ns", "acked", "congested", "rounds", "moves" ] parseRow

private def checkPath (line : Nat) (f : Flow) (reply : Bool) (label : Nat)
    (path : List Nat) (complete : Bool) : Except String Unit := do
  let (key, src, dst) :=
    if reply then (f.feedbackKey, f.dst, f.src) else (f.dataKey, f.src, f.dst)
  let rank ← requireSome line "PLB rank" (f.fabric.ecmpRank f.seed key src dst label)
  let expected ← requireSome line "PLB path" (f.fabric.switchPath src dst rank)
  let visited := if complete then expected else expected.take path.length
  require line (path == visited) s!"incorrect PLB path, expected {visited}, got {path}"

def checkRows (rows : List Row) : Except String Unit := do
  let mut flows : Std.HashMap Nat Flow := {}
  let mut sent : Std.HashMap (Nat × Nat) Nat := {}
  let mut replies : Std.HashMap (Nat × Nat) Packet := {}
  let mut payloads : Std.HashSet Nat := {}
  for r in rows do
    let line := r.line
    let id := r.id
    match r.action with
    | .start f =>
      require line (!flows.contains id) "duplicate PLB flow"
      let c := f.config
      require line (0 < c.multiplier && c.multiplier < 2 ^ 32 &&
        0 < c.threshold && c.threshold ≤ 65536 && 0 < c.attempts && c.attempts < 2 ^ 32)
        "invalid PLB config"
      require line (f.mtu > 0 && f.total > 0 && f.fabric.candidateCount f.src f.dst > 0)
        "invalid PLB flow"
      flows := flows.insert id f
    | .finish s =>
      let f ← requireSome line "PLB flow" (flows.get? id)
      require line (!f.ended && f.counters == s) "incorrect final PLB counters"
      flows := flows.insert id { f with ended := true }
    | .transmit reply p path complete =>
      let f ← requireSome line "PLB flow" (flows.get? id)
      require line (!f.ended && f.lastTime ≤ r.time) "out-of-order PLB packet"
      require line (!payloads.contains p.payload) "duplicate PLB payload"
      payloads := payloads.insert p.payload
      if reply then
        let label ← requireSome line "triggering PLB send" (sent.get? (id, p.t1))
        require line (p.label == label) "reply did not echo the PLB label"
        require line (["ack", "nack", "resource"].contains p.feedback) "unknown Swift feedback"
        sent := sent.erase (id, p.t1)
        if complete then replies := replies.insert (id, p.payload) p
      else
        require line (p.t1 == r.time && !sent.contains (id, p.t1)) "invalid PLB send timestamp"
        require line (p.label == labelOf f.seed f.dataKey f.counters.moves) "incorrect PLB label"
        if complete then sent := sent.insert (id, p.t1) p.label
      checkPath line f reply p.label path complete
      flows := flows.insert id { f with lastTime := r.time }
    | .receive p v =>
      let f ← requireSome line "PLB flow" (flows.get? id)
      require line (!f.ended && f.lastTime ≤ r.time) "out-of-order PLB feedback"
      let reply ← requireSome line "PLB reply" (replies.get? (id, p.payload))
      require line (reply == p) "feedback packet or PLB label changed in flight"
      replies := replies.erase (id, p.payload)
      require line (p.ack ≤ f.total && (p.ack == f.total || p.ack % f.mtu == 0))
        "invalid Swift frontier"
      require line (v.fcwnd > 0 && v.ncwnd > 0) "invalid Swift window"
      let n := (p.ack - f.una + f.mtu - 1) / f.mtu
      let counters :=
        if p.feedback == "resource" || p.ack < f.una || p.ack == f.total then f.counters
        else step f.config f.counters n v
      flows := flows.insert id { f with counters, lastTime := r.time, una := max f.una p.ack }
  unless replies.isEmpty do throw "missing delivered PLB feedback"
  unless flows.toList.all (fun entry => entry.2.ended) do throw "missing final PLB counters"

end LeanGuard.Days.MechanismEventLog.PlbLog
