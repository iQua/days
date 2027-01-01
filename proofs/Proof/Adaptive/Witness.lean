import Proof.Adaptive.Spec
import Std.Data.TreeMap
import Std.Data.HashMap

/-! # Check a Scalar capture against the rule

The observer supplies the output from the final path, the sizes at creation,
the disposition at each hop, and the starts and ends of service. Neither the
loads nor a list of candidates is input. The scheduler's order within and
between classes is immaterial to occupancy. -/

namespace AdaptiveProof.Witness

open AdaptiveSpec SpraySpec

structure Queued where
  packet : QueueSpec.Packet
  high : Bool
  header : Bool

structure Queue where
  waiting : List Queued := []
  busy : Option (Queued × Nat) := none

def Queue.port (q : Queue) : QueueSpec.Port :=
  { emptyPort with waiting := q.waiting.map (·.packet), busy := q.busy.map (·.1.packet) }

structure Engine where
  memory : Option Nat := none
  count : Nat := 0
  arrived : Nat := 0
  dropped : Nat := 0
  previous : Option Nat := none

structure Path where
  rank : Nat := 0
  hop : Nat := 1
  header : Bool := false
  ends : Nat × Nat × Nat × Nat × Nat
  stopped : Bool := false

structure Run where
  fabric : Fabric
  leaves : Nat
  width : Nat
  switches : Nat
  seed : Nat
  trim : Nat
  engines : Std.TreeMap Nat Engine := ∅
  queues : Std.HashMap (Nat × Nat) Queue := ∅
  paths : Std.TreeMap Nat Path := ∅
  rows : Nat := 0
  clock : Nat := 0
  last : Option (Nat × Nat × Nat) := none

abbrev Check := Except String

def requireThat (p : Bool) (label : String) : Check Unit :=
  unless p do throw label

def start : List Nat → Check Run
  | [kind, a, b, n, seed, trim] => do
    requireThat (b > 0 && a > 0 && kind ≤ 1) "fabric"
    if kind == 0 then
      requireThat (a == 2*b*b && n == 2*a + b*b) "fat tree"
    else requireThat (n == a+b) "rail"
    let fabric := if kind == 0 then Fabric.fatTree ⟨2*b⟩ else Fabric.rail a b
    return { fabric, leaves := a, width := b, switches := n, seed, trim }
  | _ => throw "network"

def Run.queue (x : Run) (s key : Nat) : Queue :=
  x.queues.getD (s, key) {}

def Run.engine (x : Run) (s : Nat) : Engine := x.engines.getD s {}

def Run.sw (x : Run) (s : Nat) : Switch :=
  let st := x.engine s
  { id := s, memory := st.memory, decisions := st.count, port := fun
    | .switch p => (x.queue s p).port
    | .host h => (x.queue s (x.switches + h)).port }

def Run.tick (x : Run) (t phase : Nat) : Check Run := do
  let key := 3 * t + phase
  requireThat (x.clock ≤ key) "time / phase"
  requireThat (x.switches ≤ x.rows && x.rows ≤ 2*x.switches) "boundary"
  return { x with clock := key }

def note (names : List String) (p : Bool) (name : String) : List String :=
  if p then name :: names else names

def compared (x : Run) (sw : Switch) (hops : List Nat) (time out : Nat) : List String :=
  let (i, j) := samples x.seed sw.id sw.decisions hops.length
  let a := hops[i]!
  let b := hops[j]!
  let qs := (a :: b :: sw.memory.toList).map (x.queue sw.id)
  let source := if out == a then "first" else if out == b then "second" else "memory"
  let ns := note [source] (sw.load a == sw.load b && out == a) "tie"
  let ns := note ns (qs.any fun q => q.busy.isSome) "busy"
  let ns := note ns (qs.any fun q => q.busy.any fun z => z.2 == time) "last-bit"
  let ns := note ns (qs.any fun q => q.busy.any fun z => z.1.header) "short-busy"
  let ns := note ns (qs.any fun q => q.waiting.any (·.header)) "header-waiting"
  note ns (qs.any fun q => q.waiting.any (fun z => !z.high)) "main-waiting"

/-- One switch arrival. Read the ports and memory before applying even a
drop. The old rank must describe the path of the same packet so far. -/
def Run.arrive (x : Run) (time origin seq s id fw src dst host hop old rank out bytes action : Nat) :
    Check (Run × List String) := do
  let x ← x.tick time 0
  requireThat (s < x.switches && fw ≤ 1 && action ≤ 2 && bytes > 0) "arrival"
  if let some (t, o, n) := x.last then
    requireThat (t < time || o < origin || (o == origin && n < seq)) "arrival order"
  let ends := (fw, src, dst, host, bytes)
  let prior := x.paths.getD id { ends }
  requireThat (!prior.stopped && prior.ends == ends && prior.hop == hop && prior.rank == old) "history"
  let some before := x.fabric.switchPath src dst old | throw "prior path"
  let some after := x.fabric.switchPath src dst rank | throw "new path"
  requireThat (before[hop-1]? == some s && before.take hop == after.take hop && old ≤ rank) "prefix"
  requireThat (after[hop]?.getD (x.switches + host) == out) "next link"
  let sw := x.sw s
  let some (chosen, next) := sw.route x.fabric x.seed ⟨host, dst⟩ | throw "route"
  let key := match chosen with | .switch p => p | .host h => x.switches + h
  requireThat (key == out) "selected port"
  let st := x.engine s
  let hops := nextHops x.fabric s dst
  let mut notes := note ["arrival"] (st.previous == some time) "same-ns"
  if 1 < hops.length then
    requireThat (st.memory.all hops.contains) "memory"
    requireThat (next.memory == some out && next.decisions == st.count + 1) "update"
    if hop == 1 then
      requireThat (old == 0 && s == src && src != dst) "initial rank"
      match x.fabric with
      | .rail .. => notes := "rail" :: notes
      | .fatTree t =>
        if t.pod src == t.pod dst then notes := "within-pod" :: notes
        else
          requireThat (rank % x.width == 0) "unfixed second digit"
          notes := "cross-pod" :: notes
    else
      requireThat (hop == 2 && old % x.width == 0 && s ≥ x.leaves) "aggregation"
      notes := "aggregation" :: notes
    notes := compared x sw hops time out ++ notes
    notes := note notes (fw == 0) "reply"
    notes := note notes (action == 1) "drop"
    notes := note notes (action == 2) "trim"
  else
    requireThat (old == rank && st.memory == next.memory && st.count == next.decisions) "direct"
    notes := "direct" :: notes
  if action == 2 then
    requireThat (!prior.header && fw == 1 && x.trim > 0 && x.trim ≤ bytes) "cut"
  let header := prior.header || action == 2
  let path := { prior with rank, hop := hop + 1, header, stopped := action == 1 || s == dst }
  let st' : Engine := ⟨next.memory, next.decisions, st.arrived + 1, st.dropped + (if action == 1 then 1 else 0), some time⟩
  let x' := { x with
    engines := x.engines.insert s st'
    paths := x.paths.insert id path
    last := some (time, origin, seq) }
  if action == 1 then return (x', notes)
  let q := x.queue s out
  let p : QueueSpec.Packet := ⟨id, if header then x.trim else bytes, false, false⟩
  let item : Queued := ⟨p, header || (x.trim > 0 && fw == 0), header⟩
  let qs := x.queues.insert (s, out) { q with waiting := item :: q.waiting }
  return ({ x' with queues := qs }, notes)

def Run.checkState (x : Run) (stage s physical arrived dropped count mem : Nat) :
    Check (Run × List String) := do
  requireThat (stage < 3 && s < x.switches && physical == s && stage*x.switches+s == x.rows) "slot"
  let st := x.engine s
  requireThat (arrived == st.arrived && dropped == st.dropped) "accounting"
  requireThat (count == st.count && count ≤ arrived && mem == (st.memory.map Nat.succ).getD 0) "state"
  if mem == 0 then requireThat (count == 0) "empty memory"
  else
    requireThat (count > 0 && (List.range x.leaves).any fun d =>
      let hops := nextHops x.fabric s d
      hops.length > 1 && hops.contains (mem-1)) "checkpoint candidate"
  return ({ x with rows := x.rows + 1 }, note ["row"] (stage == 1 && count > 0) "checkpoint")

def Run.step (x : Run) (tag : String) (fields : List Nat) : Check (Run × List String) := do
  match tag, fields with
  | "a", [t, o, n, s, id, f, a, b, h, k, r, r', out, size, action] =>
    x.arrive t o n s id f a b h k r r' out size action
  | "t", [now, s, out, id, due] =>
    let x ← x.tick now 2
    let q := x.queue s out
    requireThat (q.busy.isNone && due > now) "start"
    let some p := q.waiting.find? (·.packet.payload == id) | throw "missing waiting packet"
    let q' := { q with busy := some (p, due), waiting := q.waiting.filter (·.packet.payload != id) }
    return ({ x with queues := x.queues.insert (s, out) q' }, ["start"])
  | "c", [now, s, out, id] =>
    let x ← x.tick now 1
    let q := x.queue s out
    let some (p, due) := q.busy | throw "idle"
    requireThat (due == now && p.packet.payload == id) "completion"
    return ({ x with queues := x.queues.insert (s, out) { q with busy := none } }, ["complete"])
  | "s", [stage, s, phys, a, d, n, m] => x.checkState stage s phys a d n m
  | "q", [s, out, nm, main, nh, high, id, bytes] =>
    requireThat (s < x.switches && x.rows % x.switches == (s+1) % x.switches) "queue slot"
    let q := x.queue s out
    let (hi, lo) := q.waiting.partition (·.high)
    requireThat (lo.length == nm && (lo.map (·.packet.bytes)).sum == main) "waiting"
    requireThat (hi.length == nh && (hi.map (·.packet.bytes)).sum == high) "high"
    requireThat ((q.busy.map (·.1.packet.payload + 1)).getD 0 == id &&
      (q.busy.map (·.1.packet.bytes)).getD 0 == bytes) "service"
    return (x, ["queue"])
  | _, _ => throw "record"

end AdaptiveProof.Witness
