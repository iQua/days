import Proof.Spray.Spec
import Proof.Queue.Spec

/-!
# Adaptive routing in the switch: DRILL(2, 1)

## Normative source

S. Ghorbani, Z. Yang, P. B. Godfrey, Y. Ganjali and A. Firoozshahian, "DRILL:
Micro Load Balancing for Low-latency Data Center Networks", SIGCOMM 2017,
pages 225–238, doi 10.1145/3098822.3098839.

* **The rule (§3.2.2, p. 228).** "Upon each packet arrival, the packet's
  forwarding engine randomly chooses d out of N possible output ports, finds
  the one with the current minimum queue occupancy between these d samples and
  m least loaded samples from previous time slots, and routes its packet to
  that port. Finally, the engine updates its m memory units with the identities
  of the least loaded output queues among the samples."
* **When it applies (§3.2.2, p. 228).** The candidates of each destination are
  "the shortest paths used by ECMP", and the rule decides "whenever more than
  one next hop is available for the destination of a packet". The paper names
  no kind of packet that is exempt: an acknowledgement is a packet to the host
  that sends the data.
* **Per packet and local (§1, p. 226; §3.3, p. 230).** Decisions are
  "independent for each packet", "independent of other packets of the same
  flow", and use no information from other switches.
* **What a queue length counts (§3.2.1, p. 228).** "the queue length does not
  include the packets that are just entering the queue until after they are
  being fully enqueued". §3.2.3 (p. 229): "load sensing based on queue sizes
  allows it to balance out the packet size variances".
* **Parameters (§3.2.3, pp. 228–229; §4, p. 232).** d = 2 and m = 1: "we use
  single engine switches under DRILL(2,1)".
* **Asymmetric networks (§3.4, pp. 230–232).** Paths are symmetric when they
  have equally many hops and corresponding links carry the same pairs of
  leaves (§3.4.1). "same stage links with different capacities" are asymmetric
  (§3.4.3).

The fabrics, the candidate links and the hash are those of
`Proof/Spray/Spec.lean`. Each output queue is a `QueueSpec.Port`.

## Differences from the source

1. **One forwarding engine per switch.** The source allows several, each with
   its own samples and memory (§3.2.1). Its evaluation uses one (§4).
2. **d = 2 and m = 1 only.** They are not configurable.
3. **PFC and credit frames do not choose.** They end at the port that they
   control and never reach the rule. Every other packet chooses, as in the
   source, also acknowledgements and other feedback: they draw samples, wait in
   the same queues, count in their lengths and change the memory. So the
   acknowledgement of a packet can take another path than the packet.
4. **The samples are pseudorandom.** The source says "randomly". Here decision
   `n` of switch `s` hashes `(seed, tag, s, n)`. The two samples are distinct:
   the source says "d out of N", and its Theorem 1 uses the probability `d/N`
   that a given port is sampled, which is exact only for distinct samples. A
   modulus of a 64-bit hash favours small indices by less than `N / 2^64`.
5. **Occupancy is in bytes** (chosen by us). The source names no unit. Bytes
   follow the packet sizes that §3.2.3 mentions. For packets of one size, bytes
   and packets give the same order. A short acknowledgement counts less than a
   data packet.
6. **The packet in service counts** (our reading), with its whole size until its
   last bit has left. The words of the source leave this open. The queue lengths
   that it plots exclude that packet: they are below 1 at the 99.999th
   percentile under 80 % load (§3.2.3, p. 229). They do not say what the choice
   compares. Figure 2 speaks against a choice that ignores the packet in
   service: a busy port with an empty queue would tie with an idle port, and
   the queue lengths of a simple model of one switch then deviate far more than
   most values of the figure for one engine. With our reading that model does
   not reproduce every value of the figure either.
7. **Ties** (chosen by us; the source is silent). The order is first sample,
   second sample, memory, and a later port wins only with strictly fewer bytes.
   The first sample is uniform, so ties are broken at random without a third
   draw. If the memory won ties, an idle switch would send every packet to one
   port.
8. **The memory starts empty** (chosen by us). The first decision compares
   the two samples only.
9. **The memory keeps the chosen port** (our reading). The source says
   "previously least-loaded port" (§1, p. 226), and the chosen port is the least
   loaded of the three. The other reading compares the three again after the
   packet has joined its queue, so the memory could be another port. The memory
   holds the identity of the port. Its length is read again at each decision.
10. **A dropped packet counts as a decision** (chosen by us). The engine chooses
   before the queue admits. A full port does not cause a second choice.
11. **A packet is in its queue at once.** The source gives no time for
   "fully enqueued". Here the next arrival, also one at the same nanosecond,
   sees the packet.
12. **No symmetric components, weights or recovery from link failures**
   (§3.4). The admitted fabrics have one component per destination. A fat tree
   whose links of one stage have different rates is refused.
13. **No reordering buffer at the receiver** (§3.3; the source calls it
   optional). Go-back-N flows are refused. TCP is admitted: the source runs it
   without that buffer.

## Units, ranges and order

Identities, bytes and counters are natural numbers below `2^64`. A port is
named by the switch that it leads to. Time does not enter the rule: the state
of a switch is what the earlier events of that switch left. Events are taken in
the order of the Days event key (`docs/content/docs/design/events.mdx`,
"The key of an event"; `Proof/Fel/Spec.lean`): time, phase, origin node, origin
sequence. At one nanosecond, arrivals (phase 0) come before completions
(phase 1) and service selections (phase 2). An arrival therefore sees neither a
completion nor a selection of its own nanosecond. Two arrivals at one nanosecond
come from different neighbours, because a link delivers one packet at a time.
Those from hosts come first, then those from switches, each in ascending number.
-/

namespace AdaptiveSpec

open RailSpec (Node)
open SpraySpec (Fabric FlowTransport hashWords)

/-! ## Candidate next hops (§3.2.2) -/

/-- The ports of switch `s` that lead up, ascending: the only ports among which
a packet can have a choice. -/
def uplinks : Fabric → Nat → List Nat
  | .fatTree t, s => t.uplinks s
  | .rail asws psws, _ => (List.range psws).map (asws + ·)

/-- The next switches on shortest paths from switch `s` to leaf `dst`,
ascending. Empty at `dst` itself and for a number that names no switch. -/
def nextHops : Fabric → Nat → Nat → List Nat
  | .fatTree t, s, dst =>
    if t.leaves ≤ dst ∨ t.nodes ≤ s ∨ s = dst then []
    else if s < t.leaves then t.uplinks s
    else if s < 2 * t.leaves then
      if t.pod (s - t.leaves) = t.pod dst then [dst] else t.uplinks s
    else [t.down s (t.pod dst)]
  | .rail asws psws, s, dst =>
    if asws ≤ dst ∨ asws + psws ≤ s ∨ s = dst then []
    else if s < asws then uplinks (.rail asws psws) s
    else [dst]

/-! ## The two samples (§3.2.2, "randomly chooses d out of N") -/

/-- Tag of the first sample (`"DRILL_S1"`). -/
def tagFirst : Nat := 0x4452494c4c5f5331

/-- Tag of the second sample (`"DRILL_S2"`). -/
def tagSecond : Nat := 0x4452494c4c5f5332

/-- Two distinct positions below `m ≥ 2` for decision `n` of switch `s`. The
second is drawn from the `m - 1` positions that remain: a draw at or above the
first position moves up by one. -/
def samples (seed s n m : Nat) : Nat × Nat :=
  let i := hashWords seed tagFirst [s, n] % m
  let j := hashWords seed tagSecond [s, n] % (m - 1)
  (i, if j < i then j else j + 1)

/-! ## The choice (§3.2.2, "the current minimum queue occupancy") -/

/-- `b` if it has strictly fewer bytes than `a`, else `a`. -/
def lighter (load : Nat → Nat) (a b : Nat) : Nat :=
  if load b < load a then b else a

/-- The least loaded of the first sample, the second sample and the remembered
port, compared in this order. It is the port of the packet and the new memory. -/
def choose (load : Nat → Nat) (first second : Nat) (memory : Option Nat) : Nat :=
  let best := lighter load first second
  match memory with
  | none => best
  | some r => lighter load best r

/-! ## The switch -/

/-- One switch: the queue of each output port, and the state of its engine. -/
structure Switch where
  id : Nat
  port : Node → QueueSpec.Port
  /-- The one memory unit: the port of the previous decision. -/
  memory : Option Nat
  /-- Decisions made so far. -/
  decisions : Nat

def emptyPort : QueueSpec.Port :=
  { waiting := [], busy := none, ready := false, dropped := 0, departed := 0 }

def Switch.init (id : Nat) : Switch :=
  { id := id, port := fun _ => emptyPort, memory := none, decisions := 0 }

/-- Queue occupancy of the port to switch `n`: its waiting bytes, of all classes
under a discipline with classes, also of a paused class, and the whole size of
the packet in service until its completion event. -/
def Switch.load (sw : Switch) (n : Nat) : Nat :=
  let q := sw.port (.switch n)
  q.depth + (q.busy.map (·.bytes)).getD 0

/-- The port of a packet with candidates `hops`. A single candidate is used
without a decision. No candidate, or a counter without a successor, is an
error (`none`). -/
def Switch.select (sw : Switch) (seed : Nat) (hops : List Nat) : Option (Nat × Switch) :=
  match hops with
  | [] => none
  | [only] => some (only, sw)
  | _ =>
    if sw.decisions + 1 ≥ SeededSpec.word then none
    else
      let (i, j) := samples seed sw.id sw.decisions hops.length
      let out := choose sw.load hops[i]! hops[j]! sw.memory
      some (out, { sw with memory := some out, decisions := sw.decisions + 1 })

/-- Where a packet is going: a host and its leaf. Data of any transport, also a
retransmission, goes to the host that receives the flow. An acknowledgement or
other feedback goes to the host that sends it. The rule does not tell them
apart. -/
structure Target where
  host : Nat
  leaf : Nat
  deriving DecidableEq, Repr

/-- The output port of an arriving packet, and the switch after the decision. -/
def Switch.route (f : Fabric) (seed : Nat) (sw : Switch) (target : Target) : Option (Node × Switch) :=
  if sw.id = target.leaf then some (.host target.host, sw)
  else (sw.select seed (nextHops f sw.id target.leaf)).map fun (n, sw') => (.switch n, sw')

def Switch.setPort (sw : Switch) (out : Node) (q : QueueSpec.Port) : Switch :=
  { sw with port := fun n => if n = out then q else sw.port n }

/-- The events of a switch. -/
inductive Input where
  /-- A packet has arrived. `u` is its ECN draw at the chosen port, and `veto`
  says that PFC refuses it there (`QueueSpec.arrival`). -/
  | arrival (target : Target) (packet : QueueSpec.Packet) (u : Node → Nat) (veto : Node → Bool)
  /-- Port `out` may start its next transmission. -/
  | ready (out : Node)
  /-- Port `out` has sent the last bit of `payload`. -/
  | complete (out : Node) (payload : Nat)

/-- What an event does outside the state. `wake` asks for a `ready` event of
that port at the same nanosecond. -/
inductive Output where
  | arrived (out : Node) (action : QueueSpec.Action) (wake : Bool)
  | started (out : Node) (packet : Option QueueSpec.Packet)
  | completed (out : Node) (wake : Bool)
  deriving DecidableEq

/-- One event. An arriving packet first gets its port. Then that queue admits,
marks or drops it, and the packet keeps the port until it leaves. Service of a
port touches that port alone. `policy` is the admission rule of each port, and
`open_` says which packets a port may send (a paused class may not). `none` is
an error: no route, or a `QueueSpec` error. -/
def Switch.step (f : Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy)
    (open_ : Node → QueueSpec.Packet → Bool) (sw : Switch) : Input → Option (Switch × Output)
  | .arrival target x u veto => do
    let (out, sw') ← sw.route f seed target
    let q := sw.port out
    let (q', action, _) ← QueueSpec.arrival (policy out) q x (u out) (veto out)
    let wake := q.wake true (open_ out) x action
    some (sw'.setPort out { q' with ready := q'.ready || wake }, .arrived out action wake)
  | .ready out => do
    let (q, started) ← (sw.port out).serve (open_ out)
    some (sw.setPort out q, .started out started)
  | .complete out payload => do
    let (q, wake) ← (sw.port out).complete (open_ out) payload
    some (sw.setPort out q, .completed out wake)

/-- A sequence of events in the order of the event key, with all outputs. -/
def Switch.run (f : Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy)
    (open_ : Node → QueueSpec.Packet → Bool) (sw : Switch) :
    List Input → Option (Switch × List Output)
  | [] => some (sw, [])
  | e :: rest => do
    let (sw', o) ← sw.step f seed policy open_ e
    let (last, os) ← sw'.run f seed policy open_ rest
    some (last, o :: os)

/-! ## Admission -/

/-- The cables between two layers of switches, `(lower, upper)`. -/
def stages : Fabric → List (List (Nat × Nat))
  | .fatTree t =>
    [t.cables.filter (·.1 < t.leaves), t.cables.filter (t.leaves ≤ ·.1)]
  | .rail asws psws =>
    [(List.range asws).flatMap fun a => (List.range psws).map fun p => (a, asws + p)]

/-- §3.4.3: the links of one stage have one rate. -/
def uniform (rate : Nat × Nat → Nat) : List (Nat × Nat) → Bool
  | [] => true
  | c :: cs => cs.all (rate · = rate c)

inductive Refusal where
  /-- Links of one stage have different rates. -/
  | unequalRates
  /-- Flow `i` recovers by Go-back-N, which takes reordering for loss. -/
  | goBackN (i : Nat)
  deriving DecidableEq, Repr

/-- `[routing] policy = "Adaptive"` on a fabric that spraying admits, with the
rate of each cable and the transport of each flow that crosses the fabric. It
has no options. -/
def accept (f : Fabric) (rate : Nat × Nat → Nat) (flows : List FlowTransport) :
    Except Refusal Unit :=
  if !(stages f).all (uniform rate) then .error .unequalRates
  else match flows.findIdx? (!SpraySpec.transportAllowedForSpray ·) with
    | some i => .error (.goBackN i)
    | none => .ok ()

/-! ## Facts -/

/-- The two samples are distinct candidates. -/
theorem samples_valid (seed s n m : Nat) (h : 2 ≤ m) :
    (samples seed s n m).1 < m ∧ (samples seed s n m).2 < m ∧
      (samples seed s n m).1 ≠ (samples seed s n m).2 := by
  have hi := Nat.mod_lt (hashWords seed tagFirst [s, n]) (show 0 < m by omega)
  have hj := Nat.mod_lt (hashWords seed tagSecond [s, n]) (show 0 < m - 1 by omega)
  simp only [samples]
  split <;> omega

/-- No sample and no remembered port has fewer bytes than the choice. -/
theorem choose_least (load : Nat → Nat) (a b : Nat) (r : Option Nat) :
    load (choose load a b r) ≤ load a ∧ load (choose load a b r) ≤ load b ∧
      ∀ x ∈ r, load (choose load a b r) ≤ load x := by
  cases r <;> simp only [choose, lighter] <;> (repeat' split) <;> simp <;> omega

/-- The choice is a sample or the remembered port. -/
theorem choose_mem (load : Nat → Nat) (a b : Nat) (r : Option Nat) :
    choose load a b r = a ∨ choose load a b r = b ∨ r = some (choose load a b r) := by
  cases r <;> simp only [choose, lighter] <;> (repeat' split) <;> simp

/-- Every destination that leaves a choice at switch `s` has the same
candidates there. So one memory per engine is also one per set of candidates,
and the remembered port is always a candidate. -/
theorem nextHops_choice (f : Fabric) (s dst : Nat) (h : 1 < (nextHops f s dst).length) :
    nextHops f s dst = uplinks f s := by
  cases f <;> simp only [nextHops, uplinks] at h ⊢ <;> (repeat' split at h) <;> simp_all

/-- The remembered port is an uplink. -/
def Switch.valid (f : Fabric) (sw : Switch) : Prop :=
  ∀ r ∈ sw.memory, r ∈ uplinks f sw.id

theorem init_valid (f : Fabric) (id : Nat) : (Switch.init id).valid f := by
  simp [Switch.valid, Switch.init]

/-- The choice stays among the candidates `hops`. -/
theorem choose_candidate (load : Nat → Nat) (hops : List Nat) (p : Nat × Nat) (r : Option Nat)
    (h1 : p.1 < hops.length) (h2 : p.2 < hops.length) (hr : ∀ x ∈ r, x ∈ hops) :
    choose load hops[p.1]! hops[p.2]! r ∈ hops := by
  rw [getElem!_pos hops _ h1, getElem!_pos hops _ h2]
  rcases choose_mem load hops[p.1] hops[p.2] r with e | e | e
  · rw [e]; exact List.getElem_mem h1
  · rw [e]; exact List.getElem_mem h2
  · exact hr _ e

/-- A chosen port is a candidate, and the switch stays valid. -/
theorem select_valid (f : Fabric) (seed dst n : Nat) (sw sw' : Switch) (hv : sw.valid f)
    (h : sw.select seed (nextHops f sw.id dst) = some (n, sw')) :
    n ∈ nextHops f sw.id dst ∧ sw'.id = sw.id ∧ sw'.port = sw.port ∧ sw'.valid f := by
  have up := nextHops_choice f sw.id dst
  generalize nextHops f sw.id dst = hops at h up ⊢
  match hops, h, up with
  | [only], h, _ =>
    simp only [Switch.select, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, rfl, rfl, hv⟩
  | a :: b :: rest, h, up =>
    have up := up (by simp)
    simp only [Switch.select] at h
    split at h
    · simp at h
    · have two : 2 ≤ (a :: b :: rest).length := by simp
      obtain ⟨hi, hj, -⟩ := samples_valid seed sw.id sw.decisions _ two
      have mem := choose_candidate sw.load (a :: b :: rest) _ sw.memory hi hj
        (fun x hx => up ▸ hv x hx)
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨mem, rfl, rfl, ?_⟩
      rintro r ⟨⟩
      exact up ▸ mem

end AdaptiveSpec
