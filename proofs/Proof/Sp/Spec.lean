import LeanGuard.Days.Sp.Semantics
import LeanGuard.Days.Semantics

/-!
# Strict priority at one Days switch egress

[RFC 4594 §1.4.1.1](https://www.rfc-editor.org/rfc/rfc4594.html#section-1.4.1.1)
defines priority queuing by selecting from the highest occupied priority.
A transmission already in progress finishes first. IEEE Std 802.1Qbb-2011
§§8.6.8 and 36.1.3.2 supply the per-priority inhibition rule.

Days sources are `docs/content/docs/components/schedulers.mdx`,
`configuration/switches.mdx`, `configuration/l2.mdx` and
`verification/leanguard.mdx` (“Days WFQ and SP rows”). The independent
reference `LeanGuard.Days.Sp.Semantics` appends arrivals and applies
`bestQueued` to the eligible backlog. The checkpoint class restriction
is documented in days-gpu `evidence/proof/coverage/M4/reachability/README.md`.
For the generic feedback suffix see `Proof.Pfc.Scope`.

## Differences from the standard

* A static table maps flow number modulo class count to a natural
  priority. Larger values win. Equal values share one FIFO even across
  different classes. An imported FIFO starts in the supplied order.
* Each packet also has a physical PFC class. Eligibility is evaluated at
  service time, independently of service priority. A wake reserves an
  opportunity. It carries no choice of winner. XOFF and XON are edges,
  without quanta or expiry. No fairness or starvation bound is assumed.
* Checkpoint rows, integer nanoseconds, and the scheduler identifier
  belong to Days. The SP row lacks a packet kind. A monitored reverse
  egress on a split flow must be reserved for the feedback class.
  CNP and RoCE ACK/NACK use that class. Generic feedback and TCP ACK
  use the data class. An unmonitored row has no physical class or rate.

Queue policy decides whether a packet enters. Credit flow control can
withhold a grant for the head. Neither changes the order within a band.
-/

namespace SpSpec

open LeanGuard.Days.Semantics

def priority (table : List Nat) (flow : Nat) : Nat :=
  table.getD (flow % table.length) 0

variable {α : Type} (level : α → Nat)

/-- One FIFO per service priority, including packets currently paused. -/
def band (n : Nat) (q : List α) : List α :=
  q.filter fun p => level p == n

/-- The physical representation of the priority FIFOs. -/
def Ordered (q : List α) : Prop :=
  q.Pairwise fun p r => level r ≤ level p

def Represents (physical history : List α) : Prop :=
  Ordered level physical ∧ ∀ n, band level n physical = band level n history

/-- The new packet is behind every packet in its own or a higher band. -/
def rank (q : List α) (p : α) : Nat :=
  (q.filter fun r => decide (level p ≤ level r)).length

def enqueue (history : List α) (p : α) (kept : Bool) : List α :=
  if kept then history ++ [p] else history

/-- Highest occupied eligible band, using 0 for the empty case. -/
def highest (allowed : α → Bool) (q : List α) : Nat :=
  ((q.filter allowed).map level).foldr Nat.max 0

/-- The first eligible member of the winning FIFO, if any. -/
def select (allowed : α → Bool) (q : List α) : Option α :=
  (band level (highest level allowed q) q).find? allowed

/-- A successful start consumes only the selected occurrence. -/
def remaining (allowed : α → Bool) (q : List α) : List α :=
  q.eraseP fun p => allowed p && level p == highest level allowed q

/-- A split flow may use a monitored reverse egress for feedback only.
The declarations cover all potential forward data. Each generic packet
adds its still selectable suffix. A packet in service already passed
selection and has a separate obligation. -/
def reserved (data feedback : Nat) (forward : List Nat) (generic : List Nat)
    (hop link : Nat) (serving : Option Nat) : Prop :=
  data = feedback ∨
    (link ∉ forward ∧ (∀ first ∈ generic, hop < first) ∧
      ∀ c ∈ serving, c = feedback)

/-- Semantic identity of a projected packet row. Initial rows use the
same packet data as live rows and omit the event key at serialization. -/
def schedulerId (node slot : Nat) : Nat := node * 2 ^ 32 + slot

def row (table : List Nat) (p : Packet) (physicalClass : Nat) :
    LeanGuard.Days.Sp.Semantics.QueuedPacket :=
  ⟨(p.flow, p.id), packetClass p table.length, priority table p.flow,
    p.sizeBytes, physicalClass⟩

/-- The SP stream sees only aggregate changes in inhibition. -/
def edge (before after : List Nat) : Option LeanGuard.Days.Sp.Semantics.Kind :=
  match before, after with
  | [], _ :: _ => some .pause
  | _ :: _, [] => some .resume
  | _, _ => none

end SpSpec
