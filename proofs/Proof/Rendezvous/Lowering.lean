import Proof.Rendezvous.Spec

/-!
# The stages of a whole collective

`Spec.lean` says what a task of one connection waits for. This file puts these lists together for
all messages of a collective, and adds no rule. It uses only `connections`, `messages`,
`messageOf`, `needs`, `deliveryNeeds`, `completionNeeds`, `tasks` and `Task.bytes`: where a message
waited for another message, it now waits for what the specification puts in its place.
-/

namespace RendezvousSpec

open CollectiveSpec (Stage)

/-- The messages of a collective in the order of its stages, and what each of them waits for: the
entry, messages that must be acknowledged to its sender, and messages that must be delivered to
its sender. -/
structure Exchange where
  stages : List Stage
  crosses : Nat → Nat → Bool
  entry : Nat → Bool
  acked : Nat → List Nat
  delivered : Nat → List Nat

/-- One stage of the lowered collective: a message inside a server, or a task of connection `k`. -/
inductive Atom
  | message (i : Nat)
  | chunk (k : Nat) (t : Task)
  deriving DecidableEq, Repr

def Task.index : Task → Nat
  | .cts i | .data i | .copy i => i

namespace Exchange

variable (c : Config) (D : Exchange)

def lines : List Connection := connections D.crosses D.stages

def line (k : Nat) : Connection := D.lines.getD k ⟨0, 0, 0⟩

/-- The messages of a connection, each with its place in the collective. -/
def members (l : Connection) : List (Stage × Nat) :=
  D.stages.zipIdx.filter fun s => decide (connectionOf s.1 = l)

def sizes (k : Nat) : List Nat := (messages D.stages (D.line k)).map (·.bytes)

/-- The place in the collective of message `m` of connection `k`. -/
def global (k m : Nat) : Nat := ((D.members (D.line k)).map (·.2)).getD m 0

/-- The connection of message `i` and its place among the messages of this connection. -/
def place (i : Nat) : Option (Nat × Nat) :=
  match D.stages[i]? with
  | none => none
  | some s =>
    if D.crosses s.pos.rank s.target then
      some (D.lines.idxOf (connectionOf s), (messages (D.stages.take i) (connectionOf s)).length)
    else none

end Exchange

/-- The stages of connection `k` that must be finished at the host itself. -/
def Needs.own (k : Nat) (n : Needs) : List Atom :=
  n.acked.map (fun i => .chunk k (.data i)) ++ n.copied.map (fun i => .chunk k (.copy i))

/-- The stages of connection `k` that must be delivered to the host. -/
def Needs.incoming (k : Nat) (n : Needs) : List Atom :=
  n.granted.map (fun i => .chunk k (.cts i)) ++ n.delivered.map (fun i => .chunk k (.data i))

namespace Exchange

variable (c : Config) (D : Exchange)

/-- What takes the place of "message `i` is acknowledged to its sender". -/
def completion (i : Nat) : Needs × Option Nat :=
  match D.place i with
  | none => ({}, none)
  | some (k, m) => (completionNeeds c (D.sizes k) m, some k)

/-- What takes the place of "message `i` is delivered to its receiver". -/
def delivery (i : Nat) : Needs × Option Nat :=
  match D.place i with
  | none => ({}, none)
  | some (k, m) => (deliveryNeeds c (D.sizes k) m, some k)

def ackedOwn (i : Nat) : List Atom :=
  match D.completion c i with
  | (_, none) => [.message i]
  | (n, some k) => n.own k

def deliveredOwn (i : Nat) : List Atom :=
  match D.delivery c i with
  | (_, none) => []
  | (n, some k) => n.own k

def deliveredIncoming (i : Nat) : List Atom :=
  match D.delivery c i with
  | (_, none) => [.message i]
  | (n, some k) => n.incoming k

/-- What message `i` waits for by the rules of its collective. -/
def gateOwn (i : Nat) : List Atom :=
  (D.acked i).flatMap (D.ackedOwn c) ++ (D.delivered i).flatMap (D.deliveredOwn c)

def gateIncoming (i : Nat) : List Atom := (D.delivered i).flatMap (D.deliveredIncoming c)

end Exchange

/-- A stage of the lowered collective. -/
structure Out where
  atom : Atom
  message : Nat
  source : Nat
  target : Nat
  bytes : Nat
  entry : Bool
  own : List Atom
  incoming : List Atom

namespace Exchange

variable (c : Config) (D : Exchange)

/-- Message `i`, inside a server. -/
def inside (s : Stage × Nat) : Out :=
  ⟨.message s.2, s.2, s.1.pos.rank, s.1.target, s.1.bytes, D.entry s.2, D.gateOwn c s.2,
    D.gateIncoming c s.2⟩

/-- The messages whose rules task `t` of connection `k` has to follow. -/
def followed (k : Nat) (t : Task) : List Nat := (needs c (D.sizes k) t).messages.map (D.global k)

def ends (k : Nat) : Task → Nat × Nat
  | .cts _ => ((D.line k).target, (D.line k).source)
  | .data _ => ((D.line k).source, (D.line k).target)
  | .copy _ => ((D.line k).target, (D.line k).target)

/-- Task `t` of connection `k`. -/
def task (k : Nat) (t : Task) : Out :=
  { atom := .chunk k t
    message := D.global k (messageOf c (D.sizes k) t.index)
    source := (D.ends k t).1
    target := (D.ends k t).2
    bytes := t.bytes c (D.sizes k)
    entry := (needs c (D.sizes k) t).enter || (D.followed c k t).any D.entry
    own := (needs c (D.sizes k) t).own k ++ (D.followed c k t).flatMap (D.gateOwn c)
    incoming := (needs c (D.sizes k) t).incoming k ++
      (D.followed c k t).flatMap (D.gateIncoming c) }

def insides : List Out :=
  (D.stages.zipIdx.filter fun s => !D.crosses s.1.pos.rank s.1.target).map (D.inside c)

/-- The stages that take the place of the messages. -/
def outs : List Out :=
  D.insides c ++ (List.range D.lines.length).flatMap fun k =>
    (tasks c (D.sizes k)).map (D.task c k)

/-- The bytes that a stage delivers. -/
def weight : Atom → Nat
  | .message i => (D.stages[i]?.map (·.bytes)).getD 0
  | .chunk k t => t.bytes c (D.sizes k)

/-- The stage is one of `outs`. -/
def Known : Atom → Prop
  | .message i => ∃ s, D.stages[i]? = some s ∧ D.crosses s.pos.rank s.target = false
  | .chunk k t => k < D.lines.length ∧ t.index < total c (D.sizes k)

end Exchange

end RendezvousSpec
