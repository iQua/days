import Proof.Round.Whole
import Proof.Round.Straight
import Proof.Horizon.Rounds
import Proof.Horizon.Index

/-! # What the shipped loop of a worker has to do

Two statements about the code of one worker, without proofs. Neither speaks of the serial engine or of another worker. `RunRound`: a call of
`run_round` handles the events of each LP before the horizon (`Turns`) and sends the messages. `MergeBatch`: a call of `merge_batch` merges
messages (`Merge`). With them, `Whole.round` and `Whole.merge` are theorems about the shipped code.

The two statements say what the code does, and no more. Equal keys, a table that is not in order or a foreign event do not occur, but the code of
one worker does not show this: `Whole` does. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.SwitchArm (packets)

variable {H M A T : Type} (c : Containers H M A) (p : cpu.StaticPlacement)

/-! ## What a worker has -/

/-- The event list of an LP holds the events `es`, in the order of their keys. Only two timeouts never have the same key: an insert refuses
    this. `Rep` of the serial engine does not fit: it bounds this list by 512 events. -/
def Lists (s : fel.FutureEvents H M) (es : List Event) : Prop :=
  FelProof.Shape (c.store.small c.marks s) ∧ FelProof.Ordered es ∧ (c.store.small c.marks s).contents.Perm es ∧
    ((es.filter fun e => e.kind = .retransmissionTimeout).map Event.key).Nodup

/-- **An assumption about the binary heap of the standard library**: a push that returns has pushed. The contract of the heap (`Store.push`) says
    this for a heap with room. A push without room does not return. -/
def Pushes : Prop := ∀ h a h', c.store.heap.push h a = ok h' → Pushed a (c.store.hs h) (c.store.hs h')

/-- The path choices, the telemetry and the SACK blocks of a batch. -/
def sprayed (b : cpu.rounds.Batch) : List (event.NodeId × spray.SprayPacketChoice) := b.side.elim [] (·.spray.val)
def telemetry (b : cpu.rounds.Batch) : List scalar.hpcc.OutboundHpccInt := b.side.elim [] fun s => match s.feedback with
  | .Int records => records.val
  | .WithSack (records, _) => records.val
def options (b : cpu.rounds.Batch) : List (event.NodeId × event.PayloadId × image.SackReply) := b.side.elim [] fun s => match s.feedback with
  | .Int _ => []
  | .WithSack (_, replies) => replies.val

/-- **What worker `w` has for its LPs**, between two calls: the state and the pending events `x n` of each, the packets that it pinned, and an
    index with the least time of each. Its buffers are empty. -/
structure Holds (w : cpu.rounds.Worker H M) (x : Node → Seat) (pin : Node → Nat → Prop) : Prop where
  lps : ∀ (s : Usize) lp, w.lps.val[s.val]? = some lp → cpu.rounds.owner_of p lp.node.id = ok (.Ok (w.worker, s)) ∧
    (x lp.node).state = lp.transitions ∧ Lists c lp.futures (x lp.node).events ∧ (∀ q : event.PayloadId, pin lp.node q.val ↔ q ∈ lp.pinned_packets.entries) ∧
    (HorizonProof.entries w.index s.val).map (·.1.val) = (x lp.node).events.head?.map (·.key.timeNs)
  index : HorizonProof.Valid w.index ∧ HorizonProof.slots w.index = w.lps.val.length
  buffers : w.buffers.children.val = [] ∧ w.buffers.superseded.val = [] ∧ w.buffers.hpcc.val = []
  outgoing : ∀ b ∈ w.outgoing.batches.val ++ w.outgoing.spare.val, b.envelopes.val = [] ∧ sprayed b = [] ∧ telemetry b = [] ∧ options b = []

/-- The batch carries these messages: the envelopes in this order, and the path choices, the records and the SACK blocks beside them in any order.
    Each record is for the LP that gets its message. -/
def Carries (b : cpu.rounds.Batch) (fs : List Mail) : Prop :=
  b.envelopes.val = fs.map (fun f => ⟨f.event, f.packet⟩) ∧ ((telemetry b).Perm (fs.filterMap Mail.record) ∧ ∀ f ∈ fs, f.Addressed) ∧
    (sprayed b).Perm (fs.filterMap fun f => f.choice.map fun e => (f.event.target, ⟨e.payload, e.value⟩)) ∧
    (options b).Perm (fs.filterMap fun f => f.option.map fun o => (f.event.target, f.event.payload, o))

/-! ## The channels -/

/-- **The channels and the clock of a worker, as far as the proofs need them.** `out` and `said` are what it has sent so far. The hooks for a
    viewer and for counters do nothing in the default run. -/
structure Links (L : cpu.rounds.WorkerLinks T) (out : T → List (Usize × cpu.rounds.Batch)) (said : T → List cpu.rounds.RoundReply) : Prop where
  now : ∀ {t n t'}, L.now t = ok (n, t') → out t' = out t ∧ said t' = said t
  started : ∀ {t e t'}, L.started t e = ok t' → out t' = out t ∧ said t' = said t
  ran : ∀ {t n e k s r t'}, L.ran t n e k s = ok (r, t') → out t' = out t ∧ said t' = said t
  send : ∀ {t o b t'}, L.send t o b = ok (true, t') → out t' = out t ++ [(o, b)] ∧ said t' = said t
  reply : ∀ {t r t'}, L.reply t r = ok (true, t') → out t' = out t ∧ said t' = said t ++ [r]
  /-- An emptied batch keeps only its memory. -/
  emptied : ∀ {t b b' t'}, L.emptied t b = ok (b', t') → b'.envelopes.val = [] ∧ b'.side = b.side ∧ out t' = out t ∧ said t' = said t

/-! ## A round -/

/-- The set has worker `o`. -/
def Has (set : cpu.OwnerSet) (o : Nat) : Prop := match set with
  | .Inline bits => bits.bv.getLsbD o = true
  | .Wide words => ∃ x, words.val[o / 64]? = some x ∧ x.bv.getLsbD (o % 64) = true

/-- The node `i` belongs to worker `o`: the loop looks it up in the placement. -/
def Belongs (i : event.NodeId) (o : Usize) : Prop := ∃ s, cpu.rounds.owner_of p i = ok (.Ok (o, s))

open Classical in
/-- The messages `fs` of all LPs of the worker that go to worker `o`. -/
noncomputable def sentTo (w : cpu.rounds.Worker H M) (fs : Node → List Mail) (o : Usize) : List Mail :=
  (w.lps.val.flatMap fun lp => fs lp.node).filter fun f => Belongs p f.event.target o

/-- **What a worker says after a round**: the batches `bs` and the reply `r`. `fs` are the messages of its LPs, and `z` is what it has now. -/
structure Told (w : cpu.rounds.Worker H M) (horizon : U64) (fs : Node → List Mail) (z : Node → Seat) (bs : List (Usize × cpu.rounds.Batch))
    (r : cpu.rounds.RoundReply) : Prop where
  once : bs.Pairwise fun a b => a.1.val < b.1.val
  form : ∀ b ∈ bs, b.2.round = w.round ∧ b.2.envelopes.val ≠ []
  /-- Each batch has all messages for its owner, and there is a batch for each owner that gets a message. -/
  mails : ∀ b ∈ bs, ∃ gs, Carries b.2 gs ∧ gs.Perm (sentTo p w fs b.1)
  all : ∀ lp ∈ w.lps.val, ∀ f ∈ fs lp.node, ∃ b ∈ bs, Belongs p f.event.target b.1
  /-- The worker checked that no message is before the horizon. -/
  late : ∀ lp ∈ w.lps.val, ∀ f ∈ fs lp.node, horizon.val ≤ f.event.key.time_ns.val
  reply : r.round = w.round ∧ r.worker.val = w.worker.val % 2 ^ 32 ∧ ∀ o, Has r.owners o ↔ ∃ b ∈ bs, b.1.val = o
  /-- The least time of what is pending here or was sent. -/
  least : match r.least_ns with
    | none => ∀ lp ∈ w.lps.val, (z lp.node).events = [] ∧ fs lp.node = []
    | some t => (∀ lp ∈ w.lps.val, (∀ e ∈ (z lp.node).events, t.val ≤ e.key.timeNs) ∧ ∀ f ∈ fs lp.node, t.val ≤ f.event.key.time_ns.val) ∧
        ∃ lp ∈ w.lps.val, (∃ e ∈ (z lp.node).events, e.key.timeNs = t.val) ∨ ∃ f ∈ fs lp.node, f.event.key.time_ns.val = t.val

/-- What a round does not change. -/
def Stays (w w' : cpu.rounds.Worker H M) : Prop :=
  w'.worker = w.worker ∧ w'.lps.val.map (·.node) = w.lps.val.map (·.node) ∧ w'.outgoing.batches.val.length = w.outgoing.batches.val.length ∧ w'.early = w.early

/-- **What a run with HPCC needs for its records**, at the LPs `ns` with the states and events `x`: no spraying, no route comes back to an LP, and each event
    is for its LP. Then a record always leaves together with a message. Without it a record can stay behind in a batch that is not sent. -/
def Suited (HPCC S : Bool) (ns : List Node) (x : Node → Seat) : Prop :=
  HPCC = true → S = false ∧ ∀ n ∈ ns, Straight (x n).state.image ∧ ∀ e ∈ (x n).events, e.target = n.id.val

/-- **A round of a worker.** `HPCC` and `S` are the flags for HPCC and spraying. -/
def RunRound (HPCC S PORTS : Bool) : Prop :=
  ∀ (L : cpu.rounds.WorkerLinks T) (out : T → List (Usize × cpu.rounds.Batch)) (said : T → List cpu.rounds.RoundReply)
    {w w' : cpu.rounds.Worker H M} {x : Node → Seat} {pin : Node → Nat → Prop} {horizon : U64} {t t' : T},
    Pushes c → Links L out said → Holds c p w x pin → Suited HPCC S (w.lps.val.map (·.node)) x →
    cpu.rounds.run_round HPCC S PORTS c.store.heap c.store.map c.search.ops L w horizon p t = ok (.Ok (), w', t') →
    ∃ (z : Node → Seat) (fs : Node → List Mail) (bs : List (Usize × cpu.rounds.Batch)) (r : cpu.rounds.RoundReply),
      (∀ lp ∈ w.lps.val, Turns c.marks HPCC S (flag HPCC (x lp.node).state) PORTS horizon.val (pin lp.node) lp.node (x lp.node) (fs lp.node) (z lp.node)) ∧
      Holds c p w' z pin ∧ out t' = out t ++ bs ∧ said t' = said t ++ [r] ∧ Told p w horizon fs z bs r ∧
      Stays w w' ∧ w'.past_ns = some horizon ∧ w'.round.val = w.round.val + 1 ∧ w'.merged = 0#u64 ∧ w'.command = none

/-- **A worker merges a batch.** -/
def MergeBatch (HPCC S PORTS : Bool) : Prop :=
  ∀ (L : cpu.rounds.WorkerLinks T) (out : T → List (Usize × cpu.rounds.Batch)) (said : T → List cpu.rounds.RoundReply)
    {w w' : cpu.rounds.Worker H M} {x : Node → Seat} {pin : Node → Nat → Prop} {b : cpu.rounds.Batch} {fs : List Mail} {past : U64} {t t' : T},
    Pushes c → Links L out said → Holds c p w x pin → Carries b fs → (S = false → sprayed b = []) → (HPCC = false → telemetry b = []) →
    (PORTS = false → w.lps.val ≠ [] → options b = []) →
    cpu.rounds.merge_batch HPCC S PORTS c.store.heap c.store.map c.search.ops L w b past p t = ok (.Ok (), w', t') →
    ∃ z : Node → Seat, (∀ lp ∈ w.lps.val, Merge c.marks lp.node (fs.filter fun f => f.event.target = lp.node.id) (x lp.node) (z lp.node)) ∧
      Holds c p w' z pin ∧ out t' = out t ∧ said t' = said t ∧ (∀ f ∈ fs, ∃ lp ∈ w.lps.val, lp.node.id = f.event.target) ∧
      Stays w w' ∧ w'.past_ns = w.past_ns ∧ w'.round = w.round ∧ w'.merged.val = w.merged.val + 1 ∧ w'.command = w.command

end RoundProof
