import Proof.Round.Relation
import Proof.Round.Shipped

/-! # The threads of a run, as histories

The multicore engine runs one thread for each worker, and the calling thread is the coordinator. This file says what one run of all threads is, and
states that the workers then make `Rounds`. There is no schedule in it. Each thread is a call of its translated function, with a history: what it
received and what it sent, each in order. The channels are a relation between the histories (`Arrived`): what a thread received from a sender is a
first part of what this sender sent to it, in the same order. Nothing is said about time, about the order between two senders, or about messages that
were not received. Only runs are covered in which each thread returns `Ok`. That a run ends is not claimed.

`Worker.Thread` is the part of `worker_thread` of [pool.rs](../../../../executor/src/cpu/pool.rs) that a run with `Ok` executes. That function and
the channels are not translated, so this file is where they enter the proofs. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof LocalProof

/-! ## The channels -/

/-- **What the channels deliver.** `got` is what a thread took from a channel, and `sent s` is what the thread `s` put into it. Each message has a
    sender, and the messages of a sender are the first ones that it sent, in order: none is lost before a later one, none comes twice, none is new. -/
def Arrived {S A : Type} [DecidableEq S] (sent : S → List A) (got : List A) : Prop :=
  ∃ marked : List (S × A), marked.map Prod.snd = got ∧ ∀ s, (marked.filter fun a => a.1 = s).map Prod.snd <+: sent s

/-! ## A worker -/

/-- What a worker takes from its two channels: `heard` is the list so far, commands and batches together. Only `next` adds to it. The other calls are
    as in `Links`. -/
structure Hears {T : Type} (L : cpu.rounds.WorkerLinks T) (out : T → List (Usize × cpu.rounds.Batch)) (said : T → List cpu.rounds.RoundReply)
    (heard : T → List cpu.rounds.Inbound) : Prop extends Links L out said where
  next : ∀ {t m t'}, L.next t = ok (some m, t') → heard t' = heard t ++ [m] ∧ out t' = out t ∧ said t' = said t
  now' : ∀ {t n t'}, L.now t = ok (n, t') → heard t' = heard t
  started' : ∀ {t e t'}, L.started t e = ok t' → heard t' = heard t
  ran' : ∀ {t n e k s r t'}, L.ran t n e k s = ok (r, t') → heard t' = heard t
  send' : ∀ {t o b t'}, L.send t o b = ok (true, t') → heard t' = heard t
  reply' : ∀ {t r t'}, L.reply t r = ok (true, t') → heard t' = heard t
  emptied' : ∀ {t b b' t'}, L.emptied t b = ok (b', t') → heard t' = heard t

/-- The history of a worker: what it received, the batches that it sent, each with the worker that it is for, and what it told the coordinator. -/
structure Worker.History (H M : Type) where
  heard : List cpu.rounds.Inbound
  out : List (Usize × cpu.rounds.Batch)
  posted : List (cpu.rounds.Reply (cpu.CpuLp H M))

def Worker.History.commands {H M : Type} (h : Worker.History H M) : List cpu.rounds.Command := h.heard.filterMap fun | .Command c => some c | .Batch _ => none
def Worker.History.batches {H M : Type} (h : Worker.History H M) : List cpu.rounds.Batch := h.heard.filterMap fun | .Batch b => some b | .Command _ => none

variable {H M A T U : Type} (c : Containers H M A) (p : cpu.StaticPlacement) (HPCC S : Bool)

/-- **The thread of worker `w`** of `n` workers, with the LPs `lps`: it opens the worker, reports the least pending time, runs `work` until it returns
    `Ok` with the state `last`, and reports its LPs. The pool picks the flag once, before the loop.
    All LPs share its image. A worker with no LP cannot dispatch an event. -/
def Worker.Thread (L : cpu.rounds.WorkerLinks T) (out : T → List (Usize × cpu.rounds.Batch)) (said : T → List cpu.rounds.RoundReply)
    (heard : T → List cpu.rounds.Inbound) (n w : Usize) (lps : alloc.vec.Vec (cpu.CpuLp H M)) (h : Worker.History H M) (last : cpu.rounds.Worker H M) : Prop :=
  ∃ PORTS opened ready least t t',
    (∀ lp ∈ lps.val, workerPorts lp.transitions.image = ok PORTS) ∧
    cpu.rounds.open_worker c.store.heap c.store.map c.search.ops w n lps = ok (.Ok opened) ∧
    cpu.rounds.least_pending c.store.heap c.store.map c.search.ops opened = ok (least, ready) ∧
    out t = [] ∧ said t = [] ∧ heard t = [] ∧
    cpu.rounds.work HPCC S PORTS c.store.heap c.store.map c.search.ops L { ready with counters := { ready.counters with probes := 0#u64 } } p t = ok (.Ok (), last, t') ∧
    h = ⟨heard t', out t', .Ready w least :: ((said t').map .Round ++
      [.Finished ⟨w, last.lps, { last.counters with envelopes := last.outgoing.envelopes }⟩])⟩

/-! ## The coordinator -/

/-- **The channels and the clock of the coordinator, as far as the proofs need them.** `told` are the commands that it sent so far, each with its worker,
    and `took` are the replies that it received. -/
structure Leads {J : Type} (C : cpu.rounds.CoordinatorLinks U J) (told : U → List (Usize × cpu.rounds.Command)) (took : U → List (cpu.rounds.Reply J)) : Prop where
  command : ∀ {t w a t'}, C.command t w a = ok (true, t') → told t' = told t ++ [(w, a)] ∧ took t' = took t
  next : ∀ {t r t'}, C.next t = ok (some r, t') → told t' = told t ∧ took t' = took t ++ [r]
  now : ∀ {t n t'}, C.now t = ok (n, t') → told t' = told t ∧ took t' = took t
  completed : ∀ {t a b e t'}, C.completed t a b e = ok t' → told t' = told t ∧ took t' = took t

/-- The history of the coordinator: the commands that it sent, and the replies that it received. -/
structure Coordinator.History (H M : Type) where
  told : List (Usize × cpu.rounds.Command)
  took : List (cpu.rounds.Reply (cpu.CpuLp H M))

/-- **The thread of the coordinator** for `n` workers: it starts without a report (`pool::coordinator`), and `coordinate` returns `Ok` with the state `last`.
    `delay` is the least delay of a channel, and `stop` is one after the stop time. -/
def Coordinator.Thread (C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp H M)) (told : U → List (Usize × cpu.rounds.Command))
    (took : U → List (cpu.rounds.Reply (cpu.CpuLp H M))) (n : Usize) (delay : Option U64) (stop : U128) (h : Coordinator.History H M)
    (last : cpu.rounds.Coordinator (cpu.CpuLp H M)) : Prop :=
  ∃ start t t', start.least_ns.val = List.replicate n.val none ∧ start.batches.val = List.replicate n.val 0#u64 ∧ start.replied.val = List.replicate n.val false ∧
    start.round = 0#u64 ∧ start.lps.val = [] ∧ told t = [] ∧ took t = [] ∧
    cpu.rounds.coordinate C start t delay stop = ok (.Ok (), last, t') ∧ h = ⟨told t', took t'⟩

/-! ## A run -/

/-- The number of a worker, as the Rust has it. -/
def number {n : Usize} (w : Fin n.val) : Usize := UScalar.ofNatCore w.val (w.isLt.trans n.hBounds)

/-- **The channels of a run of `n` workers.** A worker has one channel for its commands and one for the batches of all workers, itself included. The
    coordinator has one channel for the replies of all workers. -/
structure Delivered (n : Usize) (h : Fin n.val → Worker.History H M) (k : Coordinator.History H M) : Prop where
  commands : ∀ w, (h w).commands <+: (k.told.filter fun a => a.1.val = w.val).map Prod.snd
  batches : ∀ w, Arrived (fun v => ((h v).out.filter fun a => a.1.val = w.val).map Prod.snd) (h w).batches
  replies : Arrived (fun w => (h w).posted) k.took

/-- What the thread of worker `w` starts with: the placement names it for each of its LPs, and `x n` is the state of the LP and its pending events. -/
def Placed (w : Usize) (lps : alloc.vec.Vec (cpu.CpuLp H M)) (x : Node → Seat) (pin : Node → Nat → Prop) : Prop :=
  ∀ (s : Usize) lp, lps.val[s.val]? = some lp → cpu.rounds.owner_of p lp.node.id = ok (.Ok (w, s)) ∧ (x lp.node).state = lp.transitions ∧
    Lists c lp.futures (x lp.node).events ∧ ∀ q : event.PayloadId, pin lp.node q.val ↔ q ∈ lp.pinned_packets.entries

/-- **The threads make rounds.** All threads of a run return `Ok`, the channels deliver, and each node is an LP of one worker. Then what the workers did
    are the rounds of `Rounds`, from the start `x` to the state `z` that they have at the end. The coordinator has the LPs of all workers, one for each node. -/
def Threads : Prop :=
  ∀ (L : cpu.rounds.WorkerLinks T) (out : T → List (Usize × cpu.rounds.Batch)) (said : T → List cpu.rounds.RoundReply) (heard : T → List cpu.rounds.Inbound)
    (C : cpu.rounds.CoordinatorLinks U (cpu.CpuLp H M)) (told : U → List (Usize × cpu.rounds.Command)) (took : U → List (cpu.rounds.Reply (cpu.CpuLp H M)))
    {n : Usize} {PORTS : Bool} {lps : Fin n.val → alloc.vec.Vec (cpu.CpuLp H M)} {nodes : List Node} {x : Node → Seat} {pin : Node → Nat → Prop} {delay : Option U64} {stop : U128}
    {h : Fin n.val → Worker.History H M} {k : Coordinator.History H M} {ends : Fin n.val → cpu.rounds.Worker H M} {last : cpu.rounds.Coordinator (cpu.CpuLp H M)},
    Pushes c → Hears L out said heard → Leads C told took → stop.val ≤ U64.max →
    (∀ w : Fin n.val, Placed c p (number w) (lps w) x pin) →
    nodes.Perm ((List.finRange n.val).flatMap fun w => (lps w).val.map (·.node)) → Suited HPCC S nodes x →
    (∀ k ∈ nodes, workerPorts (x k).state.image = ok PORTS) →
    (∀ w : Fin n.val, Worker.Thread c p HPCC S L out said heard n (number w) (lps w) (h w) (ends w)) →
    Coordinator.Thread C told took n delay stop k last → Delivered n h k →
    ∃ z : Node → Seat, Rounds c.marks HPCC S nodes pin delay stop x z ∧ (∀ w, Holds c p (ends w) z pin) ∧
      last.lps.val.Perm ((List.finRange n.val).flatMap fun w => (ends w).lps.val) ∧ (last.lps.val.map (·.node)).Perm nodes

end RoundProof
