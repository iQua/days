import Proof.Dispatch.OnSpec.PfcReadyPort

/-! # A ready event with no contender

Spending the token clears the reservation. A round-robin call with
a nonempty eligible list would have returned a winner, just as the
other three disciplines would have done. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

structure Spent (via : HostArm.Paths) (v w : View) (events : List DaysExecutor.Event) : Prop where
  idle : v.committedService = []
  choice : (disciplined via).pick v.privateState.rest v.serviceQueue v.privateState.waiting = none
  ids : w.serviceQueue = v.serviceQueue
  waits : w.privateState.waiting = v.privateState.waiting
  free : w.committedService = []
  ready : w.privateState.wake = false
  rest : w.privateState.rest = v.privateState.rest
  tally : w.privateState.departed = v.privateState.departed
  cursor : w.privateState.cursor = v.privateState.cursor
  silent : events = []

def spend (st : State) (n : Node) : State :=
  { st with base := st.base.setPort n { st.base.port n with ready := false } }

variable {via : HostArm.Paths} {v w : View} {q : image.SwitchQueueState}
    {st : State} {n : Node} {events : List DaysExecutor.Event}

theorem Spent.matches (idle : Spent via v w events) (read : Reads st via n q v)
    (one : v.privateState.rest.queues = [q]) (cursor : st.cursor = v.privateState.cursor) :
    Matches (spend st n) via n w := by
  refine ⟨?_, ⟨q, idle.rest ▸ one, ?_, read.controllers, read.cells⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [spend, AdaptiveSpec.Switch.setPort, ↓reduceIte, read.port, read.traffic,
      sizes, lengthsOf, same_packets, List.Perm.refl]
  · simp only [spend, read.traffic, waiting, copies, idle.ids, idle.waits, idle.rest]
  · simp only [spend, AdaptiveSpec.Switch.setPort, ↓reduceIte, read.port, service_size,
      idle.idle, idle.free]; rfl
  · simp only [spend, AdaptiveSpec.Switch.setPort, ↓reduceIte, idle.ready]
  · simp only [spend, AdaptiveSpec.Switch.setPort, ↓reduceIte, read.port, idle.rest]; rfl
  · simp only [spend, AdaptiveSpec.Switch.setPort, ↓reduceIte, read.port, idle.tally]; rfl
  · exact cursor.trans idle.cursor.symm

theorem idle_step {a : Raw} (f : SpraySpec.Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy)
    (site : Site) (idle : Spent via v w events) (read : Reads st via n q v)
    (one : v.privateState.rest.queues = [q]) (cursor : st.cursor = v.privateState.cursor)
    (names : Identified v) (order : InOrder v.privateState.rest v.privateState.waiting)
    (answer : RoundAnswer q v.privateState.rest v.privateState.waiting)
    (credit : onCredit v.privateState.rest = false) :
    ∃ after, st.step f seed policy site (.ready (wire a false) n none) =
        some (after, ⟨n, some (.started n none), none, events⟩) ∧
      Matches after via n w ∧ DifferentPort st after n ∧
      after.base.memory = st.base.memory ∧ after.base.decisions = st.base.decisions := by
  refine ⟨_, ?_, idle.matches read one cursor, fun m apart => ?_, rfl, rfl⟩
  · have none' := read.no_contenders one names order answer credit idle.choice
    have free : (st.base.port n).busy = none := by rw [read.port, queue, idle.idle]; rfl
    have first (xs : List QueueSpec.Packet) : QueueSpec.first (fun _ => false) xs = none := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [QueueSpec.first, ih]
    simp only [AdaptivePfcSpec.State.step, AdaptiveSpec.Switch.step, QueueSpec.Port.serve, free,
      Option.any_none, first, Option.bind_eq_bind, Option.bind_some, none', ↓reduceIte, idle.silent, spend]
  · simp [spend, AdaptiveSpec.Switch.setPort, apart]

end DispatchProof.OnSpec.Adaptive.Pause
