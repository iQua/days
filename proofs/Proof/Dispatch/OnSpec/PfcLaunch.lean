import Proof.Dispatch.OnSpec.PfcIdle

/-! # A ready call as seen by the selected port

Keep the exact position, service, child batch and confirmation of
publication. In the single-port layout the publication test always
keeps the local proposal. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptiveProof.Publication (publishPlan single_queue)

structure Transmission where
  index : Nat
  time : Option Nat
  descriptor : image.PacketDescriptor
  service : Service
  due : U64
  arrival : U64
  next : U64
  control : Option Recorded

variable {H M A Y : Type} {r : Setting H M A Y}

/-- The queue carries the old CE bit. The departure policy can set it
    on the selected packet before the two service events are made. -/
noncomputable def serviceBit (via : HostArm.Paths) (v : View) (a : Raw) (j i id : Nat) : Bool :=
  v.marked.contains id || marksLeaving (disciplined via) v.privateState.rest
    v.privateState.waiting i a ⟨BitVec.ofNat _ j⟩

/-- The batch is the actual result. The last field uses the queue at
    the local output after service, inserted at its physical index. -/
structure Launched (r : Setting H M A Y) (qs : List image.SwitchQueueState) (j : Nat) (v w : View) (a : Raw)
    (seq : U64) (events : List DaysExecutor.Event) (b : Transmission) : Prop where
  idle : v.committedService = []
  unique : v.serviceQueue.Nodup
  pick : (disciplined (HostArm.pathsOf r.values.chosen)).pick v.privateState.rest v.serviceQueue
    v.privateState.waiting = some b.index
  atIndex : v.serviceQueue[b.index]? = some b.service.payload.val
  packet : v.privateState.waiting[b.index]? = some (some (b.time, b.descriptor))
  owed : (switched (HostArm.pathsOf r.values.chosen)).owes v.privateState.rest v.privateState.waiting b.index a
  parent : b.service.parent = a
  source : b.service.link.source = a.target
  lane : (r.image.packetIdentity b.service.payload.val).kind.deliveryLane = some .service
  bytes : b.service.bytes = b.descriptor.size_bytes
  path : wayOut (HostArm.pathsOf r.values.chosen b.descriptor.id) v.privateState.rest b.descriptor =
    some (b.service.link, b.service.target)
  marked : serviceBit (HostArm.pathsOf r.values.chosen) v a j b.index b.service.payload.val = b.service.marked
  sent : ∃ before last out, Batch a seq noChildren b.control.toList b.service.seq before ∧
    Sent b.service before b.due b.arrival b.next last out
  children : events = (b.control.toList ++ servicePair b.service b.due b.arrival b.next).map Recorded.wire
  busy : w.committedService = [b.service.payload.val]
  sentCopy : w.privateState.serving = [some (b.time, b.descriptor)]
  ids : w.serviceQueue = v.serviceQueue.eraseIdx b.index
  waits : w.privateState.waiting = v.privateState.waiting.eraseIdx b.index
  ready : w.privateState.wake = false
  installed : w.privateState.rest = r.port.start .switch v.privateState.rest v.privateState.waiting b.index a
  tally : w.privateState.departed = v.privateState.departed
  cursor : w.privateState.cursor = b.service.seq.val + 2
  publication : let via := HostArm.pathsOf r.values.chosen
    let k := v.privateState.rest
    let line := v.privateState.waiting
    ∀ u plan, w.privateState.rest.queues = [u] → proposal via k line b.index a = plan →
      (disciplined via).sends k line b.index a seq = frameOf k.net plan a seq →
      b.control = (frameOf k.net (publishPlan (qs.set j u) plan) a seq).map (·.1) ∧
        (Routing.adaptive k.net = true → b.control.isSome = (publishPlan (qs.set j u) plan).isSome)

def Woke (r : Setting H M A Y) (s : View) (j : Nat) (a : Raw) (seq : U64)
    (res : TransitionResult Rows .switch) : Prop :=
  let v := localAt s j
  let w := localAt res.nextState j
  Spent (HostArm.pathsOf r.values.chosen) v w res.children ∨
    ∃ b, Launched r s.privateState.rest.queues j v w a seq res.children b

variable {s : View} {a : Raw} {m : Bool} {seq : U64} {res : TransitionResult Rows .switch}
    {id slot : Nat} {rows : List Recorded} {req : Option scalar.SupersededTimer} {h : model.TransitionHandler}

theorem woke_one (one : ∃ q, s.privateState.rest.queues = [q]) (single : s.privateState.layout = none)
    (call : Serves r.image r.port h (⟨id, .switch, slot⟩ : NodeDescriptor) a m s seq rows req res) :
    Woke r s 0 a seq res := by
  obtain ⟨p, ids, marks, _, _, _, _, _, _, rfl, unique, _, _, move⟩ := (Serves.one single).mp call
  have layout : p.layout = none := single
  dsimp only [Woke]
  rw [local_one single]
  split at move
  · rename_i no
    obtain ⟨_, result⟩ := move
    have after : res.nextState.privateState.layout = none := by
      rw [result]; simp only [idleFrame, Private.spend, layout]; exact layout
    rw [local_one after, result]
    left
    simp only [idleFrame, Private.spend, Private.occupied, layout]
    exact ⟨rfl, no, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i i pick
  obtain ⟨service, due, arr, next, leaves, _, _, result⟩ := move
  obtain ⟨time, d, wait, bytes, path⟩ := leaves.packet
  have after : res.nextState.privateState.layout = none := by rw [result]; exact layout
  rw [local_one after]
  let c := r.port.ahead .switch p.rest p.waiting i a seq
  let b : Transmission := ⟨i, time, d, service, due, arr, next, c⟩
  have owes : (switched (HostArm.pathsOf r.values.chosen)).owes p.rest p.waiting i a := by
    rw [← leaves.parent]; exact leaves.handed.2.2
  subst res
  refine .inr ⟨b, rfl, unique, pick, leaves.at', wait, owes, leaves.parent,
    leaves.routed.source.trans (congrArg (·.target) leaves.parent), leaves.routed.lane, bytes, path, leaves.marked, leaves.sent,
    rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [serveFrame, Private.engage, layout]; rfl
  · simp only [serveFrame, wait, Option.toList_some]; rfl
  · intro via k line u plan written prop sends
    have confirmed : Confirmed via k (r.port.start .switch k line i a) line i a c := leaves.confirmed
    change (r.port.start .switch k line i a).queues = [u] at written
    change c = _ ∧ (Routing.adaptive k.net = true → c.isSome = _)
    obtain ⟨q, one⟩ := one
    rw [one]
    change c = (frameOf k.net (publishPlan [u] plan) a seq).map (·.1) ∧
      (Routing.adaptive k.net = true → c.isSome = (publishPlan [u] plan).isSome)
    refine ⟨?_, fun on => ?_⟩
    · rw [single_queue (by simp), ← sends]; rfl
    · have yes := confirmed on
      rw [written, prop] at yes
      exact yes

end DispatchProof.OnSpec.Adaptive.Pause
