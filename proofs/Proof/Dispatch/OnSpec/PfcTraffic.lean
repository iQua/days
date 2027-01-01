import Proof.Dispatch.OnSpec.PfcCells
import Proof.Dispatch.OnSpec.Depth

/-! # What waits on a physical output

The discipline reads the physical queue. The adaptive comparison counts
all bytes there, even when the first eligible packet is further back.
Both views below use the same indexed copies as the dispatch body. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm SwitchReady Assembly
open PfcControl.SwitchRole (Traffic)
open AdaptivePfcSpec (Holders)

abbrev View := RoleState Rows .switch
abbrev Copies := List (Nat × Seen)

def copies (v : View) : Copies := v.serviceQueue.zip v.privateState.waiting

def packet (q : image.SwitchQueueState) (marks : List Nat) (c : Nat × Seen) : QueueSpec.Packet :=
  ⟨c.1, sizeOfCopy c.2, c.2.any fun x => (QueueRole.onEntry q.drop_mark x.2).capable,
    marks.contains c.1⟩

def queue (q : image.SwitchQueueState) (v : View) : QueueSpec.Port :=
  ⟨(copies v).map (packet q v.marked),
    v.committedService.head?.map fun id =>
      packet q v.marked (id, v.privateState.serving.head?.join),
    v.privateState.wake, v.privateState.rest.dropped.val, v.privateState.departed⟩

/-- The link by which this copy arrived. The dispatcher can recover
    it from the incoming prefix even before committing an egress. -/
def incoming (via : HostArm.Paths) (net : image.SimulationImage) (q : image.SwitchQueueState)
    (d : image.PacketDescriptor) : Option Nat :=
  (q.egress_link.bind fun id => (HostArm.linkOf net id).bind fun l =>
    (HostArm.flowOf net d.flow).bind fun f =>
      SwitchArrive.enteredOver net (via d.id) l.source (some id) f d.kind).map UScalar.val

/-- At service the egress is a noninitial link of the committed path. -/
def Along (via : HostArm.Paths) (net : image.SimulationImage) (q : image.SwitchQueueState)
    (d : image.PacketDescriptor) : Prop :=
  ∃ id l path, q.egress_link = some id ∧ HostArm.linkOf net id = some l ∧ via d.id = some path ∧
    let xs := SprayProof.decodedLinks path
    0 < xs.idxOf id ∧ xs.idxOf id < xs.length

def traffic (via : HostArm.Paths) (net : image.SimulationImage) (q : image.SwitchQueueState)
    (c : Nat × Seen) : Traffic :=
  ⟨c.1, (c.2.map fun x => x.2.flow.val).getD 0, sizeOfCopy c.2, HostArm.seenClass net c.2,
    c.2.bind fun x => incoming via net q x.2⟩

def waiting (via : HostArm.Paths) (q : image.SwitchQueueState) (v : View) : List Traffic :=
  (copies v).map (traffic via v.privateState.rest.net q)

variable {q : image.SwitchQueueState} {v : View} {via : HostArm.Paths} {k : Kept}
    {d : image.PacketDescriptor} {id : Nat} {t : Option Nat} {j : Nat}

theorem packet_size (q : image.SwitchQueueState) (marks : List Nat) (c : Nat × Seen) :
    (packet q marks c).bytes = sizeOfCopy c.2 := rfl

theorem same_waiters (via : HostArm.Paths) (q : image.SwitchQueueState) (v : View) :
    (waiting via q v).map Traffic.waiter =
      HostArm.queuedAs v.privateState.rest.net v.serviceQueue v.privateState.waiting := by
  rw [waiting, List.map_map]
  rfl

theorem same_packets (via : HostArm.Paths) (q : image.SwitchQueueState) (v : View) :
    (waiting via q v).map (fun t => (t.payload, t.bytes)) =
      (queue q v).waiting.map (fun x => (x.payload, x.bytes)) := by
  simp only [waiting, queue, List.map_map]
  rfl

theorem zipped {ids : List Nat} {line : List Seen} (len : line.length = ids.length) :
    (ids.zip line).map Prod.fst = ids ∧ (ids.zip line).map Prod.snd = line := by
  induction ids generalizing line with
  | nil => cases line <;> simp_all
  | cons a ids ih =>
    cases line with
    | nil => simp at len
    | cons s line =>
      have rec' := ih (Nat.succ.inj len)
      simp [rec'.1, rec'.2]

theorem lengths (len : v.privateState.waiting.length = v.serviceQueue.length) :
    (queue q v).waiting.length = v.serviceQueue.length ∧
    (queue q v).depth = volume v.privateState.waiting ∧
    (waiting via q v).map Traffic.payload = v.serviceQueue := by
  obtain ⟨ids, vals⟩ := zipped len
  refine ⟨by simp [queue, copies, len], ?_, ?_⟩
  · simp only [QueueSpec.Port.depth, queue, copies, List.map_map]
    change ((v.serviceQueue.zip v.privateState.waiting).map (sizeOfCopy ∘ Prod.snd)).sum = _
    rw [← List.map_map, vals]
    rfl
  · rw [waiting, List.map_map]
    exact ids

theorem no_holders (q : image.SwitchQueueState) (absent : pfcOf q.pfc = none) :
    held q = fun _ => [] := by rw [held, absent]; rfl

theorem opens_traffic (one : k.queues = [q]) (via : HostArm.Paths) (id : Nat)
    (stamp : Option Nat) (d : image.PacketDescriptor) :
    (held q).opens (traffic via k.net q (id, some (stamp, d))).priority = unpaused k d := by
  simp only [traffic, HostArm.seenClass, Option.bind_some, held, unpaused, one]
  cases pfcOf q.pfc with
  | none => rfl
  | some p =>
    cases flowAt k.net d.flow with
    | none =>
      change (controllers p.paused_by_controller).opens 8 = true
      rw [opens, openAt, List.getElem?_eq_none (by simp)]
      rfl
    | some f => exact opens _ _

theorem physical {f : image.FlowDescriptor} {l : event.LinkId} {i : Usize}
    {prior : Option event.LinkId} {net : image.SimulationImage}
    (flow : HostArm.flowOf net d.flow = some f) (out : q.egress_link = some l)
    (step : SwitchReady.laneOf net (via d.id) l d = some (i, prior))
    (path : Along via net q d) :
    traffic via net q (id, some (t, d)) =
      ⟨id, d.flow.val, d.size_bytes.val, i.val, prior.map UScalar.val⟩ := by
  have read : flowAt net d.flow = some f := flow
  have priority : i.val = PfcControl.Admission.packetClass f d.kind := by
    unfold SwitchReady.laneOf at step
    rw [flow] at step
    obtain ⟨x, hit, eq⟩ := Option.map_eq_some_iff.mp step
    cases (Prod.mk.inj eq).1
    exact SwitchArrive.lane_value hit
  obtain ⟨id', edge, path, eg, known, found, pos, inside⟩ := path
  cases Option.some.inj (eg.symm.trans out)
  have saved : SwitchArrive.enteredOver net (via d.id) edge.source (some l) f d.kind = prior := by
    rw [SwitchReady.laneOf, flow, Option.bind_some, found] at step
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp step
    unfold SwitchArrive.enteredOver
    rw [found]
    simp only [SprayProof.decodedLinks] at pos inside
    simpa only [pos, inside, Nat.ne_of_gt pos, Nat.ne_of_lt inside, false_or, true_and, ↓reduceIte]
      using (Prod.mk.inj eq).2
  simp only [traffic, sizeOfCopy, incoming, out, Option.bind_some, known, flow, saved,
    HostArm.seenClass, read, priority, Option.map_some, Option.getD_some]

end DispatchProof.OnSpec.Adaptive.Pause
