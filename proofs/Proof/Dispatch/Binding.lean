import Proof.Dispatch.Drive
import Proof.Dispatch.Arena
import Proof.Dispatch.Plain

/-! # From concrete handler returns to a local transition

The handler sees a declared descriptor and its private input at the
actual Rust slot. It does not need to prove any property of a loop,
pending insertion, allocation history or scheduling. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily}

/-- Decode private storage. The auxiliary invariant can relate further
    handler fields (for instance a mark table) to the semantic state. -/
structure View (S : StateFamily) (X : Type) where
  arena : X → StateArena S
  cursor : X → NodeId → Nat
  valid : X → MachineState S → Prop
  /-- The state has recorded what the model has: the counters of the summary and, in Full
      observation, the packets, the arrivals and the departures. -/
  sees : X → MachineState S → Prop := fun _ _ => True

/-- **The events for which the records of the engine are proved to be those of the model.** One
    line is added for each event whose handler is done. The statements about the records of a
    whole run hold for a table that is true everywhere. -/
def recording : NodeKind × EventKind → Bool
  | (.host, .packetArrival) | (.host, .pacingTimer) | (.host, .retransmissionTimeout) => true
  | (.host, .txReady) => true
  | (.host, .txComplete) => true
  | (.switch, .remoteArrival) => true
  | (.switch, .txReady) => true
  | (.switch, .txComplete) => true
  | _ => false

structure Synced (image : SimulationImage S) (v : View S X) (x : X) (s : MachineState S) : Prop where
  arena : Agrees image (v.arena x) s
  cursor : v.cursor x = s.nextOriginSeq
  valid : v.valid x s

/-- Independent handler theorems. Batch correctness and behavioral
    effects belong to the selected protocol, once per protocol. -/
structure Protocol (image : SimulationImage S) (body : Body S) : Prop where
  laws : Laws image body
  emit : ∀ {h n a mark input seq rows req r}, body h n a mark input seq rows req r →
    ∃ blank last out, Returned body n a mark input r
      {handler := h, start := seq, initial := blank, records := rows, last := last,
       output := out, request := req}
  /-- Which timer a call releases. This does not speak of the queue. -/
  timers : ∀ {n e input r}, graph body n e input r → FeedbackTimerEffect image n e input r
  /-- That a released timer is pending comes from the run (`Called.effects`). -/
  effects : ∀ {n e input r}, graph body n e input r → ∀ s : MachineState S,
    MachineWellFormed image s → e ∈ s.pending → input = s.localState n →
      TimerUpdateValid image n e input r s.pending → Effects image s ⟨n, e, input, r⟩

theorem Plain.protocol {image : SimulationImage Plain.Ports}
    (ids : UniqueNodeIds image) (oracle : DescriptorOracleWellFormed image) :
    Protocol image (Plain.Fired image) where
  laws := Plain.laws ids oracle
  emit := Plain.returned
  timers tr := by
    obtain ⟨p, ce, ⟨h, seq, buf, rows, last, out, req⟩, rfl, returned⟩ := tr
    have op : Plain.Fired image h _ p ce _ seq rows req _ := returned.called
    cases op <;> exact (no_timer _ _ _ (by simp [wire, *, kind]) rfl []).1
  effects tr s _ _ _ _ := Plain.effects oracle tr s

/-- All the information required at one call site. Children are the
    actual output vector, not a permutation of its contents. The cursor
    delta is checked against the emitted records. -/
structure Publication (image : SimulationImage S) (body : Body S)
    (marks : Mark) (v : View S X) (before : MachineState S)
    (x next : X) (n : NodeDescriptor) (h : model.TransitionHandler) (a : Raw)
    (children : Children) (timers : Timers) (seq : U64) (rows : List Recorded)
    (req : Option scalar.SupersededTimer) (r : TransitionResult S n.kind) : Prop where
  op : body h n a (marks a) (before.localState n) seq rows req r
  start : seq.val = v.cursor x n.id
  batch : children.val = rows.map Recorded.event
  marked : ∀ row ∈ rows, marks row.event = row.marked
  requests : timers.val = req.toList
  write : v.arena next = DispatchProof.write (v.arena x) n r.nextState
  cursor : v.cursor next = fun id =>
    if id = n.id then seq.val + rows.length else v.cursor x id
  valid : v.valid next (materializeScalarResult image n (project marks a) r before)
  books : recording (handler h) = true → v.sees x before →
    v.sees next (materializeScalarResult image n (project marks a) r before)

/-- The remaining binding at the Rust transition-state boundary.
    Selection, slot access, the queue and observer are outside it. -/
def Implements (image : SimulationImage S) (body : Body S)
    (marks : Mark) (v : View S X) (d : Driver A X Y) : Prop :=
  ∀ {x shown next before n h a old children previous timers slot},
    Synced image v x before → MachineWellFormed image before →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending →
    descriptor n ∈ image.nodes → (descriptor n).id = a.target.val →
    handler h = ((descriptor n).kind, kind a.kind) →
    scalar.state_slot none n = ok (.Ok slot) →
    (v.arena x (descriptor n).kind)[slot.val]? = some (before.localState (descriptor n)) →
    d.ops.dispatch_into x n h a old = ok (.Ok (), shown, children) →
    d.ops.take_timers_into shown previous = ok (next, timers) →
    ∃ seq rows req r, Publication image body marks v before x next (descriptor n) h a
      children timers seq rows req r

variable {image : SimulationImage S} {body : Body S} {v : View S X} {d : Driver A X Y}
    {x next shown : X} {before : MachineState S} {a : Raw}
    {children old : Children} {timers previous : Timers} {marks : Mark}

/-- Recover the role frame from the actual calls and propagate the
    arena invariant. In particular state agreement after a write is a
    consequence of unique slot ownership. -/
theorem bind_handler (protocol : Protocol image body) (owned : ExactStateOwnership image)
    (nodes : d.nodes.val.map descriptor = image.nodes)
    (impl : Implements image body marks v d) (sync : Synced image v x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending)
    {n : Descriptor} {h : model.TransitionHandler}
    (selected : scalar.dispatch_target d.nodes a = ok (.Ok (n, h)))
    (ran : d.ops.dispatch_into x n h a old = ok (.Ok (), shown, children))
    (taken : d.ops.take_timers_into shown previous = ok (next, timers)) :
    ∃ b f, Called image body marks before a b f ∧
      b.output.val = children.val ∧ timers.val = b.request.toList ∧
      Synced image v next (commit image before b f) ∧
      (recording (handler h) = true → v.sees x before → v.sees next (commit image before b f)) := by
  obtain ⟨mem, id, _, branch⟩ := dispatch_target selected
  have declared : descriptor n ∈ image.nodes := nodes ▸ List.mem_map.mpr ⟨n, mem, rfl⟩
  obtain ⟨slot, call, read⟩ := sync.arena.read n declared
  obtain ⟨seq, rows, req, r, pub⟩ := impl sync wf live declared id branch call read ran taken
  obtain ⟨blank, last, out, ret⟩ := protocol.emit pub.op
  let b : Reply :=
    { handler := h, start := seq, initial := blank, records := rows, last := last,
      output := out, request := req }
  let f : Frame S :=
    { node := descriptor n, parent := project marks a,
      input := before.localState (descriptor n), result := r }
  have called : Called image body marks before a b f :=
    ⟨declared, rfl, rfl, pub.start.trans (congrFun sync.cursor _), ret, pub.marked⟩
  obtain ⟨_, inc, output⟩ := batch_result ret.batch
  change last.val = seq.val + rows.length at inc
  change out.val = blank.val ++ rows.map Recorded.event at output
  have empty : blank.val = [] := ret.empty
  refine ⟨b, f, called, ?_,
    pub.requests, ⟨?_, ?_, ?_⟩, ?_⟩
  · change out.val = _
    rw [output, empty, List.nil_append, pub.batch]
  · rw [pub.write]
    exact sync.arena.store owned called.member b
  · rw [pub.cursor, sync.cursor, ← inc]
    rfl
  · rw [committed called]
    exact pub.valid
  · rw [committed called]
    exact pub.books

end DispatchProof
