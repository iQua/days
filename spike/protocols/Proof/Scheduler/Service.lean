import Proof.Scheduler.TailPriority

namespace SchedulerProof

open Aeneas Aeneas.Std Result RustScheduler.image RustScheduler.model RustScheduler.scalar
open LeanGuard.Days LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.priority LeanGuard.Days.LinkReplay.eligible
  LeanGuard.Days.LinkReplay.select LeanGuard.Days.LinkReplay.candidate
  LeanGuard.Days.LinkReplay.candidates from LeanGuard.Days.LinkReplay

/-- Packet and flow descriptors after the two lookups in the scalar scan.
    The hop is the additional position metadata required by replay. -/
structure Resident where
  desc : PacketDescriptor
  source : FlowDescriptor
  hop : Nat

def Resident.pos (x : Resident) : Position := (x.desc.id.val, x.hop)

/-- Lean composition of the extracted scalar priority and pause reads.
    The surrounding queue traversal is not an extracted function. -/
def canServe (state : Option PfcQueueState) (x : Resident) : Result Bool := do
  let priority ← x.source.packet_priority x.desc.kind
  match state with
  | none => ok true
  | some s =>
    let b ← s.is_paused (core.convert.num.FromUsizeU8.from priority)
    ok (!b)

/-- A row relates the two inventories and just the controller set queried
    for that packet. No scheduler decision is assumed. -/
def Represents (net : Network) (packets : Packets) (ps : Pauses) (id : Nat)
    (state : Option PfcQueueState) (x : Resident) : Prop :=
  ∃ (p : Packet) (f : RunFlow),
    lookup packets x.pos.1 "waiting packet" = .ok p ∧
    lookup net.flows p.flow "flow" = .ok f ∧
    p.payload = x.desc.id.val ∧ p.flow = x.desc.flow.val ∧ p.bytes = x.desc.size_bytes.val ∧
    p.kind = packetName x.desc.kind ∧
    f.priority = x.source.priority.val ∧ f.feedback = x.source.feedback_priority.val ∧
    let i := LeanGuard.Days.LinkReplay.priority p f
    let held := (ps.getD (id, i) {}).controllers
    match state with
    | none => held = []
    | some s => ∃ cs, s.paused_by_controller.val[i]? = some cs ∧ SameControllers cs held

variable {net : Network} {packets : Packets} {ps : Pauses} {id : Nat} {state : Option PfcQueueState}
  {xs : List Resident}

theorem can_serve_refines (x : Resident) (row : Represents net packets ps id state x) :
    ∃ b, canServe state x = ok b ∧
      LeanGuard.Days.LinkReplay.eligible net packets ps id x.pos = .ok b := by
  obtain ⟨p, f, found, flow, _, _, _, named, data, feedback, active⟩ := row
  obtain ⟨i, run, priority⟩ := packet_priority_refines x.source x.desc.kind p f named data feedback
  cases state with
  | none =>
    change (ps.getD (id, LeanGuard.Days.LinkReplay.priority p f) {}).controllers = [] at active
    refine ⟨true, by simp only [canServe, run, bind_ok], ?_⟩
    simp only [LeanGuard.Days.LinkReplay.eligible, found, flow, active, Bind.bind, Except.bind,
      Pure.pure, Except.pure, List.isEmpty_nil]
  | some s =>
    obtain ⟨cs, valid, same⟩ := active
    let j := core.convert.num.FromUsizeU8.from i
    have val : j.val = LeanGuard.Days.LinkReplay.priority p f :=
      (core.convert.num.FromUsizeU8.from_val_eq i).trans priority
    obtain ⟨b, paused, allowed⟩ := replay_eligible_refines s j net packets ps id x.pos p f
      found flow val.symm cs (by rwa [val]) (by rwa [val])
    refine ⟨!b, ?_, allowed⟩
    simp only [canServe, run, bind_ok, ← show j = core.convert.num.FromUsizeU8.from i from rfl, paused]

private theorem find_scan (rows : ∀ x ∈ xs, Represents net packets ps id state x) :
    ∃ found, xs.findM? (canServe state) = ok found ∧
      (xs.map Resident.pos).findM? (LeanGuard.Days.LinkReplay.eligible net packets ps id) =
        .ok (found.map Resident.pos) := by
  induction xs with
  | nil => exact ⟨none, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, run, allowed⟩ := can_serve_refines x (rows x (by simp))
    obtain ⟨found, tail, rest⟩ := ih (fun y mem => rows y (List.mem_cons_of_mem _ mem))
    rw [List.map_cons, List.findM?.eq_2, List.findM?.eq_2, run, allowed]
    simp only [bind_tc_ok]
    cases b
    · exact ⟨found, tail, rest⟩
    · exact ⟨some x, rfl, rfl⟩

/-- The PFC scan for head-serving disciplines agrees on the first packet
    and the entire logical queue, including the all-paused and empty cases. -/
theorem service_head_refines (s : SchedulerKind) (line : Nat) (q : Queue)
    (same : SameKind s q.scheduler) (head : scheduler_serves_head s = ok true)
    (waiting : q.waiting = xs.map Resident.pos)
    (rows : ∀ x ∈ xs, Represents net packets ps id state x) :
    ∃ found, xs.findM? (canServe state) = ok found ∧
      let pos := found.map Resident.pos
      LeanGuard.Days.LinkReplay.select net packets ps id line q =
        .ok ({q with ready := false, busy := pos, waiting := pos.elim q.waiting q.waiting.erase}, pos) := by
  obtain ⟨found, run, search⟩ := find_scan rows
  refine ⟨found, run, ?_⟩
  rw [head_selection_refines s net packets ps id line q same head, waiting, search]
  rfl

/-- On the unmonitored fast path only the physical head, if present, needs a
    resolved inventory row. No lookup on the remainder is needed. -/
theorem service_front_refines (rust : SwitchQueueState) (line : Nat) (q : Queue)
    (same : SameKind rust.scheduler q.scheduler) (head : queue_serves_head rust = ok true)
    (ids : q.waiting.map Prod.fst = rust.queue.map (·.val))
    (row : ∀ pos ∈ q.waiting.head?, ∃ x, x.pos = pos ∧ Represents net packets ps id none x) :
    q.waiting.head?.map Prod.fst = rust.queue.head?.map (·.val) ∧
      LeanGuard.Days.LinkReplay.select net packets ps id line q =
        .ok ({q with ready := false, busy := q.waiting.head?, waiting := q.waiting.tail}, q.waiting.head?) := by
  constructor
  · simpa only [List.head?_map] using congrArg List.head? ids
  have fast := head
  rw [queue_serves_head_refines rust q.scheduler same] at fast
  have serves : scheduler_serves_head rust.scheduler = ok true := by
    rw [scheduler_serves_head_refines rust.scheduler q.scheduler same]
    simp only [Result.ok.injEq, Bool.and_eq_true_iff] at fast
    rw [fast.2]
  rw [head_selection_refines rust.scheduler net packets ps id line q same serves]
  cases w : q.waiting with
  | nil => rfl
  | cons pos rest =>
    obtain ⟨x, rfl, resolved⟩ := row pos (by simp [w])
    obtain ⟨b, run, allowed⟩ := can_serve_refines x resolved
    obtain ⟨i, _, hp, _⟩ := tail_priority_refines x.source x.desc.kind
    simp only [canServe, hp, bind_ok, Result.ok.injEq] at run
    subst b
    simp only [List.findM?.eq_2, allowed, Bind.bind, Except.bind, Pure.pure, Except.pure,
      List.head?_cons, List.tail_cons, Option.elim_some, List.erase_cons_head]

end SchedulerProof
