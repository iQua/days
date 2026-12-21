import Proof.Hierarchy.Guard
import Proof.Recursive.GuardReplay
import Batteries.Tactic.OpenPrivate

/-!
A progress row determines the whole group's ID interval. Its first send
may wait only on external events. Later sends use canonical IDs, even for
an ungated first send omitted from the log. Preserve the existing checks
for transport, chronology and the other operations in a mixed trace.
-/

namespace HierarchyGuard

open LeanGuard.Days.Collective LeanGuard.Days.CollectiveEventLog HierarchySpec
open RecursiveGuard (Header External Global)
open private RecursiveGuard.require_then RecursiveGuard.next RecursiveGuard.replayRow_iff
  from Proof.Recursive.GuardReplay

variable {p : Profile} {e : Edge} {stride : Nat}

def LogWaits (p : Profile) (e : Edge) (flow : Nat) (actual : Recursive.Waits Nat) : Prop :=
  let idx := (edges p).idxOf e
  let base := flow - idx
  idx ≤ flow ∧ base + p.count ≤ 2^64 ∧
    if e.round p = 1 then External base p.count actual
    else actual = required p e (fun x => base + (edges p).idxOf x) actual

theorem matches_iff (h : p.fits = true) (he : e ∈ edges p)
    (flow : Nat) (actual : Recursive.Waits Nat) :
    (layout p stride).matchesLog (wire e) flow actual = true ↔ LogWaits p e flow actual := by
  rw [Hierarchy.Layout.matchesLog, ordinal he,
    show (layout p stride).count = p.count from rfl, previous]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  cases hp : e.previous p with
  | none =>
    have first := (previous_none he).mp hp
    obtain ⟨acks, incoming, bytes⟩ := actual
    cases acks <;> cases incoming <;>
      simp [LogWaits, first, External, maxU64, List.all_eq_true, and_assoc]
  | some f =>
    have later : e.round p ≠ 1 := by simp [← previous_none he, hp]
    simp [LogWaits, later, gate_ids h he, maxU64, and_assoc]

def decoded (ph : Phase) (r s : Nat) : Edge := ⟨ph == .allGather, r, s⟩

def ScheduleRow (row : Row) (p : Profile) (stride : Nat) (ph : Phase) : Prop :=
  let e := decoded ph row.rank row.step
  p.fits = true ∧ row.groupSize = p.ranks ∧ p.localRanks ≤ stride ∧ stride < 65536 ∧
    (wire e).phase = ph ∧ e ∈ edges p ∧ row.groupStages = p.count ∧
    (row.stageKind == .notify) ≠ e.rail p ∧
    (row.chunkOffsetBytes, row.chunkBytes) = e.chunk p ∧
    LogWaits p e row.flowId
      (row.localPredecessors, row.inboundPredecessors, row.inboundPredecessorBytes)

theorem row_iff (row : Row) (ph : Phase) (hl : row.hierarchy = layout p stride) :
    hierarchyRow row ph = true ↔ ScheduleRow row p stride ph := by
  let e := decoded ph row.rank row.step
  have label : (ph == .reduceScatter || ph == .allGather) = true ↔
      (wire e).phase = ph := by
    cases ph <;> simp [e, wire, decoded, phase] <;> rfl
  rw [hierarchyRow, hl, ScheduleRow]
  simp only [Bool.and_eq_true, label, admission, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    show (layout p stride).count = p.count from rfl, show (layout p stride).ranks = p.ranks from rfl,
    show (layout p stride).steps = p.steps from rfl, and_assoc]
  refine and_congr_right fun h => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun hp => ?_
  have eq : Recursive.Edge.mk ph row.rank row.step = wire e := by
    rw [← show (wire e).phase = ph from hp]
    rfl
  rw [eq, rail, chunk, mem_edges]
  simp only [and_assoc]
  exact and_congr_right fun hr => and_congr_right fun lo => and_congr_right fun hi =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      matches_iff h (e := e) (mem_edges.mpr ⟨hr,lo,hi⟩) _ _

def profileOf (row : Row) : Profile :=
  ⟨row.channel % 65536, row.groupSize / (row.channel % 65536), row.declaredTotalBytes⟩

theorem transport_iff (row : Row) (ph : Phase) :
    checkTransportRow row .hierarchicalAllReduce ph = .ok () ↔
      ScheduleRow row (profileOf row) (row.channel / 65536) ph ∧
      checkTransportFields row .hierarchicalAllReduce ph = .ok () := by
  rw [checkTransportRow, ← row_iff row ph (p := profileOf row) (stride := row.channel / 65536) rfl]
  cases h : hierarchyRow row ph <;> simp [LeanGuard.Shared.require, Algorithm.isRecursive]
  intro eq
  cases eq

theorem policy (row : Row) :
    policiesAgree row .hierarchicalAllReduce = true ↔
      row.channelPolicy = some .hierarchy ∧ row.chunkPolicy = some .equalRemainderLast := by
  cases ch : row.channelPolicy <;> cases cp : row.chunkPolicy <;> simp [policiesAgree, ch, cp]

/-- A local ACK advances exactly one credit. An arrival advances the byte
frontier and leaves the credits alone. Activation needs both counters. -/
def Counters (r : Row) : Prop :=
  r.localRequired = r.localPredecessors.length ∧
  r.afterLocalCompleted = r.beforeLocalCompleted + (r.cause == .localCompletion).toNat ∧
  r.afterInboundBytes = r.beforeInboundBytes + r.arrivalBytes ∧
  (r.activated = true ↔ r.afterLocalCompleted = r.localPredecessors.length ∧
    (r.inboundPredecessors = [] ∨ r.afterInboundBytes = r.inboundPredecessorBytes))

private theorem success {line : Nat} {b : Bool} {msg : String} :
    LeanGuard.Shared.require line b msg = .ok () ↔ b = true := by
  cases b
  · exact ⟨fun eq => (by cases eq), fun bad => by cases bad⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem counters {r : Row} (h : checkProgress r = .ok ()) : Counters r := by
  cases cause : r.cause <;>
    simp only [checkProgress, RecursiveGuard.next, cause, success, Bool.and_eq_true,
      decide_eq_true_eq] at h
  all_goals
    simp [Counters, cause, inboundDone, show (Cause.inboundArrival == Cause.localCompletion) =
      false from rfl] at h ⊢
    grind

def Carries (row : Row) (ph : Phase) : Prop :=
  row.stageKind.isTransport = true ∧ row.algorithm = some .hierarchicalAllReduce ∧
    row.collectivePhase = some ph

theorem event_iff {row : Row} {ph : Phase} (c : Carries row ph) :
    checkRow row = .ok () ↔ Header row ∧
      ScheduleRow row (profileOf row) (row.channel / 65536) ph ∧
      checkTransportFields row .hierarchicalAllReduce ph = .ok () := by
  obtain ⟨ht,ha,hp⟩ := c
  rw [← transport_iff, checkRow, RecursiveGuard.require_then, RecursiveGuard.require_then]
  cases kind : row.stageKind <;>
    simp [Header, kind, ha, hp, StageKind.isTransport, and_assoc] at ht ⊢ <;>
    split <;> rw [RecursiveGuard.require_then] <;> simp_all

theorem progress {r : Row} {ph : Phase}
    (h : checkTransportFields r .hierarchicalAllReduce ph = .ok ()) :
    Counters r ∧ r.channelPolicy = some .hierarchy ∧ r.chunkPolicy = some .equalRemainderLast := by
  simp only [checkTransportFields, RecursiveGuard.next, success] at h
  exact ⟨counters h.2.2.2.1, (policy r).mp h.2.1⟩

def ReplayRow (r : Row) : Prop :=
  (∀ ph, Carries r ph → Header r ∧
    ScheduleRow r (profileOf r) (r.channel / 65536) ph ∧
    checkTransportFields r .hierarchicalAllReduce ph = .ok () ∧ Counters r) ∧
  ((¬∃ ph, Carries r ph) → checkRow r = .ok ())

theorem replayRow_iff (r : Row) : checkRow r = .ok () ↔ ReplayRow r := by
  constructor
  · intro ok
    refine ⟨fun _ h => ?_, fun _ => ok⟩
    obtain ⟨a,b,c⟩ := (event_iff h).mp ok
    exact ⟨a,b,c,(progress c).1⟩
  · intro hr
    by_cases h : ∃ ph, Carries r ph
    · obtain ⟨ph,c⟩ := h
      obtain ⟨a,b,d,_⟩ := hr.1 ph c
      exact (event_iff c).mpr ⟨a,b,d⟩
    · exact hr.2 h

theorem replay_iff (rows : List Row) :
    checkRows rows = .ok () ↔
      rows ≠ [] ∧ ∃ rs, canonicalize rows = .ok rs ∧ checkOrdinals rs = .ok () ∧
        checkContinuity rs = .ok () ∧ (∀ r ∈ rs, ReplayRow r) ∧ Global rs := by
  rw [RecursiveGuard.replay_iff]
  simp only [← RecursiveGuard.replayRow_iff, ← replayRow_iff]

theorem root_iff (he : e ∈ edges p) :
    rootPosition .hierarchicalAllReduce (phase e.gather) e.step = true ↔ e.waits p = none := by
  obtain ⟨_,lo,hi⟩ := mem_edges.mp he
  rw [waits_none he]
  cases g : e.gather <;>
    simp [rootPosition, Algorithm.firstPhase, phase, Edge.round, g] <;> omega

theorem exit_iff (he : e ∈ edges p) :
    ((wire e).phase == .allGather && e.step == p.steps) = true ↔
      last p e.rank = some (e,e.incoming p) := by
  have nz : p.steps ≠ 0 := by obtain ⟨_,lo,hi⟩ := mem_edges.mp he; omega
  rw [last, ite_eq_right nz]
  cases e with
  | mk g r i =>
    cases g <;> simp [wire, phase, Edge.incoming] <;> grind

theorem target_rank (row : Row) (ha : row.algorithm = some .hierarchicalAllReduce)
    (hc : row.channelPolicy = some .hierarchy) (hp : row.collectivePhase = some (phase e.gather))
    (hl : row.hierarchy = layout p stride) (hr : row.rank = e.rank) (hs : row.step = e.step) :
    targetRank row = some (e.target p) := by
  rw [targetRank, ha, hc, hp, hl, hr, hs, ← target p stride]
  rfl

def priorPos (p : Profile) (stride : Nat) (e : Edge) : Position :=
  ⟨phase e.gather, p.channel stride, e.rank, e.step⟩

theorem predecessors {s t : Edge} (row : Row) (he : e ∈ edges p) (hw : e.waits p = some (s,t))
    (hc : row.channelPolicy = some .hierarchy) (channel : row.channel = p.channel stride)
    (hl : row.hierarchy = layout p stride) (hr : row.rank = e.rank) (hs : row.step = e.step) :
    localPredecessorPosition row (phase e.gather) = priorPos p stride s ∧
    inboundPredecessorPosition row (phase e.gather) = priorPos p stride t := by
  obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have prev : predecessorPhaseStep row (phase e.gather) = (phase q.gather,q.step) ∧
      e.rank = q.rank := by
    unfold Edge.previous at hq
    split at hq
    · cases hq; simp_all [predecessorPhaseStep]
    · split at hq
      · cases hq; simp_all [predecessorPhaseStep, phase, Hierarchy.Layout.steps, layout, Profile.steps]
      · contradiction
  rw [localPredecessorPosition, inboundPredecessorPosition, prev.1, hc, hl, hr, prev.2, channel]
  exact ⟨rfl, congrArg (fun f : Recursive.Edge => Position.mk (phase q.gather)
    (p.channel stride) f.rank q.step) (incoming (stride := stride) (previous_mem he hq).1)⟩

end HierarchyGuard
