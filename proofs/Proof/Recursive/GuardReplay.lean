import Proof.Recursive.Guard
import LeanGuard.Days.CollectiveEventLog

/-!
Relate the live progress checker's recursive decision to the schedule.
The trace supplies absolute flow IDs. A first release can describe only a
nonempty external dependency, never a dependency within the group's own
interval. Original declarations determine the actual external dependencies.
-/

namespace RecursiveGuard

open LeanGuard.Days.Collective LeanGuard.Days.CollectiveEventLog RecursiveSpec

variable {p : Profile} {e : Edge}

def decoded (ph : Phase) (r s : Nat) : Edge := ⟨ph == .allGather, r, s⟩

theorem legal (p : Profile) (ph : Phase) (r s : Nat) :
    legalPosition (algorithm p.op) ph p.ranks r s = true ↔
      (wire (decoded ph r s)).phase = ph ∧ decoded ph r s ∈ edges p := by
  rw [mem_edges]
  cases p with
  | mk op n total =>
    cases op <;> cases ph <;>
      simp [legalPosition, algorithm, Algorithm.isRecursive, decoded, wire, phase, Op.phases,
        Profile.depth, and_assoc, Nat.succ_le_iff]

def External (base size : Nat) (waits : Recursive.Waits Nat) : Prop :=
  (waits.1 ≠ [] ∨ waits.2.1 ≠ []) ∧
  (∀ i ∈ waits.1, i < base ∨ base + size ≤ i) ∧
  (∀ i ∈ waits.2.1, i < base ∨ base + size ≤ i) ∧
  (waits.2.1 = [] ↔ waits.2.2 = 0)

def LogWaits (p : Profile) (e : Edge) (flow : Nat) (actual : Recursive.Waits Nat) : Prop :=
  let idx := (edges p).idxOf e
  let base := flow - idx
  idx ≤ flow ∧ base + p.count ≤ 2^64 ∧
    if e.round p = 1 then External base p.count actual
    else actual = required p e (fun x => base + (edges p).idxOf x) actual

theorem matches_iff (h : p.fits = true) (he : e ∈ edges p)
    (flow : Nat) (actual : Recursive.Waits Nat) :
    (wire e).matchesLog (algorithm p.op) p.ranks p.total flow actual = true ↔
      LogWaits p e flow actual := by
  rw [Recursive.Edge.matchesLog, ordinal he, count, previous]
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

def ScheduleRow (row : Row) (op : Op) (ph : Phase) : Prop :=
  let p := Profile.mk op row.groupSize row.declaredTotalBytes
  let e := decoded ph row.rank row.step
  p.fits = true ∧ (wire e).phase = ph ∧ e ∈ edges p ∧ row.groupStages = p.count ∧
  (row.chunkOffsetBytes, row.chunkBytes) = e.chunk p ∧
  LogWaits p e row.flowId
    (row.localPredecessors, row.inboundPredecessors, row.inboundPredecessorBytes)

theorem row_iff (row : Row) (op : Op) (ph : Phase) :
    recursiveRow row (algorithm op) ph = true ↔ ScheduleRow row op ph := by
  let p := Profile.mk op row.groupSize row.declaredTotalBytes
  let e := decoded ph row.rank row.step
  simp only [recursiveRow, Bool.and_eq_true, beq_iff_eq, ScheduleRow, and_assoc]
  rw [admission p, legal p, count p, and_assoc]
  refine and_congr_right fun h => and_congr_right fun hp => and_congr_right fun he => ?_
  have eq : Recursive.Edge.mk ph row.rank row.step = wire e := by
    rw [← show (wire e).phase = ph from hp]
    rfl
  rw [eq, chunk h he, matches_iff h he]

theorem transport_iff (row : Row) (op : Op) (ph : Phase) :
    checkTransportRow row (algorithm op) ph = .ok () ↔
      ScheduleRow row op ph ∧ checkTransportFields row (algorithm op) ph = .ok () := by
  rw [checkTransportRow, recursive, ← row_iff]
  cases h : recursiveRow row (algorithm op) ph <;> simp [LeanGuard.Shared.require]
  intro eq
  cases eq

def Carries (row : Row) (op : Op) (ph : Phase) : Prop :=
  row.stageKind.isTransport = true ∧ row.algorithm = some (algorithm op) ∧
    row.collectivePhase = some ph

def Header (row : Row) : Prop :=
  row.key.timeNs ≤ row.stopTimeNs ∧ row.targetNode ≠ row.nodeId ∧
  if row.cause = .inboundArrival then row.causeTargetNode = row.nodeId
  else row.causeKind = .compute ↔ row.causeTargetNode = row.nodeId

private theorem require_then {n : Nat} {b : Bool} {msg : String} {f : Unit → Except String Unit} :
    (LeanGuard.Shared.require n b msg >>= f) = .ok () ↔ b = true ∧ f () = .ok () := by
  cases b
  · exact ⟨fun eq => (by cases eq), fun bad => by cases bad.1⟩
  · exact ⟨fun h => ⟨rfl,h⟩, fun h => h.2⟩

theorem event_iff {row : Row} {op : Op} {ph : Phase} (c : Carries row op ph) :
    checkRow row = .ok () ↔
      Header row ∧ ScheduleRow row op ph ∧ checkTransportFields row (algorithm op) ph = .ok () := by
  obtain ⟨ht, ha, hp⟩ := c
  rw [← transport_iff, checkRow, require_then, require_then]
  cases kind : row.stageKind <;>
    simp [Header, kind, ha, hp, StageKind.isTransport, and_assoc] at ht ⊢ <;>
    split <;> rw [require_then] <;> simp_all

/-- A mixed trace uses the original decision on every other kind of row. -/
def ReplayRow (row : Row) : Prop :=
  (∀ op ph, Carries row op ph →
    Header row ∧ ScheduleRow row op ph ∧ checkTransportFields row (algorithm op) ph = .ok ()) ∧
  ((¬∃ op ph, Carries row op ph) → checkRow row = .ok ())

private theorem replayRow_iff (row : Row) : checkRow row = .ok () ↔ ReplayRow row := by
  constructor
  · exact fun ok => ⟨fun _ _ h => (event_iff h).mp ok, fun _ => ok⟩
  · intro hr
    by_cases h : ∃ op ph, Carries row op ph
    · obtain ⟨op,ph,c⟩ := h
      exact (event_iff c).mpr (hr.1 op ph c)
    · exact hr.2 h

private theorem next {x : Except String Unit} {f : Unit → Except String Unit} :
    (x >>= f) = .ok () ↔ x = .ok () ∧ f () = .ok () := by
  cases x with
  | ok v => cases v; exact ⟨fun h => ⟨rfl,h⟩, fun h => h.2⟩
  | error _ => exact ⟨fun eq => (by cases eq), fun h => by cases h.1⟩

private theorem exists_ok {α : Type} {x : Except String α} {f : α → Except String Unit} :
    (x >>= f) = .ok () ↔ ∃ y, x = .ok y ∧ f y = .ok () := by
  cases x with
  | ok v => simp; rfl
  | error err => simp; intro eq; cases eq

private theorem each (rs : List Row) (f : Row → Except String Unit) :
    (forIn rs PUnit.unit (fun r _ => do f r; pure (.yield PUnit.unit)) :
      Except String PUnit) = .ok PUnit.unit ↔ ∀ r ∈ rs, f r = .ok () := by
  induction rs with
  | nil => exact ⟨fun _ r hr => (by cases hr), fun _ => rfl⟩
  | cons r rs ih =>
    rw [List.forIn_cons, List.forall_mem_cons]
    cases eq : f r with
    | ok v => cases v; simp only [true_and, eq_self]; exact ih
    | error _ =>
      simp
      intro h
      cases h

private theorem both (rs : List Row) (f g : Row → Except String Unit) :
    (forIn rs PUnit.unit (fun r _ => do f r; g r; pure (.yield PUnit.unit)) :
      Except String PUnit) = .ok PUnit.unit ↔ ∀ r ∈ rs, f r = .ok () ∧ g r = .ok () := by
  simpa only [bind_assoc, next] using each rs (fun r => do f r; g r)

/-- The remaining trace contract is explicit. These are the live coverage,
delivery, causality and transport checks on a canonical trace. -/
def Global (rs : List Row) : Prop :=
  let idx := lookupIndex rs
  checkCoverage rs = .ok () ∧
  ∃ silent, checkExchanges idx = .ok silent ∧ checkChannelRings idx rs = .ok () ∧
    (∀ r ∈ rs, checkTargetNodes idx r = .ok ()) ∧
    ∃ hosts, checkCauseTargets idx rs = .ok hosts ∧
      checkInboundDeliveryHosts idx hosts rs = .ok () ∧
      (∀ r ∈ rs, checkPredecessors idx r = .ok ()) ∧
      checkInboundReplay idx silent rs = .ok () ∧
      (∀ r ∈ rs, checkLocalSignal idx r = .ok () ∧ checkNotifyDelivery idx r = .ok ()) ∧
      checkNotifyCauseLabels rs = .ok () ∧ checkUnloggedNotifyOrigins idx rs = .ok () ∧
      checkEventTriggers rs = .ok () ∧ checkLocalCredits rs = .ok ()

private theorem unique (f : PUnit.{1} → Prop) : (∃ x, f x) ↔ f () := by
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨(),h⟩⟩

theorem replay_iff (rows : List Row) :
    checkRows rows = .ok () ↔
      rows ≠ [] ∧ ∃ rs, canonicalize rows = .ok rs ∧ checkOrdinals rs = .ok () ∧
        checkContinuity rs = .ok () ∧ (∀ r ∈ rs, ReplayRow r) ∧ Global rs := by
  rw [checkRows, require_then, exists_ok]
  simp only [exists_ok, unique, each, both, Global, replayRow_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]

/-- A permitted label, channel and policy uniquely encode a legal exchange. -/
theorem policy (row : Row) (op : Op) :
    policiesAgree row (algorithm op) = true ↔
    row.channelPolicy = some .recursive ∧ row.channel = 0 ∧
      row.chunkPolicy = some .equalRemainderLast := by
  cases ch : row.channelPolicy <;> cases cp : row.chunkPolicy <;> cases op <;>
    simp [policiesAgree, algorithm, ch, cp, and_assoc]

theorem root_iff (he : e ∈ edges p) :
    rootPosition (algorithm p.op) (phase e.gather) e.step = true ↔ e.waits p = none := by
  obtain ⟨ho,_,lo,hi⟩ := mem_edges.mp he
  rw [waits_none he]
  cases op : p.op <;> cases g : e.gather <;>
    simp [rootPosition, algorithm, Algorithm.firstPhase, phase, Edge.round, op, g, Op.phases]
      at ho ⊢ <;> omega

theorem exit_iff (he : e ∈ edges p) :
    ((wire e).phase == (algorithm p.op).lastPhase && e.step == p.ranks.log2) = true ↔
      last p e.rank = some (e,e.opposite p) := by
  have nz : p.depth ≠ 0 := by obtain ⟨_,_,lo,hi⟩ := mem_edges.mp he; omega
  rw [last, ite_eq_right nz]
  cases e with
  | mk gather rank step =>
    cases op : p.op <;> cases gather <;>
      simp [algorithm, Algorithm.lastPhase, wire, phase, Edge.opposite, Edge.target, Profile.depth,
        Edge.depth] <;> grind

theorem target (row : Row) (ha : row.algorithm = some (algorithm p.op))
    (hc : row.channelPolicy = some .recursive) (hp : row.collectivePhase = some (phase e.gather))
    (hn : row.groupSize = p.ranks) (hr : row.rank = e.rank) (hs : row.step = e.step) :
    targetRank row = some (e.target p) := by
  rw [targetRank, ha, hc, hp, hn, hr, hs, ← peer]
  cases p.op <;> rfl

def priorPos (e : Edge) : Position := ⟨phase e.gather, 0, e.rank, e.step⟩

theorem predecessors {s t : Edge} (row : Row) (hw : e.waits p = some (s,t))
    (hc : row.channelPolicy = some .recursive) (zero : row.channel = 0)
    (hn : row.groupSize = p.ranks) (hr : row.rank = e.rank) (hs : row.step = e.step) :
    localPredecessorPosition row (phase e.gather) = priorPos s ∧
    inboundPredecessorPosition row (phase e.gather) = priorPos t := by
  obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have prev : predecessorPhaseStep row (phase e.gather) = (phase q.gather,q.step) ∧
      e.rank = q.rank := by
    unfold Edge.previous at hq
    split at hq
    · cases hq; simp_all [predecessorPhaseStep]
    · split at hq
      · cases hq; simp_all [predecessorPhaseStep, phase, Profile.depth]
      · contradiction
  rw [localPredecessorPosition, inboundPredecessorPosition, prev.1, hc, hn, hr, prev.2,
    zero]
  exact ⟨rfl, congrArg (fun r => Position.mk (phase q.gather) 0 r q.step) (peer p q)⟩

end RecursiveGuard
