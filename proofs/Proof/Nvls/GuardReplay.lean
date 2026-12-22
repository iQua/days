import Proof.Nvls.Guard
import Proof.Nvls.Permutation
import Proof.Hierarchy.GuardReplay
import Batteries.Tactic.OpenPrivate

/-!
The log exposes two carriers for the single-domain reduction. Notifications
are transport records with explicit phases. Head slots are compute records.
Both must meet the same two credit and byte counter conditions on release.
-/

namespace NvlsGuard

open LeanGuard.Days.Collective LeanGuard.Days.CollectiveEventLog NvlsSpec
open RecursiveGuard (Header Global)
open HierarchyGuard (Counters counters)
open private RecursiveGuard.require_then RecursiveGuard.next RecursiveGuard.replayRow_iff
  from Proof.Recursive.GuardReplay
open private HierarchyGuard.success from Proof.Hierarchy.GuardReplay

/-- The log lacks the original chunk width in a partial-only round, the
inactive head suffix, and the split between reduction time and serialization.
The decoder uses the first observed width, active heads and a positive
placeholder for the unobserved reduction time. -/
def inferred (p : Profile) (w : Nat) : Nvls.Layout :=
  ⟨p.ranks,p.total,(p.heads.take p.stripes).toArray,(p.range 0).2,1,w⟩

variable {p : Profile} {e : Action}

theorem inferred_layout (h : p.valid = true) (w : Nat) :
    (inferred p w).fits = true ∧ (inferred p w).stripes = p.stripes ∧
    (inferred p w).stages = p.actions.map wire ∧
    ∀ j < p.stripes, (inferred p w).head j = p.head j ∧
      (inferred p w).bounds j = p.range j := by
  have hs : (layout p.canonical w).fits = true := (admission _ _).mpr (canonical_valid h)
  refine ⟨?_,(stripes p.canonical w).trans (canonical_stripes h),?_,?_⟩
  · change (layout {p.canonical with reduceNs := 1} w).fits = true
    rw [admission,valid_iff,fits_iff]
    rw [admission,valid_iff,fits_iff] at hs
    obtain ⟨⟨n,n',t,t',m,m',b,b',_,_,cap⟩,nd,ranks⟩ := hs
    exact ⟨⟨n,n',t,t',m,m',b,b',Nat.zero_lt_one,show 1 < 2^64 from by decide,cap⟩,nd,ranks⟩
  · change (layout p.canonical w).stages = _
    rw [stages,canonical_actions h]
  · intro j hj
    exact ⟨(head p.canonical w j).trans (canonical_head hj),
      (bounds p.canonical w j).trans (canonical_range h hj)⟩

theorem inferred_id (h : p.valid = true) (he : e ∈ p.actions) (w : Nat) :
    (inferred p w).ordinal (wire e) = p.actions.idxOf e := by
  have mem : e ∈ p.canonical.actions := (canonical_actions h).symm ▸ he
  change (layout p.canonical w).ordinal (wire e) = _
  rw [ordinal (canonical_valid h) mem,canonical_actions h]

private theorem unchanged (l : Nvls.Layout) (s : Nvls.Stage)
    (base : Nat) (actual : Recursive.Waits Nat) :
    ({l with reduceNs := 1} : Nvls.Layout).entry? s base actual = l.entry? s base actual := by
  cases s <;> rfl

private theorem inbound_eq (h : p.valid = true) (he : e ∈ p.actions) :
    e.inbound p.canonical = e.inbound p := by
  cases e with
  | reduce j =>
    have hj : j < p.stripes := action_index_lt h he
    rw [Action.inbound, Action.inbound, Profile.inputs, Profile.inputs, canonical_head hj]
    rfl
  | _ => rfl

private theorem payload_formula (h : p.valid = true) (e : Action) :
    payload p (e.inbound p) =
      if e.isTimer then (p.ranks-1) * (p.range e.index).2 else 0 := by
  cases e with
  | reduce j => exact input_payload h j
  | send => rfl
  | deliver => rfl

private theorem demand_eq {q : Profile} (h : p.valid = true) (hq : q.valid = true)
    (size : q.ranks = p.ranks) (bytes : q.range e.index = p.range e.index) :
    payload q (e.inbound q) = payload p (e.inbound p) := by
  rw [payload_formula hq, payload_formula h, size, bytes]

private theorem split_equiv {q : Profile} (ha : q.actions = p.actions)
    (hi : e.inbound q = e.inbound p) (hb : payload q (e.inbound q) = payload p (e.inbound p))
    (base : Nat) (actual external : Recursive.Waits Nat) :
    Split q e base actual external ↔ Split p e base actual external := by
  rw [Split, Split, ha, hb, hi]

theorem inferred_entry (h : p.valid = true) (he : e ∈ p.actions) (w base : Nat)
    (actual external : Recursive.Waits Nat) :
    (inferred p w).entry? (wire e) base actual = some external ↔
      Split p e base actual external := by
  have mem : e ∈ p.canonical.actions := (canonical_actions h).symm ▸ he
  rw [show inferred p w = {layout p.canonical w with reduceNs := 1} from rfl,
    unchanged, entry_iff (canonical_valid h) mem, split_equiv (canonical_actions h)
      (inbound_eq h he) (demand_eq h (canonical_valid h) rfl (canonical_range h (action_index_lt h he)))]

def ScheduleRow (r : Row) (ph : Phase) : Prop :=
  let n := r.groupSize
  let k := r.groupStages / (2 * (n-1))
  r.rank < n ∧ 0 < r.step ∧ r.step < n ∧ (ph = .reduce ∨ ph = .broadcast) ∧
    r.stageKind = .notify ∧ r.intervalNs < r.durationNs ∧ r.collectiveId < 2^30 ∧
    n ≤ r.channel ∧ r.channel < 2^32 ∧ 0 < k ∧ k * (2*n-1) < 2^32 ∧
    r.groupStages = k * (2 * (n-1)) ∧ 0 < r.chunkBytes ∧
    r.chunkOffsetBytes + r.chunkBytes ≤ r.declaredTotalBytes ∧
    if ph = .reduce then
      (r.localPredecessors ≠ [] ∨ r.inboundPredecessors ≠ []) ∧
      (r.inboundPredecessors = [] ↔ r.inboundPredecessorBytes = 0)
    else r.localPredecessors.length = 1 ∧ r.inboundPredecessors = [] ∧
      r.inboundPredecessorBytes = 0

theorem row_iff (r : Row) (ph : Phase) :
    nvlsRow r ph = true ↔ ScheduleRow r ph := by
  have same : r.inboundPredecessors.isEmpty = (r.inboundPredecessorBytes == 0) ↔
      (r.inboundPredecessors = [] ↔ r.inboundPredecessorBytes = 0) := by
    rw [Bool.eq_iff_iff]
    simp
  by_cases hs : ph = .reduce <;>
    simp [nvlsRow, ScheduleRow, legalPosition, Algorithm.isRecursive, hs, and_assoc, same]

theorem transport_iff (row : Row) (ph : Phase) :
    checkTransportRow row .nvlsAllReduce ph = .ok () ↔
      ScheduleRow row ph ∧ checkTransportFields row .nvlsAllReduce ph = .ok () := by
  rw [checkTransportRow, ← row_iff]
  cases h : nvlsRow row ph <;> simp [LeanGuard.Shared.require, Algorithm.isRecursive]
  intro eq
  cases eq

theorem policy (row : Row) :
    policiesAgree row .nvlsAllReduce = true ↔
      row.channelPolicy = some .nvls ∧ row.chunkPolicy = some .equalRemainderLast := by
  cases ch : row.channelPolicy <;> cases cp : row.chunkPolicy <;> simp [policiesAgree, ch, cp]

def Carries (row : Row) (ph : Phase) : Prop :=
  row.stageKind.isTransport = true ∧ row.algorithm = some .nvlsAllReduce ∧
    row.collectivePhase = some ph

theorem event_iff {row : Row} {ph : Phase} (c : Carries row ph) :
    checkRow row = .ok () ↔ Header row ∧ ScheduleRow row ph ∧
      checkTransportFields row .nvlsAllReduce ph = .ok () := by
  obtain ⟨ht,ha,hp⟩ := c
  rw [← transport_iff, checkRow, RecursiveGuard.require_then, RecursiveGuard.require_then]
  cases kind : row.stageKind <;>
    simp [Header, kind, ha, hp, StageKind.isTransport, and_assoc] at ht ⊢ <;>
    split <;> rw [RecursiveGuard.require_then] <;> simp_all

theorem progress {r : Row} {ph : Phase} (h : checkTransportFields r .nvlsAllReduce ph = .ok ()) :
    Counters r ∧ r.channelPolicy = some .nvls ∧ r.chunkPolicy = some .equalRemainderLast := by
  simp only [checkTransportFields, RecursiveGuard.next, HierarchyGuard.success] at h
  exact ⟨counters h.2.2.2.1, (policy r).mp h.2.1⟩

theorem completion {r : Row} {ph : Phase} (c : Carries r ph) :
    isRoot r = (ph == .reduce) ∧ isCompletion r = (ph == .broadcast) ∧
      isInboundCompletion r = (ph == .broadcast) := by
  obtain ⟨ht,ha,hp⟩ := c
  cases ph <;> simp [isRoot, rootPosition, isCompletion, isInboundCompletion, ht, ha, hp] <;> rfl

/-- A recipient's delivery can only start at the completion of its
one local predecessor. No further input belongs to the delivery. -/
theorem multicast {r : Row} (c : Carries r .broadcast) (ok : checkRow r = .ok ()) :
    r.cause = .localCompletion ∧ r.localPredecessors = [r.causeFlowId] ∧
    r.inboundPredecessors = [] ∧ r.afterLocalCompleted = 1 ∧ r.activated = true := by
  obtain ⟨_,spec,fields⟩ := (event_iff c).mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,gate⟩ := spec
  rw [ite_eq_right (by decide : Phase.broadcast ≠ .reduce)] at gate
  obtain ⟨len,ins,size⟩ := gate
  obtain ⟨id,acks⟩ := List.length_eq_one_iff.mp len
  obtain ⟨_,credit,_,active⟩ := (progress fields).1
  simp only [checkTransportFields, RecursiveGuard.next, HierarchyGuard.success] at fields
  have valid := fields.2.2.2.1
  cases cause : r.cause <;>
    simp only [checkProgress, RecursiveGuard.next, cause, HierarchyGuard.success,
      Bool.and_eq_true, decide_eq_true_eq] at valid
  · simp [cause,acks,ins,size] at valid credit active ⊢
    grind
  · simp [ins] at valid

def TimerRelease (r : Row) : Prop :=
  0 < r.durationNs ∧ Counters r ∧
    (r.activated = true → r.key.timeNs + r.durationNs ≤ maxU64 ∧
      (r.afterStatus,r.afterNextTimeNs) =
        computeTimerAfter r.key.timeNs r.durationNs r.stopTimeNs)

theorem timer_release {r : Row} (kind : r.stageKind = .compute) (ok : checkRow r = .ok ()) :
    TimerRelease r := by
  rw [checkRow, RecursiveGuard.require_then, RecursiveGuard.require_then] at ok
  have valid : checkComputeRow r = .ok () := by
    have check := ok.2.2
    simp only [kind] at check
    split at check <;> rw [RecursiveGuard.require_then] at check <;> exact check.2
  simp only [checkComputeRow, RecursiveGuard.next, HierarchyGuard.success] at valid
  obtain ⟨_,_,_,pos,_,_,_,_,prog,after⟩ := valid
  refine ⟨of_decide_eq_true pos, counters prog, fun active => ?_⟩
  simp only [active, ↓reduceIte, RecursiveGuard.next, HierarchyGuard.success,
    Bool.and_eq_true, decide_eq_true_eq] at after
  exact ⟨after.1, Prod.ext after.2.2.1 after.2.2.2⟩

def ReplayRow (r : Row) : Prop :=
  (∀ ph, Carries r ph → Header r ∧ ScheduleRow r ph ∧
    checkTransportFields r .nvlsAllReduce ph = .ok () ∧ Counters r) ∧
  (r.stageKind = .compute → TimerRelease r) ∧
  ((¬∃ ph, Carries r ph) → checkRow r = .ok ())

theorem replayRow_iff (r : Row) : checkRow r = .ok () ↔ ReplayRow r := by
  constructor
  · intro ok
    refine ⟨fun _ h => ?_, fun kind => timer_release kind ok, fun _ => ok⟩
    obtain ⟨a,b,c⟩ := (event_iff h).mp ok
    exact ⟨a,b,c,(progress c).1⟩
  · intro hr
    by_cases h : ∃ ph, Carries r ph
    · obtain ⟨ph,c⟩ := h
      obtain ⟨a,b,d,_⟩ := hr.1 ph c
      exact (event_iff c).mpr ⟨a,b,d⟩
    · exact hr.2.2 h

theorem replay_iff (rows : List Row) :
    checkRows rows = .ok () ↔
      rows ≠ [] ∧ ∃ rs, canonicalize rows = .ok rs ∧ checkOrdinals rs = .ok () ∧
        checkContinuity rs = .ok () ∧ (∀ r ∈ rs, ReplayRow r) ∧ Global rs := by
  rw [RecursiveGuard.replay_iff]
  simp only [← RecursiveGuard.replayRow_iff, ← replayRow_iff]

end NvlsGuard
