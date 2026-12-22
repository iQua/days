import Proof.Broadcast.Guard
import Proof.Broadcast.Volume
import Proof.Hierarchy.GuardReplay
import Batteries.Tactic.OpenPrivate

/-! A progress row identifies a stripe and one hop. At group replay the
canonical flow ID comes from the channel's terminal rank. A hidden first
hop and a gated one use exactly the same ID in the relay's wait. -/

namespace BroadcastGuard

open LeanGuard.Days.Collective LeanGuard.Days.CollectiveEventLog BroadcastSpec
open RecursiveGuard (Header Global)
open HierarchyGuard (Counters counters)
open private RecursiveGuard.require_then RecursiveGuard.next RecursiveGuard.replayRow_iff
  from Proof.Recursive.GuardReplay
open private HierarchyGuard.success from Proof.Hierarchy.GuardReplay

variable {p : Profile} {e : Edge}

def terminal (p : Profile) (k : Nat) := predecessor (p.ring k) p.ranks p.root

def ordinal (p : Profile) (e : Broadcast.Edge) :=
  Broadcast.ordinal p.ranks (terminal p e.channel) e.channel e.rank

theorem ordinal_eq (h : p.valid = true) (he : e ∈ edges p) :
    ordinal p (wire e) = (edges p).idxOf e :=
  (edge_index h he).symm

theorem gate_ids (h : p.valid = true) (he : e ∈ edges p)
    (base : Nat) (entry : Recursive.Waits Nat) :
    (layout p).gate (wire e) (fun x => base + ordinal p x) entry =
    required p e (fun x => base + (edges p).idxOf x) entry := by
  rw [gate h he, required, required]
  cases hw : e.wait p with
  | none => rfl
  | some f => simp only [Function.comp_apply, ordinal_eq h (wait_mem h he hw)]

theorem root_iff (h : p.valid = true) (he : e ∈ edges p) :
    rootPosition .broadcast .broadcast e.step = true ↔ e.wait p = none := by
  simp [rootPosition, Algorithm.firstPhase, wait_none h he]

def Outside (base size : Nat) (w : Recursive.Waits Nat) : Prop :=
  (∀ i ∈ w.1, i < base ∨ base + size ≤ i) ∧
  (∀ i ∈ w.2.1, i < base ∨ base + size ≤ i)

theorem matches_iff (h : p.valid = true) (he : e ∈ edges p) (base : Nat)
    (entry actual : Recursive.Waits Nat) :
    let id := fun f => base + (edges p).idxOf f
    Broadcast.matchesLog p.root e.rank base p.count (e.chunk p).2 (some entry)
      ((e.wait p).map id) actual = true ↔
    actual = required p e id entry ∧ (e.wait p = none → Outside base p.count entry) := by
  dsimp only
  cases hw : e.wait p with
  | none =>
    have eq : e.rank = p.root := received_none.mp hw
    simp [Broadcast.matchesLog, eq, required, hw, Outside, List.all_eq_true]
    grind
  | some f =>
    simp [Broadcast.matchesLog, required, hw, wait_chunk h he hw]

def ScheduleRow (r : Row) (ph : Phase) : Prop :=
  let n := r.groupSize
  let c := r.groupStages / (n - 1)
  r.rank < n ∧ 0 < r.step ∧ r.step < n ∧ ph = .broadcast ∧ n < 2^32 ∧
    r.channel < c ∧ c ≤ r.declaredTotalBytes ∧ r.declaredTotalBytes < 2^64 ∧
    r.groupStages = c * (n - 1) ∧ r.groupStages < 2^32 ∧
    (r.chunkOffsetBytes, r.chunkBytes) = stripe r.declaredTotalBytes c r.channel ∧
    if r.step = 1 then r.localPredecessors ≠ [] ∧
      (r.inboundPredecessors = [] ↔ r.inboundPredecessorBytes = 0)
    else r.localPredecessors = [] ∧ r.inboundPredecessors.length = 1 ∧
      r.inboundPredecessorBytes = r.chunkBytes

theorem row_iff (r : Row) (ph : Phase) :
    broadcastRow r ph = true ↔ ScheduleRow r ph := by
  have same : r.inboundPredecessors.isEmpty = (r.inboundPredecessorBytes == 0) ↔
      (r.inboundPredecessors = [] ↔ r.inboundPredecessorBytes = 0) := by
    rw [Bool.eq_iff_iff]
    simp
  by_cases hs : r.step = 1 <;>
    simp [broadcastRow, ScheduleRow, legalPosition, Algorithm.isRecursive, chunkBounds,
      stripe, hs, and_assoc, same]

theorem transport_iff (row : Row) (ph : Phase) :
    checkTransportRow row .broadcast ph = .ok () ↔
      ScheduleRow row ph ∧ checkTransportFields row .broadcast ph = .ok () := by
  rw [checkTransportRow, ← row_iff]
  cases h : broadcastRow row ph <;> simp [LeanGuard.Shared.require, Algorithm.isRecursive]
  intro eq
  cases eq

theorem policy (row : Row) :
    policiesAgree row .broadcast = true ↔
      row.channelPolicy = some .broadcast ∧ row.chunkPolicy = some .equalRemainderLast := by
  cases ch : row.channelPolicy <;> cases cp : row.chunkPolicy <;> simp [policiesAgree, ch, cp]

def Carries (row : Row) (ph : Phase) : Prop :=
  row.stageKind.isTransport = true ∧ row.algorithm = some .broadcast ∧
    row.collectivePhase = some ph

theorem event_iff {row : Row} {ph : Phase} (c : Carries row ph) :
    checkRow row = .ok () ↔ Header row ∧ ScheduleRow row ph ∧
      checkTransportFields row .broadcast ph = .ok () := by
  obtain ⟨ht,ha,hp⟩ := c
  rw [← transport_iff, checkRow, RecursiveGuard.require_then, RecursiveGuard.require_then]
  cases kind : row.stageKind <;>
    simp [Header, kind, ha, hp, StageKind.isTransport, and_assoc] at ht ⊢ <;>
    split <;> rw [RecursiveGuard.require_then] <;> simp_all

theorem progress {r : Row} {ph : Phase} (h : checkTransportFields r .broadcast ph = .ok ()) :
    Counters r ∧ r.channelPolicy = some .broadcast ∧ r.chunkPolicy = some .equalRemainderLast := by
  simp only [checkTransportFields, RecursiveGuard.next, HierarchyGuard.success] at h
  exact ⟨counters h.2.2.2.1, (policy r).mp h.2.1⟩

/-- Once a relay starts with zero local credits, each accepted event can
only come from its unique inbound transfer. The counter reaches the end of
the stripe exactly on release. -/
theorem relay {r : Row} (c : Carries r .broadcast) (ok : checkRow r = .ok ())
    (later : r.step ≠ 1) (initial : r.beforeLocalCompleted = 0) :
    r.cause = .inboundArrival ∧ r.inboundPredecessors = [r.causeFlowId] ∧
    r.causeTotalBytes = r.chunkBytes ∧ r.afterLocalCompleted = 0 ∧
    r.beforeInboundBytes < r.chunkBytes ∧ r.afterInboundBytes ≤ r.chunkBytes ∧
    (r.activated = true ↔ r.afterInboundBytes = r.chunkBytes) := by
  obtain ⟨_,spec,fields⟩ := (event_iff c).mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,gate⟩ := spec
  rw [ite_eq_right later] at gate
  obtain ⟨acks,len,size⟩ := gate
  obtain ⟨id,ins⟩ := List.length_eq_one_iff.mp len
  obtain ⟨_,credit,bytes,active⟩ := (progress fields).1
  simp only [checkTransportFields, RecursiveGuard.next, HierarchyGuard.success] at fields
  have valid := fields.2.2.2.1
  cases cause : r.cause <;>
    simp only [checkProgress, RecursiveGuard.next, cause, HierarchyGuard.success,
      Bool.and_eq_true, decide_eq_true_eq] at valid
  · simp [acks] at valid
  · simp [cause,acks,ins,size,initial] at valid credit active ⊢
    grind

theorem completion {r : Row} (c : Carries r .broadcast) :
    isCompletion r = true ∧ isInboundCompletion r = true := by
  obtain ⟨ht,ha,hp⟩ := c
  simp [isCompletion, isInboundCompletion, ht, ha, hp]

/-- Without a local completion, a ring or all-to-all entry must name
an observed broadcast or NVLS multicast transfer to this host. The common group checks
also require the other channels and their full byte sum. -/
theorem terminal_evidence {r : Row} {ls : EntryLookups}
    (empty : r.localPredecessors = [])
    (succ : r.algorithm.any (fun a => a.isRing || a == .allToAll) = true)
    (ok : checkEntryPredecessors ls r = .ok ()) :
    ∃ id ∈ r.inboundPredecessors, ∃ src, ls.flow? id = some src ∧
      (src.algorithm = some .broadcast ∨
       src.algorithm = some .nvlsAllReduce ∧ src.collectivePhase = some .broadcast) ∧
      src.targetNode = r.nodeId := by
  have need : (r.localPredecessors.isEmpty &&
      r.algorithm.any (fun a => a.isRing || a == .allToAll)) = true := by simp [empty,succ]
  rw [checkEntryPredecessors, ite_eq_left need, RecursiveGuard.require_then] at ok
  have seen := ok.1
  rw [terminalEntry,List.any_eq_true] at seen
  obtain ⟨id,hid,held⟩ := seen
  cases read : ls.flow? id with
  | none => simp [read] at held
  | some src => exact ⟨id,hid,src,read,by simpa [read] using held⟩

/-- For an external RoCE send that has no release row, a known first
packet size takes precedence over the successor's own transport settings. -/
theorem entry_mtu (r : Row) (group : Option Nat) (source : Nat → Option Row)
    (inferred : Nat → Option Nat) (bytes : Nat)
    (root : isRoot r = true) (kind : r.causeKind = .roce)
    (hidden : source r.causeFlowId = none) (packet : inferred r.causeFlowId = some bytes) :
    replayOf group source inferred r = .goBackN bytes := by
  simp [replayOf,kind,hidden,packet,root]

def ReplayRow (r : Row) : Prop :=
  (∀ ph, Carries r ph → Header r ∧ ScheduleRow r ph ∧
    checkTransportFields r .broadcast ph = .ok () ∧ Counters r) ∧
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

end BroadcastGuard
