import Proof.QueueOrder.Fifo
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace QueueOrderProof

open Aeneas Aeneas.Std Result
open RustQueueOrder.scalar RustQueueOrder.image
open LeanGuard.Days LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.select LeanGuard.Days.LinkReplay.eligible
  LeanGuard.Days.LinkReplay.priority from LeanGuard.Days.LinkReplay

private def controllers (p : PfcQueueState) : List (Nat × List Nat) :=
  p.paused_by_controller.val.zipIdx.map (fun e => (e.2, e.1.map (·.val)))

/-- A representation change from eight indexed controller sets to the
    LeanGuard map. Controller order has no effect on eligibility. -/
def mask (p : PfcQueueState) : Semantics.Pfc.PauseMask :=
  Std.HashMap.ofList (controllers p)

theorem mask_controllers (p : PfcQueueState) (i : Nat) :
    (mask p).getD i [] = (p.paused_by_controller.val[i]?.getD []).map (·.val) := by
  have names : (controllers p).map Prod.fst = List.range 8 := by
    rw [controllers, List.map_map]
    change p.paused_by_controller.val.zipIdx.map Prod.snd = List.range 8
    rw [List.zipIdx_map_snd, pause_count, List.range_eq_range']
  rw [mask]
  cases h : p.paused_by_controller.val[i]? with
  | none =>
    have bound := List.getElem?_eq_none_iff.mp h
    rw [pause_count] at bound
    exact Std.HashMap.getD_ofList_of_contains_eq_false (by simp [names, bound])
  | some xs =>
    have distinct : ((controllers p).map Prod.fst).Nodup := by rw [names]; exact List.nodup_range
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at distinct
    refine Std.HashMap.getD_ofList_of_mem (k := i) (by simp)
      (distinct.imp (fun ne => beq_eq_false_iff_ne.mpr ne)) ?_
    exact List.mem_map.mpr ⟨(xs, i), List.mem_zipIdx_iff_getElem?.mpr h, rfl⟩

theorem available_eligible (p : PfcQueueState) (i : Nat) :
    available p i = Semantics.Pfc.eligible (mask p) i := by
  rw [available, Semantics.Pfc.eligible, mask_controllers, List.isEmpty_map]

theorem first_eligible_refines (q : PfcClassOrder) (p : PfcQueueState) (xs : List Entry)
    (tracks : Tracks q xs) (fits : xs.length ≤ Usize.max) :
    ∃ slot, q.first_unpaused_position p = ok slot ∧
      slot.map (·.val) = xs.findIdx? (fun x => Semantics.Pfc.eligible (mask p) x.1) := by
  simpa only [available_eligible] using first_by_scan_refines q p xs tracks fits

private abbrev pauseTest :=
  pfc_any_paused.closure.Insts.CoreOpsFunctionFnMutTupleShared1BTreeSetNodeIdGlobalBool

theorem any_paused_refines (p : PfcQueueState) :
    pfc_any_paused p = ok (p.paused_by_controller.val.any (fun xs => !xs.isEmpty)) := by
  have trace := slice_trace p.paused_by_controller.to_slice
  rw [Aeneas.Std.Array.val_to_slice] at trace
  obtain ⟨rest, run⟩ := trace.any pauseTest () (fun xs => !xs.isEmpty) (by
    intro xs _
    simp [pfc_any_paused.closure.Insts.CoreOpsFunctionFnMutTupleShared1BTreeSetNodeIdGlobalBool.call_mut,
      RustQueueOrder.alloc.collections.btree.set.BTreeSet.is_empty])
  simp [pfc_any_paused, lift, core.slice.Slice.iter,
    RustQueueOrder.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, run]

theorem any_paused_eligible_refines (p : PfcQueueState) :
    ∃ b, pfc_any_paused p = ok b ∧
      (b = true ↔ ∃ i < 8, Semantics.Pfc.eligible (mask p) i = false) := by
  refine ⟨_, any_paused_refines p, ?_⟩
  simp only [List.any_eq_true, Bool.not_eq_true', ← available_eligible, available]
  constructor
  · rintro ⟨xs, mem, active⟩
    obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp get
    rw [pause_count] at bound
    exact ⟨i, bound, by rw [get]; exact active⟩
  · rintro ⟨i, bound, active⟩
    have valid : i < p.paused_by_controller.val.length := by rwa [pause_count]
    have get := List.getElem?_eq_getElem valid
    exact ⟨_, List.mem_iff_getElem?.mpr ⟨i, get⟩, by rw [get] at active; exact active⟩

/-- The physical position names the packet whose flow gives the entry's
    priority. This checks both packet and flow lookups on the replay side. -/
def Represents (net : Network) (packets : Packets) (x : Entry) (pos : Position) : Prop :=
  ∃ (packet : Packet) (flow : RunFlow),
    lookup packets pos.1 "waiting packet" = .ok packet ∧
    lookup net.flows packet.flow "flow" = .ok flow ∧
    LeanGuard.Days.LinkReplay.priority packet flow = x.1

def SamePauses (p : PfcQueueState) (ps : Pauses) (id : Nat) : Prop :=
  ∀ i < 8, ((ps.getD (id, i) {}).controllers).Perm ((mask p).getD i [])

private theorem scan_replay (net : Network) (packets : Packets) (p : PfcQueueState)
    (ps : Pauses) (id : Nat) (same : SamePauses p ps id)
    (xs : List Entry) (waiting : List Position)
    (valid : ∀ x ∈ xs, x.1 < 8)
    (related : List.Forall₂ (Represents net packets) xs waiting) :
    waiting.findM? (LeanGuard.Days.LinkReplay.eligible net packets ps id) =
      .ok ((xs.findIdx? (fun x => Semantics.Pfc.eligible (mask p) x.1)).bind
        (fun i => waiting[i]?)) := by
  induction related with
  | nil => rfl
  | @cons x pos xs waiting related _ ih =>
    obtain ⟨packet, flow, found, located, priority⟩ := related
    have eq : LeanGuard.Days.LinkReplay.eligible net packets ps id pos =
        .ok (Semantics.Pfc.eligible (mask p) x.1) := by
      simp only [LeanGuard.Days.LinkReplay.eligible, found, located, priority,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Semantics.Pfc.eligible,
        (same x.1 (valid x (by simp))).isEmpty_eq]
    specialize ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    rw [List.findM?.eq_2, eq, List.findIdx?_cons]
    cases Semantics.Pfc.eligible (mask p) x.1 <;>
      simp [Bind.bind, Except.bind, Pure.pure, Except.pure, ih, Option.bind_map]

/-- The extracted FIFO slot indexes precisely the packet selected by the
    original private replay, including the updated logical queue. -/
theorem replay_select_refines (q : PfcClassOrder) (p : PfcQueueState) (xs : List Entry)
    (net : Network) (packets : Packets) (ps : Pauses) (id line : Nat) (state : Queue)
    (fifo : state.scheduler = .fifo)
    (tracks : Tracks q xs) (fits : xs.length ≤ Usize.max)
    (related : List.Forall₂ (Represents net packets) xs state.waiting)
    (same : SamePauses p ps id) :
    ∃ slot, q.first_unpaused_position p = ok slot ∧
      let chosen := slot.bind (fun i => state.waiting[i.val]?)
      let waiting := chosen.elim state.waiting state.waiting.erase
      LeanGuard.Days.LinkReplay.select net packets ps id line state =
        .ok ({state with ready := false, busy := chosen, waiting}, chosen) := by
  obtain ⟨slot, run, index⟩ := first_eligible_refines q p xs tracks fits
  have agreement := scan_replay net packets p ps id same xs state.waiting tracks.valid related
  rw [← index, Option.bind_map] at agreement
  refine ⟨slot, run, ?_⟩
  simp only [LeanGuard.Days.LinkReplay.select, fifo, agreement, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Function.comp_def]

end QueueOrderProof
