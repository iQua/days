import Proof.QueueHop.Lookup
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace QueueHopProof

open Aeneas Aeneas.Std Result RustQueueHop.image
open LeanGuard.Days LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog.EcmpLog
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.route LeanGuard.Days.LinkReplay.isData
  LeanGuard.Days.LinkReplay.isControl LeanGuard.Days.LinkReplay.physical from LeanGuard.Days.LinkReplay

/-- Same witness representation as TransportProof, specialized to this
    extraction of SimulationImage and its route lookups. -/
def label : PacketKind → String
  | .Data => "data"
  | .Feedback => "feedback"
  | .TcpData _ => "tcp_data"
  | .TcpAck _ => "tcp_ack"
  | .Pfc _ => "pfc"
  | .DcqcnCnp _ => "dcqcn_cnp"
  | .RoceData _ => "roce_data"
  | .RoceAck _ => "roce_ack"
  | .RoceNack _ => "roce_nack"
  | .RocePacingTimer => "roce_pacing_timer"
  | .StageNotify => "stage_notify"
  | .CreditReturn _ => "credit_return"

def runFlow (f : FlowDescriptor) : RunFlow :=
  ⟨f.source.val, f.target.val, f.priority.val, f.feedback_priority.val,
    f.route.val.map UScalar.val, f.reverse_route.val.map UScalar.val⟩

def runLink (l : LinkDescriptor) : RunLink :=
  ⟨l.source.val, l.target.val, l.rate_bps.val, l.propagation_ns.val⟩

theorem path_refines (f : FlowDescriptor) (k : PacketKind) (p : Packet)
    (named : p.kind = label k) (traffic : LeanGuard.Days.LinkReplay.physical p) :
    ∃ path terminal h, RustQueueHop.certificate_capture.packet_kind_name k = ok (toStr p.kind h) ∧
      RustQueueHop.validate.packet_route f k = ok path ∧
      RustQueueHop.validate.packet_terminal f k = ok terminal ∧
      path.val.map UScalar.val = LeanGuard.Days.LinkReplay.route p (runFlow f) ∧
      terminal.val = (if LeanGuard.Days.LinkReplay.isData p then (runFlow f).target
        else (runFlow f).source) := by
  unfold LeanGuard.Days.LinkReplay.route LeanGuard.Days.LinkReplay.isData
  rw [named]
  have bytes : (label k).toByteArray.size ≤ U32.max := by
    rw [U32.max_eq]
    cases k <;> simp only [label] <;> decide +kernel
  cases k <;> first
    | refine ⟨_, _, bytes, rfl, rfl, rfl, ?_, rfl⟩
      simp only [alloc.vec.Vec.deref, Slice.from_val]
      rfl
    | simp [LeanGuard.Days.LinkReplay.physical, LeanGuard.Days.LinkReplay.isControl,
        LeanGuard.Days.LinkReplay.isData, named, label] at traffic

/-- Composition for the outgoing hop's destination. The checked index and
    slice read are Aeneas operations and validate.link is extracted. The
    and_then closure in validate.rs:3011 did not translate. -/
def nextHop (im : SimulationImage) (path : Slice U64) (i : Usize) (terminal : U64) :
    Result (Option U64) := do
  let j ← i + 1#usize
  let next ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U64) path j
  match next with
  | some id =>
    let link ← RustQueueHop.validate.link im id
    ok (link.map (·.source))
  | none => ok (if j = path.len then some terminal else none)

def destination (im : SimulationImage) (path : List U64) (i : Nat) (terminal : U64) : Option U64 :=
  match path[i + 1]? with
  | some id => (lookupLink im id).map (·.source)
  | none => if i + 1 = path.length then some terminal else none

theorem next_hop_refines (im : SimulationImage) (path : Slice U64) (i : Usize) (terminal : U64)
    (width : System.Platform.numBits = 64) :
    nextHop im path i terminal = if i.val = Usize.max then fail .integerOverflow
      else ok (destination im path.val i.val terminal) := by
  by_cases full : i.val = Usize.max
  · have overflow : i + 1#usize = fail .integerOverflow := by
      change UScalar.tryMk .Usize (i.val + 1) = _
      have outside : ¬ UScalar.check_bounds .Usize (i.val + 1) := by
        rw [UScalar.check_bounds_eq_inBounds, full, Usize.max, Usize.numBits]
        change ¬ 2 ^ UScalarTy.Usize.numBits - 1 + 1 < 2 ^ UScalarTy.Usize.numBits
        omega
      simp only [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_right outside, ofOption]
    simp only [nextHop, overflow, bind_fail, full, ite_true]
  have bound := i.hBounds
  obtain ⟨j, add, val⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize)
    (by rw [show (1#usize).val = 1 from rfl, Usize.max, Usize.numBits] at *
        omega))
  rw [show (1#usize).val = 1 from rfl] at val
  simp only [nextHop, add, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, val, destination, ite_eq_right full]
  cases path.val[i.val + 1]? with
  | some id => simp only [link_refines im id width, bind_ok]
  | none => simp only [UScalar.eq_equiv, Slice.len_val, val]

/-- Only the first link descriptor originating at this LP is chosen. -/
theorem outgoing_slot_refines (im : SimulationImage) (path : Slice U64) (source : U64)
    (width : System.Platform.numBits = 64) (i : Usize)
    (run : RustQueueHop.validate.route_outgoing_index im path source = ok (some i)) :
    i.val < path.val.length ∧
    (∃ id link, path.val[i.val]? = some id ∧ RustQueueHop.validate.link im id = ok (some link) ∧
      link.id = id ∧ link.source = source) ∧
    ∀ j < i.val, ∀ id, path.val[j]? = some id → fromNode im source id = false := by
  obtain ⟨ans, found, index⟩ := outgoing_index_refines im path source width
  rw [run, Result.ok.injEq] at found
  subst ans
  obtain ⟨bound, active, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp index.symm
  refine ⟨bound, ?_, ?_⟩
  · simp only [fromNode, Option.any_eq_true, decide_eq_true_eq] at active
    obtain ⟨link, hit, origin⟩ := active
    refine ⟨_, link, List.getElem?_eq_getElem bound, (link_refines im _ width).trans (congrArg ok hit),
      ?_, origin⟩
    exact of_decide_eq_true (Option.filter_eq_some_iff.mp hit).2
  · intro j hj id slot
    rw [List.getElem?_eq_getElem (Nat.lt_trans hj bound)] at slot
    cases slot
    exact Bool.eq_false_iff.mpr (earlier j hj)

end QueueHopProof
