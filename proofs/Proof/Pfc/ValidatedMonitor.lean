import Proof.Pfc.ValidatedTable
import Proof.Pfc.AdmissionRefinement

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate.pfc

abbrev Bit := LinkId × U8 × NodeId
abbrev Declare (D : Type) := core.ops.function.FnMut D Bit Unit
abbrev Resident (F : Type) :=
  core.ops.function.Fn F PayloadId (FlowDescriptor × PacketDescriptor × Option LinkId)

/-- Primitive insertion in the controller index keyed by egress and class. -/
structure Declarations {D : Type} (put : Declare D) where
  member : D → Bit → Prop
  insert : ∀ d k t, put.call_mut d k = ok ((), t) →
    ∀ x, member t x ↔ member d x ∨ x = k

def authorizes (owner : NodeId) (m : PfcIngressState) (k : Bit) : Prop :=
  k.1 = m.controlled_link ∧ k.2.2 = owner ∧ k.2.1.val < 8 ∧
    (Admission.monitors m k.2.1.val).xoff ≠ 0

/-- Unfiltered inventory at the physical queue. -/
structure Waiters where
  packet : PayloadId → PacketDescriptor
  flow : FlowId → FlowDescriptor
  incoming : PacketDescriptor → Option LinkId

def Waiters.matching (w : Waiters) (link : LinkId) : Admission.Inventory := fun id =>
  let d := w.packet id
  if w.incoming d = some link then some (w.flow d.flow, d) else none

def Waiters.resolves {F : Type} (w : Waiters) (get : Resident F) (ctx : F) (id : PayloadId) : Prop :=
  let d := w.packet id
  let f := w.flow d.flow
  get.call ctx id = ok (f, d, w.incoming d) ∧ f.priority.val < 8 ∧ f.feedback_priority.val < 8

variable {D F : Type} {put : Declare D} (decl : Declarations put)
  {get : Resident F} {ctx : F} {initial final : D} {owner : NodeId}
  {m : PfcIngressState} {controlled : LinkDescriptor}

private abbrev filterLink (get : Resident F) (put : Declare D) :=
  monitor.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionPairShared6FlowDescriptorShared7PacketDescriptor
    get put

private theorem resolves (put : Declare D) (w : Waiters) (m : PfcIngressState)
    (id : PayloadId) (raw : w.resolves get ctx id) :
    Admission.Resolved (filterLink get put) (ctx, m) (w.matching m.controlled_link) id := by
  obtain ⟨read, data, feedback⟩ := raw
  simp only [Admission.Resolved,
    monitor.closure.Insts.CoreOpsFunctionFnTuplePayloadIdOptionPairShared6FlowDescriptorShared7PacketDescriptor.call,
    read, bind_ok, uncurry, Waiters.matching]
  cases incoming : w.incoming (w.packet id) with
  | none => simp
  | some link =>
    by_cases same : link = m.controlled_link <;>
      simp [LinkId.Insts.CoreCmpPartialEqLinkId.eq, same, data, feedback]

private theorem declarations {initial : D} (i : Usize) (id : controlled.id = m.controlled_link)
    (run : monitor_loop put controlled initial owner m i = ok final) (k : Bit) :
    decl.member final k ↔ decl.member initial k ∨ (i.val ≤ k.2.1.val ∧ authorizes owner m k) := by
  rw [monitor_loop] at run
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 by rfl] at run
  split at run
  · rename_i hi
    simp only [Admission.index_slot _ i hi, bind_ok, lift, bne_iff_ne] at run
    obtain ⟨⟨link, mid⟩, call, run⟩ := bound run
    obtain ⟨next, inc, succ⟩ := increment i (by scalar_tac)
    simp only [inc, bind_ok, uncurry] at run
    have current : (Admission.monitors m i.val).xoff =
        (m.xoff_threshold_bytes.val[i.val]'(by simpa using hi)).val := by
      rw [Admission.monitor_at _ i hi]
      rfl
    have effect : link = controlled ∧
        (decl.member mid k ↔ decl.member initial k ∨
          (i.val = k.2.1.val ∧ authorizes owner m k)) := by
      split at call
      · rename_i enabled
        obtain ⟨⟨_, changed⟩, inserted, call⟩ := bound call
        simp only [uncurry, ok.injEq, Prod.mk.injEq] at call
        obtain ⟨rfl, rfl⟩ := call
        rw [decl.insert _ _ _ inserted]
        rw [Ne, UScalar.eq_equiv, ← current] at enabled
        change (Admission.monitors m i.val).xoff ≠ 0 at enabled
        refine ⟨rfl, or_congr_right ?_⟩
        constructor
        · rintro rfl
          simp [authorizes, narrow _ hi, hi, enabled, id]
        · rintro ⟨eq, linkId, controller, _⟩
          exact Prod.ext (linkId.trans id.symm) (Prod.ext
            ((UScalar.eq_equiv _ _).mpr (by rw [narrow _ hi, eq])) controller)
      · rename_i disabled
        simp only [ok.injEq, Prod.mk.injEq] at call
        obtain ⟨rfl, rfl⟩ := call
        rw [not_ne_iff, UScalar.eq_equiv, ← current] at disabled
        refine ⟨rfl, ?_⟩
        have off : ¬(i.val = k.2.1.val ∧ authorizes owner m k) := by
          rintro ⟨eq, _, _, _, on⟩
          rw [eq] at disabled
          exact on disabled
        simp [off]
    rw [effect.1] at run
    rw [declarations next id run k, effect.2, or_assoc, ← or_and_right]
    apply or_congr_right
    apply and_congr_left
    omega
  · rename_i stop
    rw [← ok.injEq.mp run]
    have no : ¬(i.val ≤ k.2.1.val ∧ authorizes owner m k) := by
      rintro ⟨lower, _, _, upper, _⟩
      omega
    simp [no]
termination_by 8 - i.val
decreasing_by omega

private theorem measured {left right : Slice PayloadId} {delay : U64} {reachable : Admission.Counters}
    (id : controlled.id = m.controlled_link)
    (run : monitor get put (owner, m) controlled delay reachable (left, right) ctx initial =
      ok (.Ok (), final)) :
    validate_ingress (filterLink get put) m controlled delay reachable (left, right) (ctx, m) =
      ok (.Ok ()) ∧
    ∀ k, decl.member final k ↔ decl.member initial k ∨ authorizes owner m k := by
  rw [monitor] at run
  obtain ⟨status, tested, run⟩ := bound run
  cases status with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨out, recorded, run⟩ := bound run
    simp only [ok.injEq, Prod.mk.injEq, true_and] at run
    subst out
    refine ⟨tested, fun k => ?_⟩
    simpa using declarations decl 0#usize id recorded k

/-- The real queue's two slices supply the occupancy. The link filter
and the complete controller registration are both inside the extracted
entry. Every enabled class has a valid monitor and covers the link-wide
frame envelope used by the reserve calculation. -/
theorem checked_monitor (w : Waiters) (left right : Slice PayloadId)
    (reverse : LinkDescriptor) (delay : U64) (reachable : Admission.Counters)
    (id : controlled.id = m.controlled_link)
    (time : reverse.delay_ns 64#u64 = ok (.Ok delay))
    (lookup : ∀ x ∈ left.val ++ right.val, w.resolves get ctx x)
    (run : monitor get put (owner, m) controlled delay reachable (left, right) ctx initial =
      ok (.Ok (), final)) :
    (∀ k, decl.member final k ↔ decl.member initial k ∨ authorizes owner m k) ∧
    ∀ p : Usize, ∀ h : p.val < 8,
      let q := Threshold.monitor m p h
      let waiting := (left.val ++ right.val).filterMap
        (Admission.waitingFrame (w.matching m.controlled_link))
      let reaction := Admission.reaction controlled delay
      Threshold.Valid q ∧
      Admission.validPriority q (Admission.waitingBytes waiting p.val)
        (Admission.word reachable p.val) reaction.lineBytes ∧
      (q.xoff ≠ 0 → Admission.word reachable p.val ≤ q.frame) ∧
      ∀ prev first wire last : Nat, prev < q.xoff → q.xoff ≤ prev + first →
        first ≤ q.frame → wire ≤ reaction.lineBytes → last ≤ q.frame →
        Threshold.overflow { q with occupancy := prev + first + wire, asserted := true } last =
          false := by
  obtain ⟨measured, index⟩ := measured decl id run
  refine ⟨index, ?_⟩
  · intro p h q waiting reaction
    have raw := fun x hx => resolves put w m x (lookup x hx)
    obtain ⟨valid, pass, room⟩ :=
      Admission.accepted_priority controlled reverse delay reachable time raw measured p h
    have elapsed := TimeProof.delay_ns_refines reverse 64#u64
    simp only [TimeProof.Refines, time, show (64#u64).val = 64 from rfl] at elapsed
    split_ifs at elapsed <;> simp at elapsed
    rw [← elapsed] at pass room
    refine ⟨valid, pass, ?_, room⟩
    intro on
    unfold q at on
    rw [Admission.validPriority, ite_eq_right on] at pass
    exact (of_decide_eq_true pass).2.2.2.2.1

include decl in
/-- Natural-index form used by the traffic and trace bounds. -/
theorem monitors_valid (w : Waiters) {left right : Slice PayloadId}
    {reverse : LinkDescriptor} {delay : U64} {reachable : Admission.Counters}
    (id : controlled.id = m.controlled_link)
    (time : reverse.delay_ns 64#u64 = ok (.Ok delay))
    (lookup : ∀ x ∈ left.val ++ right.val, w.resolves get ctx x)
    (run : monitor get put (owner, m) controlled delay reachable (left, right) ctx initial =
      ok (.Ok (), final)) :
    ∀ p, p < 8 → Threshold.Valid (Admission.monitors m p) := by
  intro p hp
  have bound : p < 2^UScalarTy.Usize.numBits := by scalar_tac
  let i : Usize := UScalar.ofNatCore p bound
  have eq : i.val = p := UScalar.ofNatCore_val_eq bound
  rw [← eq, Admission.monitor_at m i (by omega)]
  exact ((checked_monitor decl w left right reverse delay reachable id time lookup run).2 i
    (by omega)).1

/-- The successful calls to the controller-building pass, on the actual
queues, with link IDs already established by lane validation. -/
inductive Indexed {D F : Type} (put : Declare D) (get : Resident F) :
    D → List (NodeId × PfcIngressState) → D → Prop
  | nil (d : D) : Indexed put get d [] d
  | cons {a b c : D} {owner : NodeId} {m : PfcIngressState} {link : LinkDescriptor}
      {left right : Slice PayloadId} {delay : U64} {reachable : Admission.Counters}
      {ctx : F} {xs : List (NodeId × PfcIngressState)}
      (id : link.id = m.controlled_link)
      (checked : monitor get put (owner, m) link delay reachable (left, right) ctx a = ok (.Ok (), b))
      (rest : Indexed put get b xs c) : Indexed put get a ((owner, m) :: xs) c

theorem indexed_iff {xs : List (NodeId × PfcIngressState)}
    (built : Indexed put get initial xs final) (k : Bit) :
    decl.member final k ↔ decl.member initial k ∨ ∃ x ∈ xs, authorizes x.1 x.2 k := by
  induction built with
  | nil => simp
  | cons id checked _ ih =>
    rw [ih, (measured decl id checked).2]
    simp [or_assoc]

abbrev Holders (E : Type) := core.ops.function.FnMut E Unit (Option (Usize × NodeId))
abbrev Permitted (P : Type) := core.ops.function.Fn P (Usize × NodeId) Bool

/-- Every initially held controller on either a switch or a host must
be authorized by an enabled class on this particular egress. -/
theorem held_declared {P E : Type} {next : Holders E} {permitted : Permitted P}
    {arg : P} {it : E} {entries : List (Usize × NodeId)} {xs : List (NodeId × PfcIngressState)}
    (built : Indexed put get initial xs final)
    (empty : ∀ k, ¬decl.member initial k)
    (link : LinkId) (enum : Enumerates next it entries)
    (contains : ∀ p n, (p, n) ∈ entries → ∀ value,
      permitted.call arg (p, n) = ok value →
      (value = true ↔ decl.member final (link, UScalar.cast .U8 p, n)))
    (run : undeclared next permitted it arg = ok none) :
    ∀ p n, (p, n) ∈ entries →
      ∃ x ∈ xs, authorizes x.1 x.2 (link, UScalar.cast .U8 p, n) := by
  unfold undeclared at run
  induction entries generalizing it with
  | nil => simp
  | cons x tail ih =>
    obtain ⟨i, controller⟩ := x
    obtain ⟨rest, head, tailRead⟩ := enum
    rw [undeclared_loop] at run
    simp only [head, bind_ok, uncurry] at run
    obtain ⟨value, matched, run⟩ := bound run
    split at run
    · rename_i yes
      intro p n hp
      rcases List.mem_cons.mp hp with here | later
      · cases here
        have present := (contains _ _ (.head _) _ matched).mp yes
        exact ((indexed_iff decl built _).mp present).resolve_left (empty _)
      · exact ih tailRead (fun a b hab => contains a b (.tail _ hab)) run p n later
    · simp at run

end PfcControl.Validated
