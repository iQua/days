import Proof.Credit.Units
import Proof.Pfc.Park
import Proof.Pfc.ValidatedTable

/-! Partial wake on a host credit return. Every parked queue pair is
tested against the same post-return balance with the size of its own next
payload, which may be a short last packet. Nothing is spent at restart. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec
open LeanGuard.Days (Roce.packetSize)

/-- The spec's `wakes` for the sender row at a table position. -/
def restartable (c : CreditEgressState) (r : RoceGenerator) : Bool :=
  decide (LeanGuard.Days.Roce.packetSize (PfcControl.Grid.senderConfig r) r.next_psn.val ≤
    c.available_credits.val * c.unit_bytes.val)

/-- Every parked position holds a RoCE sender. -/
def Senders (table : Slice FlowGeneratorState) (rs : Nat → RoceGenerator)
    (entries : List (Usize × Usize)) : Prop :=
  ∀ e ∈ entries, ∃ g, table.val[e.1.val]? = some g ∧ g.kind = .Roce (rs e.1.val)

private theorem loop (node : NodeId) (c : CreditEgressState) (hq : 0 < c.unit_bytes.val)
    (rs : Nat → RoceGenerator) (parked : Slice (Usize × Usize)) (table : Slice FlowGeneratorState)
    (senders : Senders table rs parked.val) (i : Usize) (acc : alloc.vec.Vec (Usize × Usize))
    (room : acc.val.length ≤ i.val) :
    ∃ out, credit.wakeups_loop node c parked table none acc i = ok (.Ok out) ∧
      out.val = acc.val ++ (parked.val.drop i.val).filter fun e => restartable c (rs e.1.val) := by
  rw [credit.wakeups_loop.eq_def]
  by_cases more : i.val < parked.val.length
  · obtain ⟨⟨pos, cls⟩, slot⟩ : ∃ e, parked.val[i.val]? = some e := ⟨_, List.getElem?_eq_getElem more⟩
    have rest : parked.val.drop i.val = (pos, cls) :: parked.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons more]
      simp [List.getElem?_eq_getElem more] at slot
      rw [slot]
    obtain ⟨g, get, roce⟩ := senders (pos, cls) (List.mem_of_getElem? slot)
    dsimp only at get roce
    have index : stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index
        (stage_index.ProbedTable.mk table) pos = ok g := PfcControl.Validated.at_index get
    obtain ⟨n, units, iff⟩ := PfcControl.Park.needed c (rs pos.val) hq
    have next : credit.next_units node c g none = ok (.Ok n) := by
      simp only [credit.next_units, roce, credit.roce_units, selective.find_sender, bind_ok]
      rw [units]
      simp
    have bound : parked.val.length ≤ Usize.max := parked.property
    obtain ⟨j, step, jv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have jv : j.val = i.val + 1 := by simpa using jv
    have here : i < parked.len := by simpa [UScalar.lt_equiv, Slice.len_val] using more
    simp only [here, ↓reduceIte, PfcControl.Validated.at_index slot, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    by_cases h : c.available_credits ≥ n
    · have pass : restartable c (rs pos.val) = true := by
        simp only [restartable, decide_eq_true_eq]; rw [Nat.mul_comm]; exact iff.mp h
      obtain ⟨acc', push, value⟩ := Protocols.success
        (alloc.vec.Vec.push_spec acc (pos, cls) (by omega))
      obtain ⟨out, run, eq⟩ := loop node c hq rs parked table senders j acc'
        (by rw [value, jv]; simp; omega)
      refine ⟨out, by simp [index, next, show n.val ≤ c.available_credits.val from h, push, step, run], ?_⟩
      rw [eq, value, jv, rest, List.filter_cons_of_pos (by simpa using pass)]
      simp
    · have fail : ¬ restartable c (rs pos.val) = true := by
        simp only [restartable, decide_eq_true_eq]; rw [Nat.mul_comm]; exact mt iff.mpr h
      obtain ⟨out, run, eq⟩ := loop node c hq rs parked table senders j acc (by omega)
      refine ⟨out, by simp [index, next, show ¬n.val ≤ c.available_credits.val from h, step, run], ?_⟩
      rw [eq, jv, rest, List.filter_cons_of_neg (by simpa using fail)]
  · have done : ¬ i < parked.len := by simpa [UScalar.lt_equiv, Slice.len_val] using more
    exact ⟨acc, by simp [done], by simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt more)]⟩
termination_by parked.val.length - i.val
decreasing_by all_goals omega

/-- The restart set is exactly the parked pairs whose next payload fits,
in enumeration order. The caller sorts it by generator position. -/
theorem wakeups_refines (node : NodeId) (c : CreditEgressState) (hq : 0 < c.unit_bytes.val)
    (rs : Nat → RoceGenerator) (parked : Slice (Usize × Usize))
    (table : stage_index.ProbedTable FlowGeneratorState)
    (senders : Senders table.items rs parked.val) :
    ∃ out, credit.wakeups node c parked table none = ok (.Ok out, table) ∧
      out.val = parked.val.filter fun e => restartable c (rs e.1.val) := by
  obtain ⟨out, run, eq⟩ := loop node c hq rs parked table.items senders 0#usize
    (alloc.vec.Vec.new _) (by simp)
  exact ⟨out, by simp [credit.wakeups, run], by simpa using eq⟩

/-- `restartable` is the specification's `wakes` for the pair built from that row. -/
theorem fits_wakes (c : CreditEgressState) (r : RoceGenerator) (q : PfcControl.Host.Pair)
    (config : q.config = PfcControl.Grid.senderConfig r) (psn : q.before.nextPsn = r.next_psn.val) :
    restartable c r = wakes (balance c) q := by
  simp [restartable, wakes, balance, config, psn]

/-- Removal from the parked set of the restarted class only. -/
theorem take_refines {P : Type} (inst : pfc.reception.Parked P) (pos cls : Usize)
    (sets : Array P 8#usize) (h : cls.val < 8) (after : P)
    (remove : inst.remove (sets.val[cls.val]'(by simpa using h)) pos = ok after) :
    credit.take inst (pos, cls) sets = ok (pos, sets.set cls after) := by
  have get := Array.index_mut_usize_spec sets cls (by simpa using h)
  obtain ⟨⟨x, back⟩, run, rfl, put⟩ := Protocols.success get
  simp [credit.take, run, remove, put]

end CreditProof
