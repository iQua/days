import Proof.Credit.Units
import Proof.Pfc.Park
import Proof.Pfc.ValidatedTable

/-! Partial wake on a host credit return. Every parked queue pair is
tested against the same post-return balance with the size of its own next
payload, which may be a short last packet. Nothing is spent at restart. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec
open PfcControl.Validated (Enumerates)
open LeanGuard.Days (Roce.packetSize)

abbrev Parked (S : Type) := core.ops.function.FnMut S Unit (Option (Usize × Usize))
abbrev Generators (T : Type) := core.ops.function.Fn T Usize FlowGeneratorState

/-- The spec's `wakes` for the sender row at a table position. -/
def restartable (c : CreditEgressState) (r : RoceGenerator) : Bool :=
  decide (LeanGuard.Days.Roce.packetSize (PfcControl.Grid.senderConfig r) r.next_psn.val ≤
    c.available_credits.val * c.unit_bytes.val)

/-- Every parked position holds a RoCE sender. -/
def Senders {T : Type} (read : Generators T) (ctx : T) (rs : Nat → RoceGenerator)
    (entries : List (Usize × Usize)) : Prop :=
  ∀ e ∈ entries, ∃ g, read.call ctx e.1 = ok g ∧ g.kind = .Roce (rs e.1.val)

variable {S T : Type} {parked : Parked S} {read : Generators T} {ctx : T}

private theorem loop (node : NodeId) (c : CreditEgressState) (hq : 0 < c.unit_bytes.val)
    (rs : Nat → RoceGenerator) (entries : List (Usize × Usize)) (it : S)
    (acc : alloc.vec.Vec (Usize × Usize))
    (enum : Enumerates parked it entries) (senders : Senders read ctx rs entries)
    (room : acc.val.length + entries.length ≤ Usize.max) :
    ∃ out, credit.wakeups_loop parked read node c it ctx acc = ok (.Ok out) ∧
      out.val = acc.val ++ entries.filter fun e => restartable c (rs e.1.val) := by
  induction entries generalizing it acc with
  | nil =>
    obtain ⟨done, last⟩ := enum
    exact ⟨acc, by rw [credit.wakeups_loop.eq_def]; simp [last], by simp⟩
  | cons e rest ih =>
    obtain ⟨pos, cls⟩ := e
    obtain ⟨next, call, more⟩ := enum
    obtain ⟨g, get, roce⟩ := senders (pos, cls) (by simp)
    dsimp only at get roce
    have tail : Senders read ctx rs rest := fun x h => senders x (by simp [h])
    obtain ⟨n, units, iff⟩ := PfcControl.Park.needed c (rs pos.val) hq
    simp only [UScalar.lt_equiv] at units
    simp only [List.length_cons] at room
    rw [credit.wakeups_loop.eq_def]
    simp only [call, bind_ok]
    by_cases h : c.available_credits ≥ n
    · have pass : restartable c (rs pos.val) = true := by
        simp only [restartable, decide_eq_true_eq]; rw [Nat.mul_comm]; exact iff.mp h
      obtain ⟨acc', push, value⟩ := Protocols.success
        (alloc.vec.Vec.push_spec acc (pos, cls) (by omega))
      obtain ⟨out, run, eq⟩ := ih next acc' more tail (by rw [value]; simp; omega)
      have h' : n.val ≤ c.available_credits.val := h
      refine ⟨out, by simp [h', push, run, get, roce, units], ?_⟩
      simp [eq, value, pass]
    · have fail : restartable c (rs pos.val) = false := by
        simp only [restartable, decide_eq_false_iff_not]; rw [Nat.mul_comm]; exact mt iff.mpr h
      obtain ⟨out, run, eq⟩ := ih next acc more tail (by omega)
      have h' : ¬ n.val ≤ c.available_credits.val := h
      refine ⟨out, by simp [h', run, get, roce, units], ?_⟩
      simp [eq, fail]

/-- The restart set is exactly the parked pairs whose next payload fits,
in enumeration order. The caller sorts it by generator position. -/
theorem wakeups_refines (node : NodeId) (c : CreditEgressState) (hq : 0 < c.unit_bytes.val)
    (rs : Nat → RoceGenerator) (entries : List (Usize × Usize)) (it : S)
    (enum : Enumerates parked it entries) (senders : Senders read ctx rs entries)
    (room : entries.length ≤ Usize.max) :
    ∃ out, credit.wakeups parked read node c it ctx = ok (.Ok out) ∧
      out.val = entries.filter fun e => restartable c (rs e.1.val) := by
  obtain ⟨out, run, eq⟩ := loop node c hq rs entries it (alloc.vec.Vec.new _) enum senders
    (by simpa using room)
  exact ⟨out, by simpa [credit.wakeups] using run, by simpa using eq⟩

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
