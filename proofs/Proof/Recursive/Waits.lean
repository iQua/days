import Proof.Recursive.Exchange

/-! Every send has either an entry or a pair from the preceding round.
The boundary between phases uses the last reduce-scatter round. -/

namespace RecursiveCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open DependencySpec (recursivePosition)

variable {p : Profile} {e a : Edge} {k r j : U32} {S : U64}
  {E T : Type} {ops : scenario.compile.stages.Entries T E} {entries : T}
  {ent : Nat → core.result.Result Waits E}

abbrev Roots (ops : scenario.compile.stages.Entries T E) (entries : T)
    (p : Profile) (ent : Nat → core.result.Result Waits E) :=
  ∀ r : U32, r.val < p.ranks → ops.entry entries r = ok (ent r.val)

/-- A failure is exactly the error at this host's first exchange. -/
def WaitResult (stamp : Stamp) (ent : Nat → core.result.Result Waits E)
    (p : Profile) (e : Edge) : core.result.Result Waits E → Prop
  | .Ok w => WaitsAre stamp ent (stage p e) w
  | .Err err => (stage p e).waits = .entry ∧ ent e.rank = .Err err

private theorem internal (hf : p.fits = true) (he : e ∈ edges p)
    (hp : e.previous p = some a) (stamp : Stamp)
    (hk : k.val = p.depth) (ht : S.val = p.total)
    (hr : r.val = e.rank) (hj : j.val = a.step) :
    ∃ peer bytes x y, scenario.compile.recursive.exchange k S a.gather r j = ok (peer, bytes) ∧
      scenario.compile.recursive.key stamp a.gather r j = ok x ∧
      scenario.compile.recursive.key stamp a.gather peer j = ok y ∧
      WaitResult stamp ent p e (.Ok (.One x, .One y, bytes)) := by
  obtain ⟨ha, ar, _⟩ := previous_mem he hp
  have hra := hr.trans ar.symm
  obtain ⟨peer, bytes, exch, target, size⟩ := exchange_refines hf ha hk ht hra hj
  obtain ⟨x, own, hx⟩ := key_refines stamp a hra hj
  obtain ⟨y, inbound, hy⟩ := key_refines stamp (a.opposite p) target hj
  refine ⟨_, _, x, y, exch, own, inbound, ?_⟩
  simp only [WaitResult, WaitsAre, stage, Edge.waits, hp, Option.map_some]
  exact ⟨x, y, rfl, rfl, hx, hy, size⟩

theorem waits_refines (hf : p.fits = true) (he : e ∈ edges p)
    (roots : Roots ops entries p ent) (stamp : Stamp)
    (hk : k.val = p.depth) (ht : S.val = p.total)
    (hr : r.val = e.rank) (hj : j.val = e.step) :
    ∃ res, scenario.compile.recursive.waits ops entries stamp
      (k, S, p.op == .allReduce) (e.gather, r, j) = ok res ∧
      WaitResult stamp ent p e res := by
  unfold scenario.compile.recursive.waits
  by_cases later : j > 1#u32
  · obtain ⟨prev, sub, val, _⟩ := success (U32.sub_spec (x := j) (y := 1#u32) (by scalar_tac))
    have h : 1 < e.step := by scalar_tac
    have hp : e.previous p = some { e with step := e.step - 1 } := by simp [Edge.previous, h]
    obtain ⟨peer, bytes, x, y, exch, own, inbound, result⟩ :=
      internal (ent := ent) hf he hp stamp hk ht hr (show prev.val = e.step - 1 by rw [val, hj]; rfl)
    refine ⟨_, ?_, result⟩
    simp only at exch own inbound
    simp only [later, ↓reduceIte, sub, exch, own, inbound, bind_ok, uncurry_apply_pair]
  · have h : ¬ 1 < e.step := by scalar_tac
    by_cases cross : e.gather && p.op == .allReduce
    · have hp : e.previous p = some ⟨false, e.rank, p.depth⟩ := by simp [Edge.previous, h, cross]
      obtain ⟨peer, bytes, x, y, exch, own, inbound, result⟩ :=
        internal (ent := ent) hf he hp stamp hk ht hr hk
      obtain ⟨g, op⟩ := Bool.and_eq_true _ _ |>.mp cross
      refine ⟨_, ?_, result⟩
      simp only at exch own inbound
      simp only [later, g, op, ↓reduceIte, exch, own, inbound, bind_ok, uncurry_apply_pair]
    · have hp : e.previous p = none := by simp [Edge.previous, h, cross]
      have en := roots r (by rw [hr]; exact (mem_edges.mp he).2.1)
      refine ⟨ent r.val, ?_, ?_⟩
      · have small : ¬ 1 < j.val := by omega
        cases op : (p.op == .allReduce) <;> cases g : e.gather <;>
          simp [g, op, en, small] at cross ⊢
      · rw [hr]
        cases hx : ent e.rank <;>
          simp [WaitResult, WaitsAre, stage, Edge.waits, hp, recursivePosition, hx]

end RecursiveCompiler
