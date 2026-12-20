import Proof.Credit.Spec
import Proof.Pfc.ForecastContribution
import Proof.Pfc.ForecastResidents

/-! The validator's return budget for one tracker
(`CreditSpec.returnBound`): one message per packet that can still cross
the controlled hop, in either direction, plus one for an imported batch.
As for the PFC forecast, a successful run computes exactly this count; a
counter overflow is an explicit refusal. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate CreditSpec
open PfcControl.Validated (Enumerates bound)
open PfcControl.Validated.Forecast (Packets Flows Groups Motion Reads Positions dataKind data_kind
  upcoming upcoming_iff crosses first_hop packet_add)

/-- Packets of one direction that have already passed the controlled hop. -/
def past (pos : PayloadId → PacketPosition) (data : Bool) (hop : Nat)
    (xs : List PacketDescriptor) : Nat :=
  (xs.filter fun d => dataKind d.kind == data && !upcoming pos d hop).length

/-- Returns one selected flow can still cause at the controlled hop. -/
def remaining (v : Motion) (link : LinkId) (data : Bool) (i : Usize) : Nat :=
  let (f, n, r) := v.flow i
  let route := if data then f.route else f.reverse_route
  (if data then n else r).val - past v.position data (route.val.idxOf link) (v.residents f.id)

private theorem decrement {a c : U64} (run : a - 1#u64 = ok c) : c.val + 1 = a.val := by
  have h := UScalar.sub_equiv a 1#u64
  simp [run] at h
  omega

variable {R F G S : Type} {next : Packets R} {row : Flows F} {group : Groups G R}
  {index : Positions S} {flows : F} {groups : G} {ctx : S} {v : Motion}

private theorem residents (pos : PayloadId → PacketPosition)
    (position : ∀ id, index.call ctx id = ok (pos id)) (data : Bool) (hop : Usize)
    (pending : List PacketDescriptor) (it : R) (enum : Enumerates next it pending)
    (left out : U64)
    (run : validate.credit.direction_loop0_loop0 next index data ctx left hop it = ok out) :
    out.val + past pos data hop.val pending = left.val := by
  induction pending generalizing it left with
  | nil =>
    obtain ⟨_, empty⟩ := enum
    rw [validate.credit.direction_loop0_loop0] at run
    simp only [empty, bind_ok, uncurry, ok.injEq] at run
    subst run
    simp [past]
  | cons d tail ih =>
    obtain ⟨rest, head, more⟩ := enum
    rw [validate.credit.direction_loop0_loop0] at run
    simp only [head, bind_ok, uncurry, data_kind] at run
    by_cases kind : dataKind d.kind = data
    · simp only [kind, ↓reduceIte, position, bind_ok] at run
      obtain ⟨b, cross, run⟩ := bound run
      have iff := crosses cross
      cases b with
      | true =>
        simp only [↓reduceIte] at run
        have up : upcoming pos d hop.val = true := (upcoming_iff _ _ _).mpr (iff.mp rfl)
        have := ih rest more left run
        simp [past, kind, up] at this ⊢
        exact this
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨smaller, sub, run⟩ := bound run
        have down : upcoming pos d hop.val = false := by
          cases h : upcoming pos d hop.val
          · rfl
          · exact absurd (iff.mpr ((upcoming_iff _ _ _).mp h)) (by simp)
        have step := ih rest more smaller run
        have value := decrement sub
        simp only [past, List.filter_cons, kind, beq_self_eq_true, down, Bool.not_false,
          Bool.and_self, ↓reduceIte, List.length_cons] at step ⊢
        omega
    · simp only [kind, ↓reduceIte] at run
      have := ih rest more left run
      have other : (dataKind d.kind == data) = false := by simp [kind]
      simpa [past, List.filter_cons, other] using this

private theorem flows_loop (reads : Reads next row group index flows groups ctx v)
    (link : LinkId) (selected : Slice Usize) (data : Bool) (frames out : U64) (i : Usize)
    (run : validate.credit.direction_loop0 next row group index link selected data flows groups ctx
      frames i = ok (.Ok (), out)) :
    out.val = frames.val + ((selected.val.drop i.val).map (remaining v link data)).sum := by
  induction h : selected.val.length - i.val generalizing i frames with
  | zero =>
    rw [validate.credit.direction_loop0] at run
    have stop : ¬ i.val < selected.val.length := by omega
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, stop, ↓reduceIte, ok.injEq,
      Prod.mk.injEq] at run
    rw [← run.2, List.drop_eq_nil_of_le (by omega)]
    simp
  | succ k ih =>
    have lt : i.val < selected.val.length := by omega
    rw [validate.credit.direction_loop0] at run
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, lt, ↓reduceIte] at run
    obtain ⟨j, getJ, run⟩ := bound run
    have atJ := PfcControl.Validated.read getJ
    obtain ⟨triple, call, run⟩ := bound run
    have same := reads.flow _ _ call
    obtain ⟨f, n, r⟩ := triple
    have drop : selected.val.drop i.val = j :: selected.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons lt]
      congr 1
      exact Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans atJ)
    obtain ⟨pair, choose, run⟩ := bound run
    obtain ⟨hop, cross, run⟩ := bound run
    obtain ⟨it, grp, run⟩ := bound run
    obtain ⟨left, inner, run⟩ := bound run
    obtain ⟨⟨status, mid⟩, add, run⟩ := bound run
    have enum := reads.packets _ _ grp
    have count := residents v.position reads.position data hop (v.residents f.id) it enum _ _ inner
    have hopEq := first_hop cross
    cases status with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | Ok _ =>
      have sum := packet_add add
      have room : i.val < Usize.max := by scalar_tac
      obtain ⟨i', inc, iv⟩ := PfcControl.Validated.increment i room
      simp [core.result.Result.Insts.CoreOpsTry.branch, inc] at run
      have rest := ih mid i' run (by omega)
      rw [rest, sum, drop, iv]
      have spec : left.val = remaining v link data j := by
        unfold remaining
        rw [← same]
        cases data
        · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at choose
          subst choose
          dsimp only at count hopEq
          have hv : hop.val = f.reverse_route.val.idxOf link := by simpa [alloc.vec.Vec.deref] using hopEq
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hv]
          omega
        · simp only [↓reduceIte, ok.injEq] at choose
          subst choose
          dsimp only at count hopEq
          have hv : hop.val = f.route.val.idxOf link := by simpa [alloc.vec.Vec.deref] using hopEq
          simp only [↓reduceIte]
          rw [← hv]
          omega
      simp [spec]
      omega

/-- A successful budget is `CreditSpec.returnBound` over both selected
directions and the imported batch. -/
theorem work_exact (reads : Reads next row group index flows groups ctx v)
    (ingress : CreditIngressState) (data replies : Slice Usize) (frames : U64)
    (run : validate.credit.work next row group index ingress (data, replies) flows groups ctx =
      ok (.Ok frames)) :
    frames.val = returnBound ((data.val.map (remaining v ingress.controlled_link true)) ++
      (replies.val.map (remaining v ingress.controlled_link false))) ingress.pending_return_units.val := by
  simp only [validate.credit.work, validate.credit.direction, uncurry] at run
  obtain ⟨⟨first, f1⟩, d1, run⟩ := bound run
  cases first with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
    obtain ⟨⟨second, f2⟩, d2, run⟩ := bound run
    cases second with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | Ok _ =>
      have e1 := flows_loop reads ingress.controlled_link data true 0#u64 f1 0#usize d1
      have e2 := flows_loop reads ingress.controlled_link replies false f1 f2 0#usize d2
      simp only [bind_ok, uncurry] at run
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero, show (0#u64).val = 0 from rfl,
        Nat.zero_add] at e1 e2
      by_cases pending : ingress.pending_return_units = 0#u64
      · simp only [pending, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq,
          core.result.Result.Ok.injEq] at run
        subst run
        simp [returnBound, e2, e1, pending]
      · have flag : (ingress.pending_return_units != 0#u64) = true := by simpa using pending
        simp only [flag, ↓reduceIte] at run
        obtain ⟨⟨third, f3⟩, d3, run⟩ := bound run
        cases third with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at run
        | Ok _ =>
          have e3 := packet_add d3
          simp at run
          subst run
          have nz : ingress.pending_return_units.val ≠ 0 := by
            intro h; exact pending (UScalar.eq_of_val_eq (by simpa using h))
          simp [returnBound, e3, e2, e1, nz]

end CreditProof
