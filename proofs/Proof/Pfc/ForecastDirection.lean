import Proof.Pfc.ForecastResidents

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.forecast

private theorem irrelevant {m : PfcIngressState} {c d : U8}
    (run : relevant m c d = ok false) :
    enabled m.xoff_threshold_bytes c.val = false ∧ enabled m.xoff_threshold_bytes d.val = false := by
  simp only [relevant, lift, bind_ok, bne_iff_ne] at run
  obtain ⟨x, get, run⟩ := bound run
  split at run
  · simp at run
  rename_i off
  obtain ⟨y, read, run⟩ := bound run
  have a := (read_class get).2
  have b := (read_class read).2
  rw [core.convert.num.FromUsizeU8.from_val_eq] at a b
  simp [enabled, ← a, ← b, not_ne_iff.mp off]
  simpa [UScalar.eq_equiv] using ok.injEq.mp run

/-- Combine the per-flow scan with the check for new packets. The
reverse direction still scans generic replies when its own class is off. -/
theorem direction {R S : Type} {next : Packets R} {it : R} {get : Positions S} {ctx : S}
    {pos : PayloadId → PacketPosition} {m : PfcIngressState} {a b : Flags} {f : FlowDescriptor}
    {data : Bool} {total result : U64} {pending : List PacketDescriptor}
    (position : ∀ id, get.call ctx id = ok (pos id))
    (enum : Enumerates next it pending)
    (run : reachable next get m a f data total it ctx = ok (result, b)) :
    let rows := demand pos m.controlled_link f data total pending
    Marked m.xoff_threshold_bytes a b rows ∧ result.val = charge m.xoff_threshold_bytes rows := by
  unfold reachable at run
  obtain ⟨⟨route, c⟩, selection, run⟩ := bound run
  have choices : route.deref.val = routeFor f data ∧ c = classFor f data := by
    cases data <;> simp at selection <;> simp [← selection.1, ← selection.2, routeFor, classFor,
      alloc.vec.Vec.deref]
  obtain ⟨path, rfl⟩ := choices
  simp only [uncurry] at run
  obtain ⟨keep, check, run⟩ := bound run
  cases keep
  case false =>
    obtain ⟨off, generic⟩ := irrelevant check
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    have idle := disabled (before := a) (pos := pos) m.controlled_link total pending off generic
    exact ⟨idle.1, idle.2.symm⟩
  case true =>
    simp only [↓reduceIte, lift, bind_ok] at run
    obtain ⟨hop, cross, run⟩ := bound run
    have step := first_hop cross
    rw [path] at step
    obtain ⟨⟨mid, generated, count⟩, scan, run⟩ := bound run
    obtain ⟨remaining, marked, counted⟩ :=
      resident_count (f := f) position enum scan
    simp only [uncurry, bne_iff_ne] at run
    obtain ⟨limit, threshold, run⟩ := bound run
    obtain ⟨hc, eq⟩ := read_class threshold
    let i := core.convert.num.FromUsizeU8.from (classFor f data)
    have width : i.val = (classFor f data).val := core.convert.num.FromUsizeU8.from_val_eq _
    let last : List Traffic := [⟨i.val, generated.val⟩]
    have finish : Marked m.xoff_threshold_bytes mid b last ∧
        result.val = count.val + charge m.xoff_threshold_bytes last := by
      have idle (skip : limit = 0#u64 ∨ generated = 0#u64)
          (stop : ok (count, mid) = ok (result, b)) :
          Marked m.xoff_threshold_bytes mid b last ∧
          result.val = count.val + charge m.xoff_threshold_bytes last := by
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ok.injEq.mp stop
        have none := no_marks (a := mid) (x := m.xoff_threshold_bytes) (rows := last) (by
          change limit.val = Admission.word m.xoff_threshold_bytes i.val at eq
          intro e mem
          rw [List.mem_singleton.mp mem]
          rcases skip with off | zero
          · left; simp [enabled, ← eq, off]
          · right; simp [zero])
        exact ⟨none.1, by rw [none.2, Nat.add_zero]⟩
      split at run
      case isFalse off => exact idle (.inl (not_ne_iff.mp off)) run
      case isTrue on =>
        split at run
        case isFalse zero => exact idle (.inr (not_ne_iff.mp zero)) run
        case isTrue positive =>
          obtain ⟨after, change, run⟩ := bound run
          obtain ⟨sum, add, run⟩ := bound run
          obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ ok.injEq.mp run
          have limitOn : enabled m.xoff_threshold_bytes i.val := by
            change limit.val = Admission.word m.xoff_threshold_bytes i.val at eq
            simpa [enabled, ← eq, UScalar.eq_equiv] using on
          have active := emit hc limitOn
            (show generated.val ≠ 0 by simpa [UScalar.eq_equiv] using positive) change
          exact ⟨active.1, by rw [show charge _ last = _ from active.2]; exact plus add⟩
    have left : total.val - (directed data pending).length = generated.val := by omega
    change Marked _ _ _ (demand ..) ∧ _ = charge _ (demand ..)
    rw [demand, ← step, left, ← width, charge_append]
    refine ⟨marked.append finish.1, ?_⟩
    simpa [counted, last] using finish.2

end PfcControl.Validated.Forecast
