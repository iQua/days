import Proof.Pfc.ForecastTraffic
import Proof.Pfc.ForecastLedger

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc.forecast
open Admission (Counters word packetClass)

abbrev Positions (S : Type) := core.ops.function.Fn S PayloadId PacketPosition

theorem read_class {x : Counters} {i : Usize} {v : U64}
    (run : x.index_usize i = ok v) : i.val < 8 ∧ v.val = word x i.val := by
  have h : i.val < 8 := by
    by_contra! bad
    have off : x.val[i.val]? = none := List.getElem?_eq_none (by simpa using bad)
    simp [Array.index_usize, off] at run
  rw [Admission.index_slot _ _ h, ok.injEq] at run
  rw [← run, Admission.word_at _ _ h]
  exact ⟨h, rfl⟩

theorem plus {a b c : U64} (run : a + b = ok c) : c.val = a.val + b.val := by
  have ok := UScalar.add_equiv a b
  simp [run] at ok
  exact ok.2.1

private theorem hop_index {route : Slice LinkId} {link : LinkId} {hop : Usize}
    (i : Usize) (run : crossing_loop route link i = ok hop) :
    hop.val = i.val + (route.val.drop i.val).idxOf link := by
  rw [crossing_loop] at run
  obtain ⟨k, index, run⟩ := bound run
  obtain ⟨inside, atHop⟩ := List.getElem?_eq_some_iff.mp (read index)
  rw [List.drop_eq_getElem_cons inside, atHop, List.idxOf_cons]
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    LinkId.Insts.CoreCmpPartialEqLinkId.eq] at run
  simp only [← UScalar.eq_equiv] at run
  by_cases same : k = link
  · simp [same] at run
    rw [← run]
    simp [same]
  · simp [same] at run
    obtain ⟨next, inc, succ⟩ := increment i (by scalar_tac)
    simp only [inc, bind_ok] at run
    have rest := hop_index next run
    rw [succ] at rest
    simp [same]
    omega
termination_by route.val.length - i.val
decreasing_by omega

theorem first_hop {route : Slice LinkId} {link : LinkId} {hop : Usize}
    (run : crossing route link = ok hop) : hop.val = route.val.idxOf link := by
  simpa using hop_index 0#usize run

variable {R S : Type} {next : Packets R} {it : R} {get : Positions S} {ctx : S}
  {pos : PayloadId → PacketPosition} {x : Counters} {a b : Flags} {f : FlowDescriptor}
  {data : Bool} {hop : Usize} {total count generated final : U64}

/-- Every element of the ordinary resident group is visited once. In
particular a disabled or already-past resident consumes one unit of the
transport total, but contributes no monitored arrival. -/
theorem resident_count {pending : List PacketDescriptor}
    (position : ∀ id, get.call ctx id = ok (pos id))
    (enum : Enumerates next it pending)
    (run : reachable_loop next get x a f.id f.source f.target f.priority f.feedback_priority
      f.dctcp f.route f.reverse_route data it ctx hop total count = ok (b, generated, final)) :
    generated.val + (directed data pending).length = total.val ∧
    Marked x a b (passing pos f data hop.val pending) ∧
    final.val = count.val + charge x (passing pos f data hop.val pending) := by
  induction pending generalizing it a total count with
  | nil =>
    obtain ⟨_, empty⟩ := enum
    rw [reachable_loop] at run
    simp only [empty, bind_ok, uncurry, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    simp [directed, passing]
  | cons d tail ih =>
    obtain ⟨rest, head, more⟩ := enum
    rw [reachable_loop] at run
    simp only [head, bind_ok, uncurry, data_kind, bne_iff_ne] at run
    split at run
    case isTrue different =>
      simpa [directed, passing, different] using ih more run
    case isFalse same =>
      have dir := not_ne_iff.mp same
      obtain ⟨left, used, run⟩ := bound run
      have restTotal := UScalar.sub_equiv total 1#u64
      simp [used] at restTotal
      obtain ⟨c, priority, classId, _⟩ := Admission.packet_priority_refines f d.kind
      simp only [priority, bind_ok, lift] at run
      obtain ⟨limit, threshold, run⟩ := bound run
      obtain ⟨hc, eq⟩ := read_class threshold
      rw [core.convert.num.FromUsizeU8.from_val_eq, classId] at eq
      let here := if upcoming pos d hop.val then [Traffic.mk (packetClass f d.kind) 1] else []
      have partition : passing pos f data hop.val (d :: tail) =
          here ++ passing pos f data hop.val tail := by
        unfold here
        split <;> simp [passing, directed, *]
      rw [partition, charge_append]
      suffices step : ∃ mid n,
          Marked x a mid here ∧ n.val = count.val + charge x here ∧
          reachable_loop next get x mid f.id f.source f.target f.priority f.feedback_priority
            f.dctcp f.route f.reverse_route data rest ctx hop left n = ok (b, generated, final) by
        obtain ⟨mid, n, marks, number, advance⟩ := step
        obtain ⟨restSize, marked, value⟩ := ih more advance
        have direct : directed data (d :: tail) = d :: directed data tail := by
          simp [directed, dir]
        rw [direct, List.length_cons]
        exact ⟨by omega, marks.append marked, by omega⟩
      split at run
      case isFalse off =>
        have disabled : enabled x (packetClass f d.kind) = false := by
          simp [enabled, ← eq, not_ne_iff.mp off]
        have idle := no_marks (a := a) (x := x) (rows := here) (by
          unfold here
          split <;> simp [disabled])
        exact ⟨a, count, idle.1, by rw [idle.2, Nat.add_zero], run⟩
      case isTrue on =>
        have enabledClass : enabled x (core.convert.num.FromUsizeU8.from c).val := by
          simp only [enabled, core.convert.num.FromUsizeU8.from_val_eq, classId, ← eq]
          simpa [UScalar.eq_equiv] using on
        simp only [position, bind_ok] at run
        obtain ⟨alive, checked, run⟩ := bound run
        have ahead := (crosses checked).trans (upcoming_iff pos d hop.val).symm
        split at run
        case isFalse past =>
          have empty : here = [] := ite_eq_right (mt ahead.mpr past)
          exact ⟨a, count, by rw [empty]; simp, by rw [empty]; simp, run⟩
        case isTrue yes =>
          obtain ⟨mid, write, run⟩ := bound run
          obtain ⟨n, inc, run⟩ := bound run
          obtain ⟨marks, number⟩ := emit hc enabledClass (Nat.one_ne_zero) write
          rw [core.convert.num.FromUsizeU8.from_val_eq, classId] at marks number
          have one : here = [⟨packetClass f d.kind, 1⟩] := ite_eq_left (ahead.mp yes)
          rw [one]
          exact ⟨mid, n, marks, by rw [number]; exact plus inc, run⟩

end PfcControl.Validated.Forecast
