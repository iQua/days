import Proof.Adaptive.Locate
import Proof.Adaptive.Load

/-! # The actual reads made by a probe and its following comparison -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime

def Arrival.probe (a : Arrival) :=
  adaptive.route a.plan.fabric a.x.image.seed a.node.state_slot a.st.decisions
    (UScalar.cast .U64 a.ends.dst) a.ends.last

def Arrival.measure (a : Arrival) (p : U32) :=
  scalar.adaptive.TransitionState.uplink_load a.x a.plan.fabric
    ⟨a.node.state_slot, a.slot⟩ p a.node.id

private theorem drawn {f : spray.SprayFabric} {s d : U32} {n : U64} (seed host : U64)
    (shape : Shape f) (many : 1 < (candidates f s d).length) (room : n.val + 1 < SeededSpec.word) :
    s.val ≠ d.val ∧ ∃ a b, adaptive.route f seed s n host d = ok (some (.Compare a b)) ∧
      a.val ∈ candidates f s d ∧ b.val ∈ candidates f s d := by
  unfold candidates at *
  have ne : s.val ≠ d.val := by
    intro eq
    rw [eq] at many
    cases hk : model f <;> simp [hk, AdaptiveSpec.nextHops] at many
  refine ⟨ne, ?_⟩
  obtain ⟨h, run, order, endBound⟩ := next_hops_refines f s d shape
  rw [← order, length_expand] at many
  obtain ⟨i, j, draw, pos⟩ := samples_refines seed s n h.count many
  have valid := AdaptiveSpec.samples_valid seed.val s.val n.val h.count.val many
  rw [← pos] at valid
  obtain ⟨hi, hj, _⟩ := valid
  obtain ⟨a, left, va⟩ := success (U32.add_spec (x := h.first) (y := i) (by scalar_tac))
  obtain ⟨b, right, vb⟩ := success (U32.add_spec (x := h.first) (y := j) (by scalar_tac))
  have wide : h.count ≠ 1#u32 := by scalar_tac
  have diff : s ≠ d := fun h => ne (congrArg UScalar.val h)
  refine ⟨a, b, ?_, ?_⟩
  · simp only [adaptive.route, diff, ↓reduceIte, run, bind_ok, wide, full_iff, Nat.not_le.mpr room,
      draw, uncurry_apply_pair, left, right]
  · simp only [← order, expand, List.mem_map, List.mem_range]
    exact ⟨⟨i.val, hi, va.symm⟩, ⟨j.val, hj, vb.symm⟩⟩

theorem Comparing.remembered {a ep ports rank hop} (h : Comparing a ep ports rank hop)
    {p : U32} (mem : a.st.memory = some p) : p.val ∈ a.hops := by
  unfold Arrival.hops candidates
  rw [AdaptiveSpec.nextHops_choice _ _ _ h.many]
  apply h.valid p.val
  change a.st.memory.map (·.val) = some p.val
  rw [mem]; rfl

/-- A common value for every read of the same port. The auxiliary
function is used only on candidates, including the remembered one. -/
private theorem measurements {a ep ports rank hop} (h : Comparing a ep ports rank hop) :
    ∃ bytes : U32 → U64, ∀ p : U32, p.val ∈ a.hops →
      a.measure p = ok (.Ok (bytes p)) ∧ (a.sw ports).load p.val = (bytes p).val := by
  have each (p : U32) : ∃ n : U64, p.val ∈ a.hops →
      a.measure p = ok (.Ok n) ∧ (a.sw ports).load p.val = n.val := by
    by_cases mem : p.val ∈ a.hops
    · obtain ⟨n, run, eq⟩ := uplink_load_refines (a := ⟨a.node.state_slot, a.slot⟩)
        (node := a.node.id) (sw := a.sw ports) h.wiring h.packets h.many mem (h.queues p mem)
      exact ⟨n, fun _ => ⟨run, eq.symm⟩⟩
    · exact ⟨0#u64, fun m => (mem m).elim⟩
  choose bytes okRead using each
  exact ⟨bytes, okRead⟩

/-- Both draws use the pre-state. Memory, when present, is measured again. -/
theorem Comparing.selection {a ep ports rank hop} (h : Comparing a ep ports rank hop) :
    ∃ i j x y z p st,
      a.probe = ok (some (.Compare i j)) ∧
      a.measure i = ok (.Ok x) ∧ a.measure j = ok (.Ok y) ∧
      ((a.st.memory = none ∧ z = 0#u64) ∨ ∃ m, a.st.memory = some m ∧ a.measure m = ok (.Ok z)) ∧
      adaptive.choose a.st i j x y z = ok (some (p, st)) ∧
      (a.sw ports).select a.x.image.seed.val a.hops =
        some (p.val, asSwitch a.node.state_slot ports st) ∧
      st.memory = some p ∧ st.decisions.val = a.st.decisions.val + 1 ∧ p.val ∈ a.hops := by
  obtain ⟨ne, i, j, probe, mi, mj⟩ := drawn (s := a.node.state_slot) (d := a.ends.last)
    a.x.image.seed (UScalar.cast .U64 a.ends.dst) h.wiring.shape h.many h.room
  obtain ⟨bytes, read⟩ := measurements h
  obtain ⟨left, vi⟩ := read i mi
  obtain ⟨right, vj⟩ := read j mj
  let z := (a.st.memory.map bytes).getD 0#u64
  have vm : ∀ m ∈ a.st.memory, (a.sw ports).load m.val = z.val := by
    intro m mem
    have eq : a.st.memory = some m := mem
    simpa only [z, eq, Option.map_some, Option.getD_some] using (read m (h.remembered eq)).2
  obtain ⟨p, st, pick, _, saved, count⟩ := choose_refines a.st i j _ _ _ (a.sw ports).load vi vj vm h.room
  have spec := route_refines a.plan.fabric a.x.image.seed a.node.state_slot a.st
    (UScalar.cast .U64 a.ends.dst) a.ends.last ports bytes h.wiring.shape
    (fun q seen => (read q (seen.elim id (fun eq => h.remembered eq))).2)
  have sid : (asSwitch a.node.state_slot ports a.st).id = a.node.state_slot.val := rfl
  unfold z at pick
  simp only [dispatch, probe, bind_ok, pick, Option.map_some, AdaptiveSpec.Switch.route, sid,
    ne, ↓reduceIte, ok.injEq] at spec
  have sel : (a.sw ports).select a.x.image.seed.val a.hops =
      some (p.val, asSwitch a.node.state_slot ports st) := by
    unfold Arrival.sw Arrival.hops candidates
    obtain ⟨⟨q, t⟩, result, same⟩ := Option.map_eq_some_iff.mp spec.symm
    simp only [Prod.mk.injEq, RailSpec.Node.switch.injEq] at same
    rw [result, same.1, same.2]
  have chosen := (AdaptiveSpec.select_valid (model a.plan.fabric) _ a.ends.last.val _ _ _ h.valid sel).1
  refine ⟨i, j, bytes i, bytes j, z, p, st, probe, left, right, ?_, pick, sel, saved, count, chosen⟩
  cases mem : a.st.memory with
  | none => exact .inl ⟨rfl, by simp [z, mem]⟩
  | some m =>
    exact .inr ⟨m, rfl, by simpa only [z, mem, Option.map_some, Option.getD_some] using
      (read m (h.remembered mem)).1⟩

end AdaptiveProof
