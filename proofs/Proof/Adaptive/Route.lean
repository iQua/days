import Proof.Adaptive.Decision
import Proof.Adaptive.Candidates

/-! # From a probe and current queue loads to one routing decision -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime

/-- Read the switch identity and ports from the environment and the two
persistent routing fields from the extracted state. -/
def asSwitch (s : U32) (ports : RailSpec.Node → QueueSpec.Port) (st : adaptive.AdaptiveState) :
    AdaptiveSpec.Switch :=
  { id := s.val, port := ports, memory := st.memory.map (·.val), decisions := st.decisions.val }

/-- Compose the extracted probe and commit. Direct routes leave the routing
state alone. Only a comparison requires reading the queues. -/
def dispatch (f : spray.SprayFabric) (seed : U64) (s : U32) (st : adaptive.AdaptiveState)
    (host : U64) (d : U32) (ports : RailSpec.Node → QueueSpec.Port) (bytes : U32 → U64) :
    Result (Option (RailSpec.Node × AdaptiveSpec.Switch)) := do
  let probe ← adaptive.route f seed s st.decisions host d
  match probe with
  | none => ok none
  | some (.Host h) => ok (some (.host h.val, asSwitch s ports st))
  | some (.Switch p) => ok (some (.switch p.val, asSwitch s ports st))
  | some (.Compare a b) =>
    let answer ← adaptive.choose st a b (bytes a) (bytes b) ((st.memory.map bytes).getD 0#u64)
    ok (answer.map fun (p, next) => (.switch p.val, asSwitch s ports next))

private theorem select_many (sw : AdaptiveSpec.Switch) (seed : Nat) (xs : List Nat)
    (many : 2 ≤ xs.length) :
    sw.select seed xs =
      if sw.decisions + 1 ≥ SeededSpec.word then none
      else
        let (i, j) := AdaptiveSpec.samples seed sw.id sw.decisions xs.length
        let out := AdaptiveSpec.choose sw.load xs[i]! xs[j]! sw.memory
        some (out, {sw with memory := some out, decisions := sw.decisions + 1}) := by
  match xs with
  | [] | [_] => simp at many
  | _ :: _ :: _ => rfl

private theorem index_expand (h : adaptive.NextHops) (i : Nat) (lt : i < h.count.val) :
    (expand h)[i]! = h.first.val + i := by
  rw [getElem!_pos _ _ (by rw [length_expand]; exact lt)]
  simp [expand]

private theorem read_port (h : adaptive.NextHops) (i p : U32) (lt : i.val < h.count.val)
    (val : p.val = h.first.val + i.val) : p.val ∈ expand h := by
  simp only [expand, List.mem_map, List.mem_range]
  exact ⟨i.val, lt, val.symm⟩

/-- A whole decision, including empty candidate sets and the last counter
value. Either direction may supply the target. Only candidate loads and a
remembered load need to agree with the port state. -/
theorem route_refines (f : spray.SprayFabric) (seed : U64) (s : U32) (st : adaptive.AdaptiveState)
    (host : U64) (d : U32) (ports : RailSpec.Node → QueueSpec.Port) (bytes : U32 → U64)
    (shape : Shape f)
    (loads : ∀ p : U32, p.val ∈ AdaptiveSpec.nextHops (model f) s.val d.val ∨ st.memory = some p →
      (asSwitch s ports st).load p.val = (bytes p).val) :
    dispatch f seed s st host d ports bytes =
      ok (AdaptiveSpec.Switch.route (model f) seed.val (asSwitch s ports st)
        {host := host.val, leaf := d.val}) := by
  have sid : (asSwitch s ports st).id = s.val := rfl
  have sn : (asSwitch s ports st).decisions = st.decisions.val := rfl
  unfold dispatch adaptive.route AdaptiveSpec.Switch.route
  by_cases localHost : s.val = d.val
  · simp only [UScalar.eq_equiv, sid, localHost, ↓reduceIte, bind_ok]
  obtain ⟨h, hops, exactHops, bound⟩ := next_hops_refines f s d shape
  rw [← exactHops] at loads
  have remote : s ≠ d := fun eq => localHost (congrArg UScalar.val eq)
  have countOne : h.count = 1#u32 ↔ h.count.val = 1 := UScalar.eq_equiv _ _
  simp only [remote, sid, localHost, ↓reduceIte, hops, bind_ok, ← exactHops, countOne, full_iff]
  by_cases single : h.count.val = 1
  · have onlyHop : expand h = [h.first.val] := by simp [expand, single]
    simp only [single, ↓reduceIte, onlyHop, bind_ok, AdaptiveSpec.Switch.select, Option.map_some]
  by_cases empty : h.count.val = 0
  · have noHop : expand h = [] := by simp [expand, empty]
    have none := samples_none seed s st.decisions h.count (by omega)
    by_cases full : st.decisions.val + 1 ≥ SeededSpec.word <;>
      simp [single, noHop, full, none, AdaptiveSpec.Switch.select]
  have many : 2 ≤ h.count.val := by omega
  rw [select_many _ _ _ (by rw [length_expand]; exact many)]
  simp only [single, ↓reduceIte, length_expand, sid, sn]
  by_cases full : st.decisions.val + 1 ≥ SeededSpec.word
  · simp only [full, ↓reduceIte, bind_ok, Option.map_none]
  have room := Nat.lt_of_not_ge full
  obtain ⟨i, j, draw, positions⟩ := samples_refines seed s st.decisions h.count many
  have valid := AdaptiveSpec.samples_valid seed.val s.val st.decisions.val h.count.val many
  rw [← positions] at valid
  obtain ⟨hi, hj, _⟩ := valid
  obtain ⟨a, addA, va⟩ := success (U32.add_spec (x := h.first) (y := i) (by scalar_tac))
  obtain ⟨b, addB, vb⟩ := success (U32.add_spec (x := h.first) (y := j) (by scalar_tac))
  have memory : ∀ p ∈ st.memory,
      (asSwitch s ports st).load p.val = ((st.memory.map bytes).getD 0#u64).val := by
    intro p hp
    have eq : st.memory = some p := hp
    rw [eq, Option.map_some, Option.getD_some]
    exact loads p (.inr eq)
  obtain ⟨p, next, choose, vp, remembered, vn⟩ := choose_refines st a b _ _ _
    (asSwitch s ports st).load (loads a (.inl (read_port h i a hi va)))
    (loads b (.inl (read_port h j b hj vb))) memory room
  simp only [full, ↓reduceIte, draw, bind_ok,
    Option.map_some, ← positions, index_expand h _ hi, index_expand h _ hj, ← va, ← vb]
  simp [addA, addB, choose, asSwitch, remembered, vn, vp]

end AdaptiveProof
