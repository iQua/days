import Proof.Dispatch.OnSpec.PortBounds
import Proof.Dispatch.OnSpec.HistorySwitch

/-! # Looking up a queued packet's side table

Only one queue changes at a time. A packet added to or removed from the
LP must therefore be in that queue. The choice of side table for every
other packet is unchanged. -/

namespace DispatchProof.OnSpec.History

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly
open scoped HostArm

variable {ps ps' : List PortRow} {j i id packet : Nat} {p : PortRow}
    {k k' : SwitchArm.Kept} {f : PortRow → PortRow}

theorem inLine_iff : (∃ i, inLine ps id i) ↔ id ∈ PortRow.waiting ps := by
  rw [PortRow.waiting_eq, List.mem_flatMap]
  constructor
  · rintro ⟨i, p, got, mem⟩
    exact ⟨p, List.mem_of_getElem? got, mem⟩
  · rintro ⟨p, has, mem⟩
    obtain ⟨i, got⟩ := List.mem_iff_getElem?.mp has
    exact ⟨i, p, got, mem⟩

theorem inLine_modify (edit : ∀ p, ps[j]? = some p → (id ∈ (f p).queue ↔ id ∈ p.queue)) :
    inLine (ps.modify j f) id = inLine ps id := by
  funext i
  by_cases same : j = i
  · subst i
    cases at' : ps[j]? with
    | none => simp [inLine, at']
    | some p => simp [inLine, at', edit p at']
  · simp [inLine, same]

theorem blocks_same (at' : inLine ps id = inLine ps' id)
    (table : ∀ i, (k.info i).options id = (k'.info i).options id) :
    blocks (some ps) k id = blocks (some ps') k' id := by
  classical
  let pick (P : Nat → Prop) := if h : ∃ j, P j then h.choose else 0
  change (k.info (pick (inLine ps id))).options id = (k'.info (pick (inLine ps' id))).options id
  rw [at', table]

theorem blocks_modified {part : SwitchArm.Kept} (fits : j ≤ k.more.length)
    (edit : ∀ p, ps[j]? = some p → (id ∈ (f p).queue ↔ id ∈ p.queue))
    (table : part.options id = (k.focus j).options id) :
    blocks (some (ps.modify j f)) (k.install j part) id = blocks (some ps) k id := by
  refine blocks_same (inLine_modify edit) (fun i => ?_)
  by_cases same : j = i
  · subst i; rw [Kept.info_install k part fits]; exact table
  · rw [Kept.info_other k part same]

theorem blocks_added (absent : id ∉ PortRow.waiting ps) (joined : id ∈ PortRow.waiting (ps.modify j f)) :
    blocks (some (ps.modify j f)) k id = (k.info j).options id := by
  have mem := inLine_iff.mpr joined
  have which : mem.choose = j := by
    by_contra ne
    obtain ⟨p, at', inside⟩ := mem.choose_spec
    exact absent (inLine_iff.mp ⟨mem.choose, p, by simpa [List.getElem?_modify, Ne.symm ne] using at', inside⟩)
  simp only [blocks, dite_eq_left mem, which]

theorem blocks_sent (waits : id ∈ PortRow.waiting ps) (gone : id ∉ PortRow.waiting (ps.modify j f)) :
    blocks (some ps) k id = (k.info j).options id ∧
    ∃ p, ps[j]? = some p ∧ id ∈ p.queue ∧ id ∉ (f p).queue := by
  have mem := inLine_iff.mpr waits
  have which : mem.choose = j := by
    by_contra ne
    obtain ⟨p, at', inside⟩ := mem.choose_spec
    exact gone (inLine_iff.mp ⟨mem.choose, p, by simp [at', Ne.symm ne], inside⟩)
  have chosen := mem.choose_spec
  rw [which] at chosen
  obtain ⟨p, at', inside⟩ := chosen
  refine ⟨by simp only [blocks, dite_eq_left mem, which], p, at', inside, ?_⟩
  exact fun left => gone (inLine_iff.mp ⟨j, f p, by simp [at'], left⟩)

theorem inserted_other {q : List Nat} (ne : id ≠ packet) :
    id ∈ q.insertIdx i packet ↔ id ∈ q := by
  rcases le_or_gt i q.length with fit | out
  · simp [List.mem_insertIdx fit, ne]
  · rw [List.insertIdx_of_length_lt out]

variable {H M A Y : Type} {r : Setting H M A Y} {s t : MachineState Rows} {x : Rust}
    {a : Raw} {mark : Bool} {slot : Nat} {input : RoleState Rows .switch} {res : TransitionResult Rows .switch}

theorem sides (step : Crossing r s (switchFrame id slot a mark input res) t) :
    Aligned input ∧ Aligned res.nextState := by
  obtain ⟨_, beg⟩ := step.source
  obtain ⟨_, last⟩ := step.result
  have start := aligned beg step.member
  have final := aligned last step.member
  rw [← step.input] at start
  rw [step.here] at final
  exact ⟨start, final⟩

end DispatchProof.OnSpec.History
