import Proof.Dispatch.OnSpec.Through
import Proof.Dispatch.PathChange

/-! # Strict order of the switch arrivals for one packet

A later arrival is beyond every LP that held a copy at the cut, at or
beyond the destination of any initial arrival, and strictly beyond every
earlier arrival of the same packet. The order is the LP course, not a
comparison of times. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {body : Body Rows} {q last : Queue H M}
    {before after : MachineState Rows} {y : Y} {final : Rust} {frames : List (Frame Rows)}
    {v u : Visit H M Rust} {i j : Nat}

def hop (r : Setting H M A Y) (v : Visit H M Rust) : Nat :=
  (r.course v.parent.payload.val).idxOf v.parent.target.val

/-- The positions that the saved queues, busy slots and pending events
    do not already put behind this packet. -/
def Remaining (r : Setting H M A Y) (p k : Nat) : Prop :=
  (∀ m ∈ r.image.nodes, ∀ s, stateAt? r.image m = some s →
    p ∈ s.wireCopies → (r.course p).idxOf m.id < k) ∧
  (∀ a ∈ r.events, a.kind = .RemoteArrival → a.payload.val = p →
    (r.course p).idxOf a.target.val ≤ k)

def Ordered (r : Setting H M A Y) : Prop :=
  ∀ (i : Nat) v, r.log[i]? = some v → v.parent.kind = .RemoteArrival →
    Remaining r v.parent.payload.val (hop r v) ∧
    ∀ (j : Nat) u, j < i → r.log[j]? = some u → u.parent.kind = .RemoteArrival →
      u.parent.payload = v.parent.payload → hop r u < hop r v

private theorem least_at {f : Frame Rows}
    (across : Through (Across r.image body r.shape r.d.cut) before frames after)
    (at' : frames[i]? = some f) :
    ∃ x s, Synced r.image r.shape x s ∧
      IsLeastEligible (FelSpec.Eligible r.image.stopTimeNs r.d.cut) f.parent s.pending := by
  induction across generalizing i with
  | done => simp at at'
  | next first _ ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj at'
      obtain ⟨x, sync⟩ := first.source
      exact ⟨x, _, sync, first.step.1.1⟩
    | succ i => exact ih at'

private theorem cut_at (m : Machine r)
    (unique : (r.log.map Visit.parent).Nodup) (at' : r.log[i]? = some v)
    {x : Rust} {s : MachineState Rows} (sync : Synced r.image r.shape x s)
    (least : IsLeastEligible (FelSpec.Eligible r.image.stopTimeNs r.d.cut) (project r.c.marks v.parent) s.pending) :
    ∃ done, r.log.take i = done ∧ CutHistory r.image r.facts.counter r.course s
      (parentsOf r.c.marks done) (emittedBy r.c.marks done) := by
  classical
  have stage : r.During x s := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨done, rest, q, _, _, _, _, _, split, calls, rep, _, _, _, _, _, history, _⟩ := stage.here
  cases calls with
  | done guard =>
    rw [m.stop] at guard
    exact absurd least.2.1 (stopped r.c rep.model rep.size guard _ least.1)
  | @step _ _ _ _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ guard pop _ _ _ _ _ _ _ =>
    rw [m.stop] at guard
    obtain ⟨_, here, _⟩ := selected r.c rep.model rep.size guard pop
    have is := project_injective (least_unique rep.machine.1 least here)
    have index : i = done.length := by
      have one : (r.log.map Visit.parent)[i]? = some v.parent := by rw [List.getElem?_map, at']; rfl
      have two : (r.log.map Visit.parent)[done.length]? = some v.parent := by
        rw [List.getElem?_map, split, List.getElem?_append_right le_rfl, Nat.sub_self, is]
        rfl
      exact (Trip.index_at unique one).symm.trans (Trip.index_at unique two)
    exact ⟨done, by rw [index, split, List.take_left], history⟩

theorem ordered (m : Machine r)
    (exec : Execution r.c r.d r.image body r.shape q before r.x₀ y last final r.log frames after)
    (across : Through (Across r.image body r.shape r.d.cut) before frames after) : Ordered r := by
  have paired : r.log.map (fun v => project r.c.marks v.parent) = frames.map Frame.parent := by
    have := congrArg (List.map Prod.fst) exec.batches
    simpa [List.map_map, Function.comp_def, Visit.view, Frame.observation] using this
  have laws := exec.protocol.laws
  have order := canonicalSerialExecution_keyOrdered r.image _ laws.ids laws.oracle laws.targets laws.descriptors
    (child_obligations (realized body)).1 _ _ _ _ exec.start.machine exec.serial.1.1
  rw [← paired] at order
  have unique : (r.log.map Visit.parent).Nodup := by
    apply List.pairwise_map.mpr
    refine (List.pairwise_map.mp order).imp ?_
    intro u v early same
    rw [same] at early
    exact EventKey.lt_irrefl _ early
  intro i v at' remote
  have view := congrArg (·[i]?) paired
  simp only [List.getElem?_map, at', Option.map_some] at view
  obtain ⟨f, there, eq⟩ := Option.map_eq_some_iff.mp view.symm
  obtain ⟨x, s, sync, least⟩ := least_at across there
  rw [eq] at least
  obtain ⟨done, split, history⟩ := cut_at m unique at' sync least
  have arrives : Arrives (project r.c.marks v.parent) := .inl (congrArg EventProof.kind remote)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n member state row held
    exact (history.held _ member _ row _ held).later _ least.1 arrives rfl
  · intro a mem came same
    have stage : r.During x s := sync.valid.2.2.2.2.2.2.2.2.2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, gone, _⟩ := stage.here
    have ahead := (gone a (.inl mem)).came (.inl (congrArg EventProof.kind came))
    unfold hop
    rw [← same]
    exact ahead.comes _ least.1 arrives same.symm
  · intro j u earlier atU previous same
    have mem : u ∈ done := by
      rw [← split]
      exact List.mem_of_getElem? (i := j) (by rw [List.getElem?_take_of_lt earlier, atU])
    have past := (history.called _ (List.mem_map_of_mem (f := fun v => project r.c.marks v.parent) mem)).2
      (congrArg EventProof.kind previous)
    have lt := past.later _ least.1 arrives (congrArg UScalar.val same.symm)
    change (r.course u.parent.payload.val).idxOf u.parent.target.val <
      (r.course u.parent.payload.val).idxOf v.parent.target.val at lt
    unfold hop
    rw [same] at lt ⊢
    exact lt

end DispatchProof.OnSpec.Adaptive
