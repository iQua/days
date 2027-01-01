import Proof.Dispatch.Assembly

/-! # Matching a model frame to its raw switch input

The driver reuses a timer buffer. Clearing it makes the state returned
by the preceding call identical to the input of this call. Ordering
makes the lookup by parent unambiguous. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {c : Containers H M A} {d : Driver A Rust Y}
    {q last : Queue H M} {x z final : Rust} {y : Y} {old ts} {log : List (Visit H M Rust)}
    {i : Nat} {v : Visit H M Rust}

def Invoked (d : Driver A Rust Y) (z : Rust) (v : Visit H M Rust) : Prop :=
  ∃ n h old, scalar.dispatch_target d.nodes v.parent = ok (.Ok (n, h)) ∧
    d.ops.dispatch_into z n h v.parent old = ok (.Ok (), v.shown, v.children)

private theorem invoked (calls : Calls c d q x y old ts log last final) (take : Into.Takes d) :
    ∀ i v z, log[i]? = some v → StartsAt d x log i z → Invoked d z v := by
  induction calls with
  | done => simp
  | @step q x y old timers a popped n h shown children y' next requests mid out rest last final _ _ target dispatch _ taken _ _ _ ih =>
    rintro (_ | i) v z at' start
    · obtain rfl := Option.some.inj at'
      cases start
      exact ⟨n, h, old, target, dispatch⟩
    apply ih i v z at'
    cases i with
    | zero =>
      obtain ⟨prev, _, _, row, called⟩ := start
      obtain rfl := Option.some.inj row
      rw [take] at called taken
      exact (Into.take called).1.trans (Into.take taken).1.symm
    | succ => exact start

open Classical in
/-- The call identified by the full event key and packet. -/
noncomputable def eventCall (log : List (Visit H M Rust)) (a : Raw) : Option (Visit H M Rust) :=
  log.find? fun v => decide (v.parent = a)

theorem eventCall_of (order : log.Pairwise fun u v => u.parent ≠ v.parent) (mem : v ∈ log) :
    eventCall log v.parent = some v := by
  classical
  induction log with
  | nil => cases mem
  | cons u us ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [eventCall]
    · simpa [eventCall, head v mem] using ih tail mem

private theorem lookup (take : Into.Takes d) (order : log.Pairwise fun u v => u.parent ≠ v.parent)
    (at' : log[i]? = some v) (start : StartsAt d x log i z) :
    Into.emptied (beforeEvent x log v.parent) = Into.emptied z := by
  classical
  induction i generalizing log x with
  | zero =>
    cases log with
    | nil => cases at'
    | cons u us =>
      obtain rfl := Option.some.inj at'
      cases start
      simp [beforeEvent]
  | succ i ih =>
    cases log with
    | nil => cases at'
    | cons u us =>
      have at'' : us[i]? = some v := at'
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp order
      have diff := head v (List.mem_of_getElem? at'')
      have skip : beforeEvent x (u :: us) v.parent = beforeEvent u.shown us v.parent := by
        unfold beforeEvent
        rw [List.takeWhile_cons_of_pos (by simpa using diff)]
        cases us.takeWhile (fun w => decide (w.parent ≠ v.parent)) <;> simp
        rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)]
        rfl
      rw [skip]
      cases i with
      | zero =>
        obtain ⟨prev, _, _, row, called⟩ := start
        obtain rfl := Option.some.inj row
        rw [take] at called
        have clear := (Into.take called).1
        have first : beforeEvent u.shown us v.parent = u.shown := by
          cases us with
          | nil => cases at''
          | cons b bs =>
            obtain rfl := Option.some.inj at''
            simp [beforeEvent]
        rw [first, clear]
        rfl
      | succ => exact ih tail at'' start

variable {S : StateFamily} {im : SimulationImage S} {body : Body S} {shape : View S Rust}
    {before after : MachineState S} {frames : List (Frame S)} {f : Frame S}

theorem indexed (run : Execution c d im body shape q before x y last final log frames after)
    (take : Into.Takes d) (at' : frames[i]? = some f) :
    ∃ v z s, log[i]? = some v ∧ project c.marks v.parent = f.parent ∧ StartsAt d x log i z ∧
      Synced im shape z s ∧ f.parent ∈ s.pending ∧ f.input = s.localState f.node ∧
      Invoked d z v ∧ Into.emptied (beforeEvent x log v.parent) = Into.emptied z ∧
      eventCall log v.parent = some v := by
  have eq : log.map (fun v => project c.marks v.parent) = frames.map Frame.parent := by
    have := congrArg (List.map Prod.fst) run.batches
    simpa [List.map_map, Function.comp_def, Visit.view, Frame.observation] using this
  have laws := run.protocol.laws
  have order := canonicalSerialExecution_keyOrdered im _ laws.ids laws.oracle laws.targets laws.descriptors
    (child_obligations (realized body)).1 _ _ _ _ run.start.machine run.serial.1.1
  rw [← eq] at order
  have unique : log.Pairwise (fun u v => u.parent ≠ v.parent) := by
    refine (List.pairwise_map.mp order).imp ?_
    intro u v before same
    rw [same] at before
    exact EventKey.lt_irrefl _ before
  have there := congrArg (fun l => l[i]?) eq
  simp only [List.getElem?_map, at', Option.map_some] at there
  obtain ⟨v, row, parent⟩ := Option.map_eq_some_iff.mp there
  obtain ⟨z, w, s, start, _, sync, pending, state, _⟩ := run.told i f at'
  exact ⟨v, z, s, row, parent, start, sync, pending, state, invoked run.calls take i v z row start,
    lookup take unique row start, eventCall_of unique (List.mem_of_getElem? row)⟩

end DispatchProof.OnSpec
