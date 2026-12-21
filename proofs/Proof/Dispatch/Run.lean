import Proof.Dispatch.Queue
import Proof.Dispatch.State
import Proof.Fel.Loader
import Proof.Fel.Sequence

/-! # Successful executions of the Scalar hot loop at a constant cut -/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof FelProof.Live RustTime
open Aeneas.Std (Usize)
open Aeneas.Std.Result

variable {H M A : Type} {S : StateFamily}
         (c : Containers H M A) (image : SimulationImage S) (body : Body S)

structure Represents (s : Queue H M) (before : MachineState S) : Prop where
  machine : MachineWellFormed image before
  model : c.store.models c.marks s before.pending
  size : before.pending.length ≤ Usize.max

/-- The queue is read and popped before dispatch. No premise about
    leastness, child freshness or the resulting queue is needed. -/
structure Dispatch (cut : Option Nat) (s : Queue H M) (before : MachineState S)
    (a : Raw) (popped : Queue H M) (b : Reply) (f : Frame S) : Prop where
  check : Check c s image.stopTimeNs cut true
  setup : Configured c s
  pop : Pop c s a popped
  call : Called image body c.marks before a b f
  effects : Effects image before f
  room : (dispatchResidue f.parent f.result.supersededTimer before.pending).length +
    b.output.val.length ≤ Usize.max

/-- A log of the repeated raw calls. Neither the canonical step nor a
    post-state representation is part of either constructor. -/
inductive Loop (cut : Option Nat) :
    Queue H M → MachineState S → List (Frame S) → Queue H M → MachineState S → Prop
  | stop {s before} (guard : Check c s image.stopTimeNs cut false) :
      Loop cut s before [] s before
  | next {s before a popped b f mid out frames last after}
      (dispatch : Dispatch c image body cut s before a popped b f)
      (retire : Retire c popped b.request mid)
      (insert : Drain c mid b.output.val out)
      (rest : Loop cut out (commit image before b f) frames last after) :
      Loop cut s before (f :: frames) last after

variable {c image body} {s popped mid out last : Queue H M} {before after : MachineState S}
         {cut : Option Nat} {a : Raw} {b : Reply} {f : Frame S} {frames : List (Frame S)}

theorem dispatch (laws : Laws image body) (initial : Represents c image s before)
    (tick : Dispatch c image body cut s before a popped b f) :
    Step image (graph body) cut before f (commit image before b f) ∧
    ∃ mid out, Retire c popped b.request mid ∧ Drain c mid b.output.val out ∧
      Represents c image out (commit image before b f) := by
  obtain ⟨head, least, q, view, good, base⟩ :=
    selected c tick.setup initial.model initial.size tick.check tick.pop
  have call := tick.call
  rw [← call.parent] at least head
  have once := preserve laws call initial.machine tick.effects cut least
  refine ⟨once, ?_⟩
  have request := call.returned.request
  change Request b.request (project c.marks a) f.result.supersededTimer at request
  rw [← call.parent] at request
  have timers := tick.effects.timers
  rw [head] at timers
  obtain ⟨mid, q', removed, seen, valid, same⟩ :=
    retire c view good request timers.2.1 timers.2.2
  have residue : Rep q' (dispatchResidue f.parent f.result.supersededTimer before.pending) := by
    rw [head]
    exact valid
  obtain ⟨_, unique, _, fresh⟩ := call.allocation initial.machine
  have lo : ∀ x ∈ f.result.children, q'.base ≤ x.key.timeNs := by
    intro x hx
    have strict := (once.2.2.1.2.2.2.2 x hx).1
    rw [same]
    apply Nat.le_trans _ (time_le (EventKey.lt_implies_le strict))
    rw [call.parent]
    exact base
  obtain ⟨out, inserted, model⟩ := drain c seen residue b.output.val
    (by rw [call.output.1]; exact freshEventKeys_dispatchResidue fresh)
    (by rw [call.output.1]; exact unique)
    (by rw [call.output.1]; exact lo) tick.room
  rw [call.output.1] at model
  refine ⟨mid, out, removed, inserted, once.2.1, model, ?_⟩
  have len := congrArg List.length call.output.1
  rw [List.length_map] at len
  change (insertEvents f.result.children
    (dispatchResidue f.parent f.result.supersededTimer before.pending)).length ≤ _
  rw [(insertEvents_perm_append ..).length_eq, List.length_append, ← len, Nat.add_comm]
  exact tick.room

theorem iteration (laws : Laws image body) (initial : Represents c image s before)
    (tick : Dispatch c image body cut s before a popped b f)
    (removed : Retire c popped b.request mid) (inserted : Drain c mid b.output.val out) :
    Step image (graph body) cut before f (commit image before b f) ∧
    Represents c image out (commit image before b f) := by
  obtain ⟨step, _, _, ret, drain, model⟩ := dispatch laws initial tick
  cases ret.unique removed
  cases drain.unique inserted
  exact ⟨step, model⟩

theorem run (laws : Laws image body) (initial : Represents c image s before)
    (loop : Loop c image body cut s before frames last after) :
    Run image (graph body) cut before frames after ∧ Represents c image last after := by
  induction loop with
  | stop guard =>
    have endOfCut := stopped c initial.model initial.size guard
    exact ⟨⟨⟨.refl _, endOfCut⟩, initial.machine, by simp, by simp, rfl⟩, initial⟩
  | @next s before a popped b f mid out frames last after tick remove insert _ ih =>
    obtain ⟨once, next⟩ := iteration laws initial tick remove insert
    obtain ⟨⟨⟨steps, done⟩, valid, calls, edges, trace⟩, final⟩ := ih next
    obtain ⟨first, _, frame, _, _, _, _, emitted, observed⟩ := once
    refine ⟨⟨⟨.step first steps, done⟩, valid, ?_, ?_, ?_⟩, final⟩
    · intro g mem
      rcases List.mem_cons.mp mem with rfl | hit
      · exact frame
      · exact calls g hit
    · rw [edges, emitted, List.flatMap_cons, List.append_assoc]
    · rw [trace, observed, List.foldl_cons]

/-- Specialize to the inclusive stop without changing the event order. -/
theorem through_stop (laws : Laws image body) (initial : Represents c image s before)
    (loop : Loop c image body none s before frames last after) :
    CanonicalSerialThroughStop image (graph body) before (frames.map Frame.parent) after := by
  have done := (run laws initial loop).1.1
  have eq : FelSpec.Eligible image.stopTimeNs none = withinInclusiveStop image.stopTimeNs := by
    funext e
    simp [FelSpec.Eligible]
  rw [eq] at done
  exact done

/-- A successful checked image loader supplies the starting queue.
    Image order need not be key order. -/
theorem load {I F Q B : Type} (l : Loader I F Q B c.store c.marks) (it : I) (seen : F) (q : Q)
    (view : c.store.view c.marks (l.queue q) (empty (l.source it).length))
    (blank : l.seen seen = []) (size : (l.source it).length ≤ Usize.max)
    (input : (l.source it).map (project c.marks) = image.initialEvents)
    (initial : InitialMachine image before) :
    ∃ out, scalar.load_events l.next l.fresh l.put it seen q = ok (.Ok (), out) ∧
      Represents c image (l.queue out) before := by
  obtain ⟨pending, _, _, _, _, _, allocated, _, _, wf⟩ := initial
  have unique : UniqueEventKeys image.initialEvents := by
    unfold UniqueEventKeys
    rw [← allocated]
    exact wf.2.1
  have fit : ∀ e ∈ image.initialEvents, e.key.timeNs < 2^64 := by
    rw [← input]
    intro e mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact Live.fits c.marks x
  have success : FelSpec.load image.initialEvents = .ok before.pending := by
    obtain ⟨layout, loaded, rep⟩ := load_image image.initialEvents fit unique
    have corr := load_refines image.initialEvents fit
    rw [loaded] at corr
    cases h : FelSpec.load image.initialEvents with
    | error => rw [h] at corr; contradiction
    | ok ps =>
      rw [h] at corr
      have other : Rep layout ps := corr
      rw [pending, canonicalPending_eq_of_perm other.valid rep.valid (other.perm.symm.trans rep.perm)]
  obtain ⟨result, out, call, done⟩ :=
    load_events c.store c.marks l it seen q view blank size
  rw [input, success] at done
  obtain ⟨rfl, layout, obs, valid, _⟩ := done
  refine ⟨out, call, wf, ⟨layout, obs, valid⟩, ?_⟩
  rw [pending, canonicalizeEvents, (insertEvents_perm_append ..).length_eq, ← input]
  simpa using size

end DispatchProof
