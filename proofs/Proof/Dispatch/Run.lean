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

private theorem cons {next : MachineState S} (once : Step image (graph body) cut before f next)
    (tail : Run image (graph body) cut next frames after) :
    Run image (graph body) cut before (f :: frames) after := by
  obtain ⟨⟨steps, done⟩, valid, calls, edges, trace⟩ := tail
  obtain ⟨first, _, frame, _, _, _, _, emitted, observed⟩ := once
  refine ⟨⟨.step first steps, done⟩, valid, ?_, ?_, ?_⟩
  · intro g mem
    rcases List.mem_cons.mp mem with rfl | hit
    · exact frame
    · exact calls g hit
  · rw [edges, emitted, List.flatMap_cons, List.append_assoc]
  · rw [trace, observed, List.foldl_cons]

theorem run (laws : Laws image body) (initial : Represents c image s before)
    (loop : Loop c image body cut s before frames last after) :
    Run image (graph body) cut before frames after ∧ Represents c image last after := by
  induction loop with
  | stop guard =>
    have endOfCut := stopped c initial.model initial.size guard
    exact ⟨⟨⟨.refl _, endOfCut⟩, initial.machine, by simp, by simp, rfl⟩, initial⟩
  | @next s before a popped b f mid out frames last after tick remove insert _ ih =>
    obtain ⟨once, next⟩ := iteration laws initial tick remove insert
    obtain ⟨tail, final⟩ := ih next
    exact ⟨cons once tail, final⟩

/-- Resume at a later exclusive cut or at the inclusive stop. The restarted
    queue may have a different layout, implementation and allocation history.
    Both runs use the same logical machine at the boundary. -/
theorem resume {H' M' A' : Type} {c' : Containers H' M' A'} {reset finish : Queue H' M'}
    {saved : MachineState S} {first rest : List (Frame S)} {limit : Nat}
    (later : ∀ t ∈ cut, limit ≤ t) (laws : Laws image body)
    (initial : Represents c image s before)
    (left : Loop c image body (some limit) s before first last saved)
    (restored : Represents c' image reset saved)
    (right : Loop c' image body cut reset saved rest finish after) :
    Run image (graph body) cut before (first ++ rest) after ∧ Represents c' image finish after := by
  induction left with
  | stop => exact run laws restored right
  | @next q m a popped b f mid out fs last endState tick removed inserted _ ih =>
    have check : Check c q image.stopTimeNs cut true := by
      obtain ⟨time, read, ok⟩ := tick.check
      refine ⟨time, read, ?_⟩
      cases time with
      | none => contradiction
      | some t =>
        simp [within] at ok
        cases cut with
        | none => simpa [within] using ok.1
        | some h =>
          simp only [Option.any_some, within, Option.all_some, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨ok.1, Nat.lt_of_lt_of_le ok.2 (later h rfl)⟩
    have wide : Dispatch c image body cut q m a popped b f :=
      ⟨check, tick.setup, tick.pop, tick.call, tick.effects, tick.room⟩
    obtain ⟨once, next⟩ := iteration laws initial wide removed inserted
    obtain ⟨tail, final⟩ := ih next restored right
    exact ⟨cons once tail, final⟩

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

/-- The extracted loader accepts any ordering of the saved pending
    events, including a layout that changes across a restart. This result
    requires a faithful projection of the saved events and CE marks. -/
theorem reload {I F Q B : Type} (l : Loader I F Q B c.store c.marks) (it : I) (seen : F) (q : Q)
    (view : c.store.view c.marks (l.queue q) (empty (l.source it).length))
    (blank : l.seen seen = []) (size : (l.source it).length ≤ Usize.max)
    (input : ((l.source it).map (project c.marks)).Perm before.pending)
    (wf : MachineWellFormed image before) :
    ∃ out, scalar.load_events l.next l.fresh l.put it seen q = ok (.Ok (), out) ∧
      Represents c image (l.queue out) before := by
  let xs := (l.source it).map (project c.marks)
  have unique : UniqueEventKeys xs := (input.map Event.key).nodup_iff.mpr (keys_nodup wf.1)
  have fit : ∀ e ∈ xs, e.key.timeNs < 2^64 := by
    intro e mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact Live.fits c.marks x
  have success : FelSpec.load xs = .ok before.pending := by
    obtain ⟨layout, loaded, rep⟩ := load_image xs fit unique
    have corr := load_refines xs fit
    rw [loaded] at corr
    cases h : FelSpec.load xs with
    | error => rw [h] at corr; contradiction
    | ok ps =>
      rw [h] at corr
      have other : Rep layout ps := corr
      have perm : (canonicalizeEvents xs).Perm xs :=
        by simpa [canonicalizeEvents] using insertEvents_perm_append xs []
      rw [canonicalPending_eq_of_perm other.valid wf.1
        ((other.perm.symm.trans rep.perm).trans (perm.trans input))]
  obtain ⟨result, out, call, done⟩ :=
    load_events c.store c.marks l it seen q view blank size
  unfold xs at success
  rw [success] at done
  obtain ⟨rfl, layout, obs, valid, _⟩ := done
  refine ⟨out, call, wf, ⟨layout, obs, valid⟩, ?_⟩
  rw [← input.length_eq, List.length_map]
  exact size

/-- A successful checked image loader supplies the starting queue.
    Image order need not be key order. -/
theorem load {I F Q B : Type} (l : Loader I F Q B c.store c.marks) (it : I) (seen : F) (q : Q)
    (view : c.store.view c.marks (l.queue q) (empty (l.source it).length))
    (blank : l.seen seen = []) (size : (l.source it).length ≤ Usize.max)
    (input : (l.source it).map (project c.marks) = image.initialEvents)
    (initial : InitialMachine image before) :
    ∃ out, scalar.load_events l.next l.fresh l.put it seen q = ok (.Ok (), out) ∧
      Represents c image (l.queue out) before := by
  apply reload l it seen q view blank size _ initial.2.2.2.2.2.2.2.2.2
  rw [input, initial.1]
  simpa [canonicalizeEvents] using (insertEvents_perm_append image.initialEvents []).symm

end DispatchProof
