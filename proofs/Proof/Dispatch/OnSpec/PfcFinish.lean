import Proof.Dispatch.OnSpec.PfcContenders

/-! # The installed completion and its token

A many-port row takes the slice at the busy slot, then updates the
clock and clears that slot. The implicit layout gives the same local
effect without an offset. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly

structure Finished (v w : View) (a : Raw) (seq : U64) (events : List DaysExecutor.Event)
    (next : Option U64) (reserve : Bool) : Prop where
  busy : v.committedService = [a.payload.val]
  token : next.map UScalar.val = SwitchArm.wakes v.privateState.rest v.serviceQueue v.privateState.waiting
  raise : reserve = (!v.privateState.wake && next.isSome)
  children : events = if reserve then [(Host.wake {a with payload := next.getD a.payload} seq).wire] else []
  free : w.committedService = []
  ids : w.serviceQueue = v.serviceQueue
  waiting : w.privateState.waiting = v.privateState.waiting
  ready : w.privateState.wake = (v.privateState.wake || reserve)
  stepped : w.privateState.rest = SwitchArm.stepped v.privateState.rest v.privateState.serving a
  departures : w.privateState.departed = v.privateState.departed + 1
  cursor : w.privateState.cursor = seq.val + events.length

variable {H M A Y : Type} {r : Setting H M A Y} {s : View} {a : Raw} {m : Bool}
    {seq : U64} {res : TransitionResult Rows .switch} {ps : List PortRow} {id slot : Nat}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {h : model.TransitionHandler}

theorem finished_one (single : s.privateState.layout = none)
    (call : Completes r.image (ports HostArm.finishing) h (⟨id, .switch, slot⟩ : NodeDescriptor)
      a m s seq rows req res) :
    ∃ next reserve, Finished (localAt s 0) (localAt res.nextState 0) a seq res.children next reserve := by
  obtain ⟨priv, ids, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, token, raised, _, _, result⟩ :=
    (Completes.one single).mp call
  have layout : priv.layout = none := single
  have post : res.nextState.privateState.layout = none := by
    rw [result]; simp only [Egress.finishFrame, Model.completed, layout, Option.map_none]
  rw [local_one single, local_one post]
  subst res
  refine ⟨next, reserve, rfl, token, raised, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · simp only [Egress.finishFrame, Model.completed, layout, Option.all_none, Bool.and_true]
  · cases reserve <;> rfl

theorem finished_many (links : LocalPorts r a.key.time_ns.val s ps)
    (call : Completes r.image (ports HostArm.finishing) h (⟨id, .switch, slot⟩ : NodeDescriptor)
      a m s seq rows req res) :
    let j := Private.slot ps a.payload.val
    ∃ next reserve, Finished (localAt s j) (localAt res.nextState j) a seq res.children next reserve := by
  obtain ⟨priv, ids, marks, next, reserve, _, _, _, _, _, _, rfl, _, held, token, raised, _, _, result⟩ := call
  let j := Private.slot ps a.payload.val
  obtain ⟨p, found, busy⟩ := busy_slot links held
  have layout : priv.layout = some ps := links.layout
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have within : j < priv.rest.queues.length := links.lengths.symm ▸ inside
  have post : res.nextState.privateState.layout = some (ps.set j (p.finish reserve)) := by
    rw [result]
    change priv.layout.map _ = _
    rw [layout, Option.map_some, PortRow.modify_at found]
  dsimp only
  rw [local_many links.layout found, local_many post (List.getElem?_set_self inside)]
  simp only [Discipline.tokenAt, layout, found, Option.map_some, Option.getD_some] at token
  simp only [Private.awake, layout, found, Option.any_some] at raised
  subst res
  refine ⟨next, reserve, ?_, token, raised, rfl, rfl, rfl, same_interval found rfl, rfl, ?_, rfl, ?_⟩
  · simp only [localView, busy, Option.toList_some]
  · change ((ports HostArm.finishing).finishAt .switch priv a).focus j =
      SwitchArm.stepped (priv.rest.focus j) (servingAt ps j p priv.serving) a
    simp only [Discipline.finishAt, layout, servingAt, busy, Option.toList_some, List.length_singleton,
      List.take_one, List.head?_drop]
    exact stepped_focus priv.rest within _ _
  · cases reserve <;> rfl

end DispatchProof.OnSpec.Adaptive.Pause
