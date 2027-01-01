import Proof.Dispatch.OnSpec.PfcPost
import Proof.Dispatch.OnSpec.PfcOneRun

/-! # The gate actually executed at a named port

Keep the input cursor, the child list and the interval where the local
gate wrote. These facts are the same for both layouts. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive

variable {H M A Y : Type} {r : Setting H M A Y} {s : View}
    {a : Raw} {m : Bool} {seq : U64} {res : TransitionResult Rows .switch}
    {ps : List PortRow} {p : PortRow} {b : Landing Kept}
    {id slot j : Nat} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {h : model.TransitionHandler}

structure Received (r : Setting H M A Y) (s : View) (a : Raw) (seq : U64)
    (res : TransitionResult Rows .switch) (j : Nat) (b : Landing Kept) : Prop where
  gate : let v := localAt s j
    gateAt j s.privateState.rest.queues (HostArm.pathsOf r.values.chosen) r.values.content
      v.privateState.rest (firstPort v) v.privateState.waiting a seq = some b
  within : ∀ i, b.place = some i → i ≤ (localAt s j).serviceQueue.length
  post : Applied (localAt s j) (localAt res.nextState j) a b
  children : res.children = b.rows.map Recorded.wire

theorem received_one (single : SinglePort a.key.time_ns.val s) (cursor : seq.val = s.privateState.cursor)
    (net : res.nextState.privateState.rest.net = s.privateState.rest.net)
    (call : Lands r.image (landings (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried)
      h (⟨id, .switch, slot⟩ : NodeDescriptor) a m s seq rows req res) :
    ∃ b, Received r s a seq res 0 b := by
  obtain ⟨q, one⟩ := single.port.single
  obtain ⟨priv, ids, active, marks, l, land⟩ := call
  obtain ⟨b, step, bring⟩ := single_gate one single.credit single.busy land.does
  have layout := single.port.layout
  have place : l.place = b.place := by rw [bring]; unfold Landing.bring; split <;> rfl
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · rw [local_one layout]; exact step
  · intro i at'
    rw [local_one layout, land.read]
    exact land.within _ (place.trans at')
  · have output : res.nextState.privateState.layout = none := by
      rw [land.read] at layout
      change priv.layout = none at layout
      rw [land.result]; exact congrArg (Option.map (l.install a)) layout
    rw [local_one layout, local_one output]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, net, ?_, ?_, ?_⟩
    all_goals
      obtain rfl := land.read
      change priv.layout = none at layout
      rw [land.result, bring]
      unfold Landing.bring
      split <;> simp only [landed, Landing.firstWake, layout, Option.isNone_none, Bool.true_or,
        ite_true, cursor] <;> first | rfl | exact fun _ h => h
  · rw [land.result, bring]; unfold Landing.bring; split <;> rfl

private theorem port_gate (entry : AtGate r a m s res ps j p b)
    (layout : s.privateState.layout = some ps) (found : ps[j]? = some p)
    (count : res.nextState.privateState.cursor = seq.val + res.children.length) :
    let v := localAt s j
    gateAt j s.privateState.rest.queues (HostArm.pathsOf r.values.chosen) r.values.content
      v.privateState.rest (firstPort v) v.privateState.waiting a seq = some b := by
  obtain ⟨word, step, events, next⟩ := entry.step
  rw [events, List.length_map] at count
  cases UScalar.eq_of_val_eq (Nat.add_right_cancel (next.symm.trans count))
  rw [local_many layout found]
  have eq : (firstPort (localView s ps j p)).busy = p.busy := by
    change p.busy.toList.head? = _
    cases p.busy <;> rfl
  simp only [gateAt, eq]
  exact step

theorem received_many (links : LocalPorts r a.key.time_ns.val s ps)
    (pairs : PortPairs s) (cursor : seq.val = s.privateState.cursor)
    (net : res.nextState.privateState.rest.net = s.privateState.rest.net)
    (call : Lands r.image (landingsAt (HostArm.pathsOf r.values.chosen) r.values.content
      r.values.carried r.values.slot) h (⟨id, .switch, slot⟩ : NodeDescriptor) a m s seq rows req res)
    (hit : PortReceives r a m s res ps j) :
    ∃ b, Received r s a seq res j b := by
  obtain ⟨p, b, found, entry, within, layout, change, line, _⟩ := hit
  have count : res.nextState.privateState.cursor = seq.val + res.children.length ∧
      res.nextState.privateState.departed = s.privateState.departed := by
    obtain ⟨_, _, _, _, _, land⟩ := call
    rw [land.result, land.read]
    simp only [landed, List.length_map, and_self]
  have length := pairs.line links.layout found
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have events := entry.step.choose_spec.2.1
  refine ⟨b, port_gate entry links.layout found count.1, ?_, ?_, events⟩
  · rw [local_many links.layout found]; exact within
  rw [local_many links.layout found, local_many layout (List.getElem?_set_self inside)]
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, net, ?_, count.2, ?_⟩
  · change waitingAt _ _ (b.enqueue a p) res.nextState.privateState.waiting = _
    rw [line]
    cases pos : b.place with
    | none =>
      rw [same_interval (w := b.enqueue a p) found (by simp [Landing.enqueue, Landing.queue, pos])]
      simp only [localView, Landing.waiting, pos]
    | some i =>
      have bound := within i pos
      have size : (b.enqueue a p).queue.length = p.queue.length + 1 := by
        simp only [Landing.enqueue, Landing.queue, pos, List.length_insertIdx_of_le_length bound]
      rw [interval_insert found (pairs.bound links.layout j) length size bound]
      simp only [localView, Landing.waiting, pos]
  · have keep : res.nextState.privateState.serving = s.privateState.serving := by
      obtain ⟨_, _, _, _, _, land⟩ := call
      rw [land.result, land.read]
      rfl
    simp only [localView, servingAt, List.take_set_of_le (Nat.le_refl _), keep]
    rfl
  · intro q one
    have fit := links.lengths.symm ▸ inside
    change (res.nextState.privateState.rest.focus j).queues = _
    rw [change]
    cases pos : b.place <;> simp [Kept.focus, Kept.install, Landing.bring, pos, one, List.getElem?_set_self fit]
  · change res.nextState.privateState.rest.dropped = _
    rw [change]
    cases pos : b.place <;> simp [Kept.install, Landing.bring, pos]
  · change res.nextState.privateState.cursor = s.privateState.cursor + _
    rw [count.1, events, List.length_map, cursor]

end DispatchProof.OnSpec.Adaptive.Pause
