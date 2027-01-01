import Proof.Dispatch.OnSpec.PfcDrain

/-! # The debit at a monitored output

The address is read from the physical copy of the selected packet.
After the write, the other ports determine whether its local RESUME
can be published. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptivePfcSpec (Site State)
open PfcControl
open PfcControl.SwitchRole (Traffic children)
open RailSpec (Node)
open AdaptiveProof.Publication (publishPlan)
open SwitchArrive (Classed)

variable {H M A Y : Type} {r : Setting H M A Y}
    {v w : View} {qs : List image.SwitchQueueState} {j : Nat} {a : Raw} {seq : U64}
    {events : List DaysExecutor.Event} {b : Transmission} {q : image.SwitchQueueState}
    {st : State} {site : Site} {n : Node} {via : HostArm.Paths} {u : Threshold.Update}

private theorem where_counted {p : image.PfcQueueState} {i : Usize}
    (read : Reads st via n q v) (which : pfcOf q.pfc = some p)
    (prior : Option event.LinkId) (small : i.val < 8) :
    ((prior.map UScalar.val).bind fun l => st.monitor n l i.val) = meter p prior i small := by
  cases prior with
  | some l => rw [read.cells, Option.map_some, Option.bind_some, monitor, which, Option.bind_some, at_meter _ _ _ small]
  | none =>
    have absent : Switch.address p.ingresses.slice none = none := by
      apply List.findIdx?_eq_none_iff.mpr
      simp
    simp only [meter, Switch.cell, Switch.lookup, absent]; rfl

theorem drained_monitored (go : Launched r qs j v w a seq events b)
    (read : Reads st (HostArm.pathsOf r.values.chosen) n q v)
    (one : v.privateState.rest.queues = [q]) (credit : onCredit v.privateState.rest = false)
    (along : Along (HostArm.pathsOf r.values.chosen) v.privateState.rest.net q b.descriptor)
    (quiet : r.HPCC = false) (compatible : Compatible q.pfc)
    (good : SoundAt v.privateState.rest) (classes : Classed v.privateState.rest.net)
    (pc : SwitchReady.paused v.privateState.rest = true)
    (on : Routing.adaptive v.privateState.rest.net = true)
    (scan : Scan st site qs) (port : site.ports[j]? = some n)
    (channels : ∀ p, pfcOf q.pfc = some p → Channels r.image v.privateState.rest.net a site p)
    (cursor : seq.val = st.cursor) :
    ∃ u, Drained st site n (HostArm.pathsOf r.values.chosen) v w a seq b q u := by
  let via := HostArm.pathsOf r.values.chosen
  let k := v.privateState.rest
  let line := v.privateState.waiting
  have drains := owes_open credit pc go.owed
  rcases draining_eq via k line b.index a with ⟨none', _⟩ |
    ⟨q', p, d, time, egress, lane, prior, signals, p', one', which, here, link, lanes, settles, drain, eq⟩
  · rw [none'] at drains; cases drains
  obtain rfl := List.singleton_inj.mp (one.symm.trans one')
  cases go.packet.symm.trans here
  obtain ⟨f, known, value⟩ := lane_class lanes
  have small : lane.val < 8 := value ▸ class_small classes known
  obtain ⟨u, spec, change⟩ := settle_spec (good _ _ one which) small settles
  obtain ⟨after, choice, start⟩ := chosen_open one credit pc which compatible go.pick go.atIndex eq
  let z := {after with pfc := withPfc q.pfc p'}
  have write : w.privateState.rest = { leaving k line b.index with
      queues := [z], order := dequeued k.order lane } := by
    rw [go.installed]
    change (counting r.HPCC (disciplined via)).start k line b.index a = _
    simp only [counting, quiet, Bool.false_eq_true, ite_false]
    exact start
  have installed : w.privateState.rest.queues = [z] := by rw [write]
  have real : b.item via v q = ⟨b.service.payload.val, b.descriptor.flow.val,
      b.descriptor.size_bytes.val, lane.val, prior.map UScalar.val⟩ := physical known link lanes along
  obtain ⟨sent, confirmed⟩ := go.publication z signals.1 installed
    (by unfold proposal; rw [drain]; rfl) (by
      change (switched via).sends k line b.index a seq = _
      refine (sends_open credit pc).trans ?_
      unfold resumes; rw [drain]; rfl)
  refine ⟨u, ⟨after, choice⟩, ?_, ⟨z, installed, (chosen_keeps choice).1, ?_, ?_⟩,
    by rw [write]; rfl, by rw [write]; rfl, publishPlan (qs.set j z) signals.1, sent, ?_⟩
  · dsimp only
    rw [real, where_counted read which prior small]
    exact spec
  · have sets := congrArg image.PfcQueueState.paused_by_controller change.2
    simp only [z, held, which, pfcOf_with, Option.map_some, sets]
  · intro l i
    rw [real]
    simp only [z, monitor, which, pfcOf_with, Option.bind_some, moved change]
  · rw [cursor]
    apply scan.send port (channels p which) cursor (q := z) (pfcOf_with _ _) change (Threshold.drain_edges spec)
    simpa only [sent, Option.isSome_map] using confirmed on

end DispatchProof.OnSpec.Adaptive.Pause
