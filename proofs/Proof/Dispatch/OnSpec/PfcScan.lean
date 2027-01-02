import Proof.Dispatch.OnSpec.PfcChannels
import Proof.Dispatch.OnSpec.PfcCells
import Proof.Pfc.ThresholdLink

/-! # A local crossing is seen by the whole switch

Use the actual pre-event table at the other ports. The selected
entry has already been written when the publisher scans for a second
holder. Its new bit is the one named by the request. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open FelProof.Live Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model Completion SwitchArm
open AdaptiveProof.Publication SwitchReady ControlFrame PfcControl
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

structure Scan (st : State) (site : Site) (qs : Queues) : Prop where
  distinct : site.ports.Nodup
  length : qs.length = site.ports.length
  reads : ∀ (j : Nat) q n, qs[j]? = some q → site.ports[j]? = some n → st.monitor n = monitor q

variable {st : State} {site : Site} {qs : Queues} {j : Nat} {n : Node}
    {q : image.SwitchQueueState} {p p' : image.PfcQueueState}
    {a : Raw} {d : image.PacketDescriptor} {incoming : Option event.LinkId}
    {i : Usize} {h : i.val < 8} {signals : Threshold.Signals} {u : Threshold.Update}
    {f : scalar.PfcFramePlan}

theorem Scan.after (scan : Scan st site qs) (port : site.ports[j]? = some n)
    (small : f.header.priority.val < 8)
    (bit : (monitor q f.header.controlled_link.val f.header.priority.val).any (·.asserted) =
      f.header.pause) : AfterCrossing st site n (qs.set j q) f := by
  apply List.ext_getElem
  · simp [scan.length]
  intro k left right
  simp only [List.getElem_map, List.getElem_set, asks_monitor _ _ small]
  obtain ⟨inside, out⟩ := List.getElem?_eq_some_iff.mp port
  by_cases same : j = k
  · subst k
    simpa only [out, ↓reduceIte] using bit
  · have lt : k < site.ports.length := by simpa using right
    have ne : site.ports[k] ≠ n := by
      rw [← out]
      exact fun eq => same ((List.Nodup.getElem_inj_iff scan.distinct).mp eq.symm)
    have fit : k < qs.length := by rw [scan.length]; exact lt
    rw [ite_eq_right same, ite_eq_right ne, AdaptivePfcSpec.State.asserted, scan.reads k qs[k] _
      (List.getElem?_eq_getElem fit) (List.getElem?_eq_getElem lt)]

/-- The raw trigger, the channel index and the post bit all refer to
    the same ingress. This also rules out a request on an absent link. -/
theorem crossing (step : Gauged p p' incoming i h signals u)
    (edges : Threshold.Edges (counts a d incoming i) (meter p incoming i h) u)
    (plan : f ∈ signals.1) :
    f.header.priority.val < 8 ∧
    (reading p' f.header.controlled_link.val f.header.priority.val).any (·.asserted) = f.header.pause ∧
    ∃ m ∈ p.ingresses.val, m.control_channel_index = f.channel_index ∧
      m.controlled_link = f.header.controlled_link := by
  have req : u.record.bind Threshold.Record.request = some (Threshold.request f) := by
    rw [← step.1.output.frame, show signals.1 = some f from plan]
    rfl
  obtain ⟨priority, _, bit⟩ := edges.signal _ req
  obtain ⟨link, channel⟩ := edges.address _ req
  obtain ⟨m, found, ch⟩ := Option.map_eq_some_iff.mp channel
  obtain ⟨x, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨mem, entry⟩ := Switch.lookup_link hit
  change f.header.controlled_link.val = (incoming.map UScalar.val).getD 0 at link
  rw [entry] at link
  have cable : f.header.controlled_link = x.controlled_link := UScalar.eq_of_val_eq link
  change f.header.priority.val = i.val at priority
  refine ⟨priority ▸ h, ?_, x, mem, UScalar.eq_of_val_eq ch, cable.symm⟩
  rw [moved step, priority, cable, entry, Option.map_some, ite_eq_left ⟨rfl, rfl⟩]
  obtain ⟨m, at', eq⟩ := Option.map_eq_some_iff.mp bit
  rw [at']
  exact eq

/-- The conditions used by both paths to the publisher. The lane
    comes from the immutable image, even for a monitor on an output
    that was never among the sampled routes. -/
structure Channels (im : SimulationImage (family (Role SwitchReady.H))) (net : image.SimulationImage)
    (a : Raw) (site : Site) (p : image.PfcQueueState) : Prop where
  static : StaticImageWellFormed im
  node : a.target.val = site.node
  count : net.nodes.val.length = site.count
  lanes : site.lane = lane im a.target.val
  claimed : ∀ m ∈ p.ingresses.val, Claimed im net a.target.val m

theorem Scan.send {im : SimulationImage (family (Role SwitchReady.H))} {net : image.SimulationImage}
    {seq : U64} (scan : Scan st site qs) (port : site.ports[j]? = some n)
    (channels : Channels im net a site p) (cursor : seq.val = st.cursor)
    (post : pfcOf q.pfc = some p')
    (step : Gauged p p' incoming i h signals u)
    (edges : Threshold.Edges (counts a d incoming i) (meter p incoming i h) u)
    (sent : let plan := publishPlan (qs.set j q) signals.1
      (frameOf net plan a seq).isSome = plan.isSome) :
    Option.Rel (MatchesDelivery a.key.time_ns.val st.cursor)
      (frameOf net (publishPlan (qs.set j q) signals.1) a seq)
      (st.send site n a.key.time_ns.val u) := by
  refine confirmed_send channels.node channels.count cursor scan.distinct (List.mem_of_getElem? port)
    step.1.output.frame ?_ ?_ sent
  · intro f plan
    obtain ⟨small, bit, _⟩ := crossing step edges plan
    apply scan.after port small
    rw [monitor, post]
    exact bit
  · intro f plan
    obtain ⟨_, _, x, mem, index, link⟩ := crossing step edges plan
    apply routed channels.static channels.lanes
    rw [← index, ← link]
    exact channels.claimed x mem

end DispatchProof.OnSpec.Adaptive.Pause
