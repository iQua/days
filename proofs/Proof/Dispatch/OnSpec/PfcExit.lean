import Proof.Dispatch.OnSpec.PfcFlight

/-! # Reading the egress and the peer from the static site -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady ServiceProof ControlFrame
open AdaptivePfcSpec (Site State)
open PfcControl
open PfcControl.SwitchRole (Traffic children)
open RailSpec (Node)
open AdaptiveArm
open SprayProof (decodedLinks)
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y}
    {v w : View} {qs : List image.SwitchQueueState} {j : Nat} {a : Raw} {seq : U64}
    {events : List DaysExecutor.Event} {b : Transmission} {q : image.SwitchQueueState}
    {st : State} {site : Site} {n : Node} {via : HostArm.Paths} {u : Threshold.Update}
    {x : Rust} {s : View} {before : MachineState Rows} {node : image.NodeDescriptor}
    {plan : spray.SprayImage}

theorem Launched.exit (go : Launched r qs j (localAt s j) w a seq events b)
    (net : Network r plan) (routes : Routes r) (sync : Synced r.image r.shape x before)
    (point : Point r.net plan node) (owner : node.id = a.target)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ r.image.nodes)
    (state : s = before.localState ⟨a.target.val, .switch, node.state_slot.val⟩)
    (facts : PortFacts r s a site j q)
    (port : (siteOf r plan a.target.val node.state_slot.val).ports[j]? = some n) :
    let loc := siteOf r plan a.target.val node.state_slot.val
    Along (HostArm.pathsOf r.values.chosen) (localAt s j).privateState.rest.net q b.descriptor ∧
    loc.out n = TimeProof.link b.service.link ∧ loc.peer n = b.service.target.val := by
  intro loc
  have trace : r.During x before := sync.valid.2.2.2.2.2.2.2.2.2
  have real : Real (hostStorage r.values.sent) x := sync.valid.2.2.1
  have netAt : (localAt s j).privateState.rest.net = r.net := by
    rw [local_net, state, (layout_of sync _ member).1]
  obtain ⟨id, at', out⟩ := (wired_at net sync member state).link facts.atIndex
  obtain ⟨e, stored, desc, waiting⟩ := go.live net sync member state facts.atIndex
  have identity := stored_id real.store stored
  have path := go.path
  simp only [wayOut, facts.one, out, Option.bind_some, netAt, desc] at path
  have via : HostArm.pathVia r.net (HostArm.pathsOf r.values.chosen e.descriptor.id) id e.descriptor =
      some (b.service.link, b.service.target) := by
    simpa only [HostArm.pathVia, HostArm.pathOf, HostArm.onward] using path
  obtain ⟨way, present⟩ := service_path net sync stored go.lane waiting via
  rw [present] at via
  obtain ⟨found, f, flow, inside, next⟩ := Wiring.path_trip via
  have own := (Wiring.link_known found).2
  obtain ⟨mem, name'⟩ := Wiring.flow_known flow
  rw [Start.slice_val] at mem
  have offered := routes.offered (d := e.descriptor) (by rw [identity]; exact known_of trace stored) present name'
  obtain ⟨src, dst, rank, hs, hd, run, terminal⟩ := routes.path_info (d := e.descriptor) net mem offered
  simp only [Wiring.trip, own] at inside next
  have hit : (decodedLinks way)[(decodedLinks way).idxOf id]? = some id := by
    unfold decodedLinks
    rw [List.getElem?_eq_getElem inside, List.getElem_idxOf]
  obtain ⟨edge, row, ident, place⟩ := Start.decoded_source net.woven.joined hs hd run (List.mem_of_getElem? hit)
  cases Option.some.inj ((Start.link_found row ident).symm.trans found)
  have from' : (endsOf r.net id).1 = .switch node.state_slot.val := by
    have here := point.here
    rw [Start.placeAt_id, owner, ← go.source, place] at here
    exact here
  have positive := after_host net.woven.joined hs hd run hit from'
  have other := peer_at net hs hd run hit found terminal next
  have cable := siteOut (ports_distinct net.ids point.shape net.woven.joined _ _) at' port found
  refine ⟨?_, cable, ?_⟩
  · rw [netAt, desc]
    exact ⟨id, _, way, out, found, present, positive, inside⟩
  · change (loc.out n).physicalTarget = _
    rw [cable]
    exact congrArg UScalar.val other

end DispatchProof.OnSpec.Adaptive.Pause
