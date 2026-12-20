import Proof.Wfq.Service
import Proof.Pfc.SwitchService

/-! Connect the eligible head and its physical slot to the M10 PFC
planner. The reservation's payload is not a premise about the winner. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics PfcControl PfcControl.HostRole PfcControl.SwitchRole
open PfcControl.Switch

variable {T D K C P F I : Type} {table : wfq.Tags T Q} {get : Lookup T}
  {s : State T} {ops : pfc.host.Queue D} {values : D → List PayloadId} {q : D}
  {ctrl : pfc.reception.Controllers C} {sets : Reception.Sets C}
  {read : Reception.PacketRead P} {flows : Reception.FlowRead F} {packets : P} {image : F}
  {lanes : pfc.order.Lane K} {contents : K → List U64} {lookup : OrderRead I K} {slot : I}
  {b : pfc.egress.Buffer K} {cursor : U64} {m : Pfc.PauseMask} {xs : Packets} {hop : Hop}

private theorem first_payload (mask : Pfc.PauseMask) (ys : List Traffic) (i : Nat)
    (eligible : Nat → Bool)
    (same : ∀ y ∈ ys, eligible y.payload = Pfc.eligible mask y.priority) :
    ((ys.map Traffic.payload).filter eligible).head? =
    (((ys.zipIdx i).filter fun (x, _) => Pfc.eligible mask x.priority).head?).map
      (fun pair => pair.1.payload) := by
  induction ys generalizing i with
  | nil => rfl
  | cons y ys ih =>
    have eq := same y List.mem_cons_self
    cases h : Pfc.eligible mask y.priority with
    | true => simp [eq, h]
    | false =>
      simpa [eq, h] using ih (i+1) (fun x hx => same x (List.mem_cons_of_mem _ hx))

private theorem payloads (ds : Descriptors read flows packets image (values q) xs) (hop : Hop) :
    (values q).map UScalar.val = (xs.map (traffic hop)).map Traffic.payload := by
  simp [ds.ids_match, traffic, Function.comp_def]

/-- For a monitored port the first eligible payload is exactly the minimum
of the unpaused packets. This includes the all-paused and empty results. -/
theorem monitored_head {H R : Type} {fetch : SelectedRead R} {route : RouteRead H}
    {ctx : R} {links : H} (live : Live get s (values q) none)
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (deque : Deque ops values q) (ds : Descriptors read flows packets image (values q) xs)
    (counts : Reception.Counts ctrl sets m) (rings : Switch.Storage.Rings lanes contents)
    (getOrder : lookup.call_once slot () = ok b.order)
    (data : ∀ v ∈ xs, fetch.call_once ctx v.2.id = ok (.Ok v.2))
    (routes : ∀ v ∈ xs, route.call_once links v.2 = ok (.Ok (v.1, hop v.1 v.2.kind)))
    (eligible : Nat → Bool)
    (gate : ∀ v ∈ xs, eligible v.2.id.val = Pfc.eligible m (Admission.packetClass v.1 v.2.kind))
    (node : NodeId) :
    ∃ hit reads out,
      pfc.order.first lanes ops ctrl lookup read flows node q sets slot packets image =
        ok (.Ok (hit, reads)) ∧ pfc.order.selected fetch route hit ctx links = ok (.Ok out) ∧
      wins get s (values q) eligible = out.map (fun sel => sel.packet.id.val) ∧
      ∀ sel ∈ out, Selected b.order.isSome m hop xs sel := by
  obtain ⟨hit, reads, out, run, choose, fields, valid, _⟩ :=
    Switch.head_refines pre deque ds counts rings getOrder data routes node
  have sorted : WfqSpec.Ordered (tags get s.packet_finish_times) ((values q).map UScalar.val) :=
    live.order.ordered
  refine ⟨_, _, _, run, choose, ?_, valid⟩
  rw [wins, eligible_head sorted, payloads ds hop, first_payload m _ 0 eligible]
  · unfold contenders at fields
    rw [← fields, Option.map_map]
    rfl
  · intro y mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact gate x hx

/-- The PFC step removes that precise slot, debits it and calls the
extracted WFQ tag check on the removed payload. -/
theorem monitored_start (map : Table table get) (live : Live get s (values q) none)
    {sel : PfcSelection} {eligible : Nat → Bool}
    (selected : Selected b.order.isSome m hop xs sel)
    (win : wins get s (values q) eligible = some sel.packet.id.val)
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (deque : Deque ops values q) (ds : Descriptors read flows packets image (values q) xs)
    (rings : Switch.Storage.Rings lanes contents) (e : Event) (phase : e.key.phase.val = 2)
    (positive : ∀ v ∈ xs, 0 < v.2.size_bytes.val) :
    ∃ result b' rest, pfc.egress.start lanes ops (BuiltinFnOnce _ _) e 0#u64 sel b q none
        (fun pair => wfq.selected table s.packet_finish_times pair.2 e.target) =
        ok (result, b', rest, some sel.packet.id) ∧
      StartView lanes contents b b' (some sel.packet.id) (xs.map (traffic hop))
        m e cursor sel selected.class_bound (.Ok ()) result ∧
      WfqSpec.select (WfqProof.port get s (values q) none) eligible =
        WfqProof.port get s (values rest) (some sel.packet.id) ∧
      Live get s (values rest) (some sel.packet.id) ∧
      Bound get s.packet_finish_times sel.packet.id.val := by
  have pos : ((values q).map UScalar.val)[sel.position.val]? = some sel.packet.id.val := by
    rw [payloads ds hop, List.getElem?_map, selected.pick.payload.1]; rfl
  have bound := (live.pick win pos rfl).2.2
  have discipline := WfqProof.selected_refines map bound e.target
  obtain ⟨result, b', rest, busy, answer, run, call, erase, view⟩ :=
    selected.start (work := BuiltinFnOnce _ _)
      (ctx := fun pair => wfq.selected table s.packet_finish_times pair.2 e.target)
      pre deque ds rings e phase positive (fun _ _ => ⟨_, discipline⟩)
  change wfq.selected table s.packet_finish_times sel.packet.id e.target = ok answer at call
  rw [discipline, ok.injEq] at call
  subst answer
  have busyEq : busy = some sel.packet.id := by
    obtain ⟨_, _, same, _⟩ := view
    exact same
  subst busy
  exact ⟨result, b', rest, run, view, live.pick win pos erase⟩

end WfqProof
