import Proof.Pfc.SwitchRestore
import Proof.Pfc.SwitchPublish
import Proof.Pfc.SwitchArrival

/-! Compose selection and service using the same physical queue. In
both paths the descriptor at the winning slot is the one returned,
including fields not used by the PFC classifier. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole HostRole
open LeanGuard.Days.Semantics

variable {K Q C P F I H R : Type} {ops : pfc.host.Queue Q}
  {ctrl : pfc.reception.Controllers C} {sets : Reception.Sets C}
  {read : Reception.PacketRead P} {flows : Reception.FlowRead F} {packets : P} {image : F}
  {lanes : pfc.order.Lane K} {contents : K → List U64}
  {lookup : OrderRead I K} {slot : I} {values : Q → List PayloadId} {queue : Q}
  {b : pfc.egress.Buffer K} {cursor : U64} {m : Pfc.PauseMask}
  {xs : Packets} {hop : Hop} {s : PfcSelection} {indexed : Bool} {fifo : Bool}

/-- Common postcondition of both service planners. -/
structure Selected (indexed : Bool) (m : Pfc.PauseMask) (hop : Hop)
    (xs : Packets) (s : PfcSelection) : Prop where
  pick : Pick indexed m (xs.map (traffic hop)) s
  descriptor : (xs.map Prod.snd)[s.position.val]? = some s.packet
  class_bound : s.priority.val < 8

theorem selected_of_pick {ids : List PayloadId}
    (ds : Descriptors read flows packets image ids xs)
    (pick : Pick indexed m (xs.map (traffic hop)) s)
    (member : ∃ v ∈ xs, s.packet = v.2) : Selected indexed m hop xs s := by
  obtain ⟨v, hv, eq⟩ := member
  have atPos := pick.payload.1
  rw [List.getElem?_map] at atPos
  obtain ⟨w, inQueue, fields⟩ := Option.map_eq_some_iff.mp atPos
  have id : w.2.id = s.packet.id := UScalar.eq_of_val_eq (congrArg Traffic.payload fields)
  have actual := ds.packet w (List.mem_of_getElem? inQueue)
  rw [id, eq, ds.packet _ hv, ok.injEq] at actual
  have same := core.result.Result.Ok.inj actual
  exact ⟨pick, by rw [List.getElem?_map, inQueue, eq, same]; rfl, pick.bound ds.classes⟩

theorem head_refines {fetch : SelectedRead R} {route : RouteRead H} {ctx : R} {links : H}
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (deque : Deque ops values queue) (ds : Descriptors read flows packets image (values queue) xs)
    (counts : Reception.Counts ctrl sets m) (rings : Storage.Rings lanes contents)
    (get : lookup.call_once slot () = ok b.order)
    (data : ∀ v ∈ xs, fetch.call_once ctx v.2.id = ok (.Ok v.2))
    (routes : ∀ v ∈ xs, route.call_once links v.2 = ok (.Ok (v.1, hop v.1 v.2.kind)))
    (node : NodeId) :
    ∃ hit reads out,
      pfc.order.first lanes ops ctrl lookup read flows node queue sets slot packets image =
        ok (.Ok (hit, reads)) ∧ pfc.order.selected fetch route hit ctx links = ok (.Ok out) ∧
      out.map winner = (contenders m (xs.map (traffic hop))).head? ∧
      (∀ sel ∈ out, Selected b.order.isSome m hop xs sel) ∧
      (b.order.isSome → reads.val = 0) := by
  obtain ⟨hit, reads, run, found, cost⟩ :=
    first_refines deque ds counts rings get pre.order.stored node
  obtain ⟨out, chosen, fields, member⟩ := selected_refines found data routes
  refine ⟨_, _, _, run, chosen, fields, ?_, cost⟩
  intro sel hs
  rw [show out = some sel from hs] at fields
  exact selected_of_pick ds (Pick.head found fields) (member sel hs)

/-- An RR policy chooses among eligible packets only. It never sees
a blocked packet as an eligible candidate of some other class. -/
theorem round_robin_refines {incoming : Incoming H} {links : H}
    (deque : Deque ops values queue) (ds : Descriptors read flows packets image (values queue) xs)
    (counts : Reception.Counts ctrl sets m) (active : Active false b.order.isSome m)
    (routes : ∀ v ∈ xs, incoming.call links (v.1, v.2.kind) = ok (.Ok (hop v.1 v.2.kind))) :
    ∃ eligible, pfc.order.candidates ops ctrl read flows incoming queue (some sets)
        packets image links = ok (.Ok eligible) ∧
      eligible.packets.val = offered m xs ∧
      ∀ rank : Usize, rank.val < eligible.packets.val.length →
        ∃ sel, eligible.winner rank = ok sel ∧
          (contenders m (xs.map (traffic hop)))[rank.val]? = some (winner sel) ∧
          Selected b.order.isSome m hop xs sel := by
  obtain ⟨eligible, run, aligned⟩ := candidates_refines deque ds counts routes
  refine ⟨_, run, aligned.input, ?_⟩
  intro rank valid
  rw [aligned.input] at valid
  obtain ⟨sel, pick, packet, fields⟩ := aligned.winner rank valid
  have present : b.order.isSome = false := by
    cases eq : b.order.isSome
    · rfl
    · cases active.indexed_fifo eq
  refine ⟨sel, pick, fields, selected_of_pick ds (by rw [present]; exact Pick.rank fields) ?_⟩
  obtain ⟨v, hv, eq⟩ := List.mem_map.mp (List.getElem_mem valid)
  exact ⟨v, (List.mem_filter.mp hv).1, packet.trans eq.symm⟩

theorem Selected.start {T : Type} {work : Discipline T Q} {ctx : T}
    (sel : Selected b.order.isSome m hop xs s)
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (deque : Deque ops values queue) (ds : Descriptors read flows packets image (values queue) xs)
    (rings : Storage.Rings lanes contents) (e : Event) (phase : e.key.phase.val = 2)
    (positive : ∀ v ∈ xs, 0 < v.2.size_bytes.val)
    (discipline : ∀ rest, values rest = (values queue).eraseIdx s.position.val →
      ∃ answer, work.call_once ctx (rest, s.packet.id) = ok answer) :
    ∃ result b' rest busy answer, pfc.egress.start lanes ops work e 0#u64 s b queue none ctx =
        ok (result, b', rest, busy) ∧
      work.call_once ctx (rest, s.packet.id) = ok answer ∧
      values rest = (values queue).eraseIdx s.position.val ∧
      StartView lanes contents b b' busy (xs.map (traffic hop)) m e cursor s
        sel.class_bound answer result := by
  obtain ⟨v, mem, equal⟩ := List.mem_map.mp (List.mem_of_getElem? sel.descriptor)
  have size := positive v mem
  rw [equal] at size
  have ids : (values queue).map UScalar.val = (xs.map (traffic hop)).map Traffic.payload := by
    simp [ds.ids_match, traffic, Function.comp_def]
  obtain ⟨_, _, _, _, _, run, call, keep, _, view⟩ :=
    start_refines pre rings sel.pick sel.class_bound deque ids phase size discipline
  exact ⟨_, _, _, _, _, run, call, keep, view⟩

/-- On completion the reservation names the first eligible packet
regardless of the ordinary discipline used at service start. -/
theorem release_refines {T : Type} {finish : Finish T} {ctx : T}
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (deque : Deque ops values queue) (ds : Descriptors read flows packets image (values queue) xs)
    (counts : Reception.Counts ctrl sets m) (rings : Storage.Rings lanes contents)
    (get : lookup.call_once slot () = ok b.order)
    (e : Event) (busy : Option PayloadId) (pending : Bool) (departed : U64) (answer : Status)
    (work : busy = some e.payload → finish.call_once ctx () = ok answer) :
    ∃ hit reads result,
      pfc.order.first lanes ops ctrl lookup read flows e.target queue sets slot packets image =
        ok (.Ok (hit, reads)) ∧
      pfc.egress.complete finish e (hit.map Prod.snd) busy pending departed ctx =
        ok result ∧
      CompletionView e (port m (xs.map (traffic hop)) busy pending cursor)
        busy departed answer result := by
  obtain ⟨hit, reads, run, found, _⟩ :=
    first_refines deque ds counts rings get pre.order.stored e.target
  have first : First m ((xs.map (traffic hop)).map Traffic.waiter) 0 hit := by
    rw [List.map_map]; exact found
  obtain ⟨_, call, view⟩ := complete_refines first e busy pending cursor departed answer work
  exact ⟨_, _, _, run, call, view⟩

end PfcControl.Switch
