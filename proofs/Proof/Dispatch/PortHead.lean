import Proof.Dispatch.SwitchDrop
import Proof.Dispatch.PortReplace

/-! # Records in the first port

A SACK option is kept in queue zero for the whole switch. Each port
shows only the options of waiting packets. Removing a record for a
packet that is absent from every queue leaves the entire row intact. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady

abbrev Queues := alloc.vec.Vec image.SwitchQueueState

structure HeadEdit (s : image.SwitchState) (qs : Queues) (id : Nat) : Prop where
  edit : ∃ head control, s.queues.val[0]? = some head ∧
    qs.val = s.queues.val.set 0 { head with pfc := control } ∧ unrecorded control = unrecorded head.pfc ∧
    ∀ p, p ≠ id → sides control p = sides head.pfc p

variable {s : image.SwitchState} {qs : Queues} {id : Nat}
  {bits : SentBits} {bytes : Slice (alloc.vec.Vec U64)} {orders : Option scalar.PfcClassOrders}
  {net : image.SimulationImage} {slot : Nat}

theorem HeadEdit.links (h : HeadEdit s qs id) : qs.val.map image.SwitchQueueState.egress_link = Routing.links s := by
  obtain ⟨q, _, at', update, _⟩ := h.edit
  exact same_links (u := { s with queues := qs }) at' update rfl

theorem HeadEdit.others (h : HeadEdit s qs id) (p : Nat) (ne : p ≠ id) :
    sides (qs.val.head?.bind (·.pfc)) p = sides (s.queues.val.head?.bind (·.pfc)) p := by
  obtain ⟨q, control, at', update, _, others⟩ := h.edit
  rw [List.head?_eq_getElem?, List.head?_eq_getElem?, update, List.getElem?_set_self
    (List.getElem?_eq_some_iff.mp at').1, at']
  exact others p ne

private theorem hidden {T : Type} {ids : List Nat} {a b : Nat → Option T} (absent : id ∉ ids)
    (same : ∀ p, p ≠ id → a p = b p) :
    (fun p => if p ∈ ids then a p else none) = fun p => if p ∈ ids then b p else none := by
  funext p
  split
  · rename_i mem; exact same p (fun eq => absent (eq ▸ mem))
  · rfl

theorem HeadEdit.row_eq (h : HeadEdit s qs id)
    (absent : id ∉ (row bits bytes orders net slot s).queue) :
    row bits bytes orders net slot { s with queues := qs } = row bits bytes orders net slot s := by
  have other := h.others
  obtain ⟨head, c, first, update, clear, others⟩ := h.edit
  let u := { s with queues := qs }
  have size : u.queues.val.length = s.queues.val.length := by simp [u, update]
  have head' := next_port (u := u) first update
  have wait : waitingPackets { head with pfc := c } = waitingPackets head := by
    have eq : high c = high head.pfc := by
      rw [← high_erase { head with pfc := c }, ← high_erase head]
      exact congrArg high clear
    simp [waitingPackets, eq]
  have write {α : Type} (f : image.SwitchQueueState → α) (eq : f {head with pfc := c} = f head) :
      u.queues.val.map f = s.queues.val.map f := by
    have at' : (s.queues.val.map f)[0]? = some (f {head with pfc := c}) := by rw [List.getElem?_map, first, eq]; rfl
    obtain ⟨len, same'⟩ := List.getElem?_eq_some_iff.mp at'
    change qs.val.map _ = _
    rw [update, List.map_set]
    exact (congrArg _ same'.symm).trans (List.set_getElem_self len)
  have ports := write (portRow bits slot) (by simp only [portRow, wait])
  have kept : (row bits bytes orders net slot u).rest = (row bits bytes orders net slot s).rest := by
    refine Kept.ext_info rfl (write erase (by simp [erase, clear])) rfl rfl rfl rfl
      (by simp only [row, List.length_mapIdx, List.length_tail, size]) ?_
    intro i inside
    simp only [row, List.length_mapIdx, List.length_tail] at inside
    have nonempty := (List.getElem?_eq_some_iff.mp first).1
    have lt : i < s.queues.val.length := by omega
    have avoid {q : image.SwitchQueueState} (at' : s.queues.val[i]? = some q) :
        id ∉ (waitingPackets q).map (·.val) := fun mem => absent (port_mem (port_read at') mem)
    cases i with
    | zero =>
      rw [info_at first, info_at head']
      simp only [portInfo, wait]
      exact congrArg₂ (PortInfo.mk _) (hidden (avoid first) fun p ne => congrArg SideRecords.hops (others p ne))
        (hidden (avoid first) fun p ne => congrArg SideRecords.sack (other p ne))
    | succ i =>
      have at' : s.queues.val[i+1]? = some s.queues.val[i+1] := List.getElem?_eq_getElem lt
      have after : u.queues.val[i+1]? = some s.queues.val[i+1] := by
        change qs.val[i+1]? = _
        rw [update, List.getElem?_set_ne (Nat.zero_ne_add_one _), at']
      rw [info_at at', info_at after]
      exact congrArg (PortInfo.mk _ _) (hidden (avoid at') fun p ne => congrArg SideRecords.sack (other p ne))
  exact congrArg₂ (fun ps k => Row.mk ps s.departed_packets.val s.next_origin_seq.val k) ports kept

end DispatchProof.SwitchArrive
