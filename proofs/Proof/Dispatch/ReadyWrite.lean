import Proof.Dispatch.PortDebit
import Proof.Dispatch.ReadyPublish

/-! # Replacing one serviced queue, before emitting the children -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open SwitchArrive (localPort side_same)
open scoped HostArm

variable {bits : SentBits} {x y z : Rust} {s u : image.SwitchState} {q q' : image.SwitchQueueState}
    {j slot i : Nat} {payload : event.PayloadId} {e : StoreSpec.Entry image.PacketDescriptor}
    {egress : event.LinkId} {target : core.result.Result event.NodeId scalar.ExecutionError}
    {node : image.NodeDescriptor} {parent : Raw} {policy : Policy} {trim : Bool}
    {blank : alloc.vec.Vec event.Event}

abbrev priorRow (bits : SentBits) (x : Rust) (slot : Nat) (s : image.SwitchState) :=
  row bits x.switch_queue_bytes x.switch_pfc_orders x.image slot s

abbrev atLine (bits : SentBits) (x : Rust) (slot j : Nat) (s : image.SwitchState) (q : image.SwitchQueueState) :=
  localRow (priorRow bits x slot s) j (portRow bits slot q)

theorem ready_idle (real : Real (hostStorage bits) x)
    (read : x.switch_states.val[slot]? = some s) (found : s.queues.val[j]? = some q)
    (free : q.in_service = none)
    (pick : policy.pick (localPort bits x slot j s) (lineOf q) (seenIn x (lineOf q)) = none)
    (update : u.queues.val = s.queues.val.set j { q with tx_ready_pending := false })
    (shape : u = { s with queues := u.queues }) {states : alloc.vec.Vec image.SwitchState}
    (written : states.val = x.switch_states.val.set slot u) :
    ∃ N K, ReadyAt bits false true trim policy x { x with switch_states := states } node parent blank blank
      slot j (priorRow bits x slot s) N (portRow bits slot q) (atLine bits x slot j s q) K := by
  let r := priorRow bits x slot s
  let p := portRow bits slot q
  let n : Row Kept := { r with ports := r.ports.set j { p with wake := false } }
  let k := Row.one p.queue p.busy p.sent false r.departed r.cursor (atPort r j)
  have same : s.queues.val = s.queues.val.set j q := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp found
    rw [← eq, List.set_getElem_self]
  have idle : priorRow bits x slot u = n := port_idle found update shape
  have output : atPort n j = atPort r j := by
    have ps : n.ports = r.ports.set j { p with wake := false } := rfl
    by_cases one : r.layout = none
    · rw [atPort_one one, atPort_one ((layout_write ps).mpr one)]
    · rw [atPort, atPort, Row.layout_some one, Row.layout_some (mt (layout_write ps).mp one)]
  have moved : Moved bits x { x with switch_states := states } slot r n := by
    rw [← idle]
    exact moved_ports read written (fun _ _ => rfl) rfl (same_links found update rfl) real.single
      rfl rfl rfl rfl (.of rfl rfl) ⟨rfl, rfl, rfl⟩
  have sides := side_same found update rfl rfl
  refine ⟨n, k, .idle ⟨moved, port_read found, rfl, rfl, ?_, output, rfl, rfl⟩
    (by change q.in_service.map _ = none; rw [free]; rfl) pick rfl rfl rfl ?_ rfl⟩
  · exact port_uncharged (bits := bits) (bytes := x.switch_queue_bytes) (orders := x.switch_pfc_orders)
      (net := x.image) (slot := slot) found same rfl rfl rfl
  · exact fun _ _ => HostArm.held_switch read written rfl
      (fun _ _ => by rw [sides.1]) (fun _ _ => congrArg (fun t => replyIn t _) sides.2)

theorem queue_unique {R : Row Kept} {p : PortRow} (unique : R.queue.Nodup)
    (found : R.ports[j]? = some p) : p.queue.Nodup := by
  rw [Row.queue, PortRow.around found] at unique
  exact (List.nodup_append.mp (List.nodup_append.mp unique).2.1).1

theorem StartedAt.install (F : StartedAt j true x y slot s q q' egress i payload e target)
    (found : s.queues.val[j]? = some q) (update : u.queues.val = s.queues.val.set j q')
    (shape : u = { s with queues := u.queues })
    (unique : (priorRow bits x slot s).queue.Nodup)
    (other : OtherOrders x y slot j)
    (start : policy.start (localPort bits x slot j s) (seenIn x (lineOf q)) i parent =
      { leaving (localPort bits x slot j s) (seenIn x (lineOf q)) i with
        bytes := counter s j y.switch_queue_bytes.val[slot]?, queues := [erase q']
        order := orderAt y.switch_pfc_orders slot j })
    (moved : Moved bits x z slot (priorRow bits x slot s)
      (row bits y.switch_queue_bytes y.switch_pfc_orders x.image slot u)) :
    let R := priorRow bits x slot s
    let N := row bits y.switch_queue_bytes y.switch_pfc_orders x.image slot u
    let p := portRow bits slot q
    let K := Row.one (p.queue.eraseIdx i) (some payload.val) (bits .switch slot payload.val) false
      R.departed s.next_origin_seq.val (policy.start (atPort R j) (seenIn x p.queue) i parent)
    Installed bits x z slot j R N p (localRow R j p) K ∧ payload.val ∉ N.queue := by
  let r := priorRow bits x slot s
  let n := row bits y.switch_queue_bytes y.switch_pfc_orders x.image slot u
  let p := portRow bits slot q
  have hit : r.ports[j]? = some p := port_read found
  obtain ⟨rest, output⟩ := F.rest found update shape (queue_unique unique hit) other start
  have left : lineOf q' = (lineOf q).eraseIdx i := by rw [lineOf, F.left, ← List.eraseIdx_map]
  have ps : n.ports = r.ports.set j (p.start i payload.val (bits .switch slot payload.val)) := by
    simp only [n, r, row, update, List.map_set]
    apply congrArg
    simp only [p, portRow, F.busy, Option.map_some, Option.any_some, F.wake, PortRow.start]
    exact congrArg (fun line => PortRow.mk line _ _ _) left
  refine ⟨⟨moved, hit, rfl, ps, rest, output, ?_, ?_⟩, ?_⟩
  · rw [shape]; rfl
  · rw [shape]; rfl
  · have at' : r.queue[PortRow.offset r.ports j + i]? = some payload.val := PortRow.found_at hit F.position
    have waits : n.queue = r.queue.eraseIdx (PortRow.offset r.ports j + i) := by
      rw [Row.queue, ps]
      exact PortRow.start_waiting hit (List.getElem?_eq_some_iff.mp F.position).1 _ _
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
    change payload.val ∉ n.queue
    rw [waits, ← eq, ← List.Nodup.erase_getElem unique _ inside]
    exact unique.not_mem_erase

end DispatchProof.SwitchReady
