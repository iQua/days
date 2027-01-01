import Proof.Dispatch.ReadyAt
import Proof.Dispatch.PortLaunch

/-! # The row after forwarding and publishing a switch service

Forwarding changes the side tables after the reply has left the queue.
Publishing the pair of events then advances the cursor of the whole LP. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open scoped HostArm

variable {bits : SentBits} {trim : Bool} {x z w y : Rust} {node : image.NodeDescriptor}
    {packet : image.PacketDescriptor} {parent : Raw} {slot : Usize} {target : event.NodeId}
    {suffix : scalar.pfc.egress.Suffix} {blank out : alloc.vec.Vec event.Event}
    {R N : Row Kept} {first : U64}

theorem published_at (M : Moved bits x z slot.val R N)
    (same : z.spray = x.spray) (store : StoreProof.StoreInv StoreProof.payloadOf z.packets)
    (start : N.cursor = first.val) (D : Forwarded bits trim z w node target packet)
    (send : scalar.switch.TransitionState.publish_switch_children w slot parent none suffix blank =
      ok (.Ok (), y, out)) :
    ∃ mid cursor last, Moved bits x y slot.val R { N with cursor := last.val } ∧
      Batch parent first blank [] cursor mid ∧ suffix.emit parent cursor mid = ok (.Ok (), last, out) ∧
      StoreProof.StoreInv StoreProof.payloadOf y.packets ∧ packets y = packets z ∧
      saved y.packets = saved z.packets ∧ ledger y = ledger z ∧
      ∀ m p, HostArm.held y m p = HostArm.held w m p := by
  obtain ⟨hs, ss, rfl, form⟩ := D.fields
  let f := row bits z.switch_queue_bytes z.switch_pfc_orders z.image
  let priorRows : List (Row Kept) := (hostStorage bits).rows x .switch
  have inside : slot.val < priorRows.length := (List.getElem?_eq_some_iff.mp M.old).1
  have rows : ss.val.mapIdx f = priorRows.set slot.val N :=
    D.switches.trans M.new
  have at' := congrArg (·[slot.val]?) rows
  rw [List.getElem?_set_self inside, List.getElem?_mapIdx] at at'
  obtain ⟨s, read, rfl⟩ := Option.map_eq_some_iff.mp at'
  have seq : s.next_origin_seq = first := UScalar.eq_of_val_eq start
  obtain ⟨mid, cursor, last, states, ps, prior, emit, _, rfl, kept, table, lengths, written⟩ :=
    published (slot := slot) (x := { z with hosts := hs, switch_states := ss }) read store send
  rw [seq] at prior
  have singles := Routing.Inventory.replace D.single read
    (show Routing.links { s with next_origin_seq := last } = Routing.links s from rfl)
  refine ⟨mid, cursor, last, ?_, prior, emit, kept, table, lengths, rfl,
    fun _ _ => HostArm.held_switch read written rfl (fun _ _ => rfl) (fun _ _ => rfl)⟩
  refine { M with
    hosts := D.hosts.trans M.hosts
    new := ?_
    single := by
      change Routing.Inventory z.image states.val
      dsimp only at written
      rw [written]; exact singles
    paths := .of M.net same
    calm := ⟨M.calm.flag, M.calm.ledger, form.trans M.calm.form⟩ }
  change states.val.mapIdx f = _
  dsimp only at written
  rw [written, mapped_set, rows, List.set_set]
  rfl

theorem Installed.advance {L K : Row Kept} {p : PortRow} {j last : Nat}
    (installed : Installed bits x z slot.val j R N p L K)
    (moved : Moved bits x y slot.val R { N with cursor := last }) :
    Installed bits x y slot.val j R { N with cursor := last } p L { K with cursor := last } :=
  ⟨moved, installed.found, installed.input, installed.ports, installed.rest, installed.output, rfl, installed.departed⟩

end DispatchProof.SwitchReady
