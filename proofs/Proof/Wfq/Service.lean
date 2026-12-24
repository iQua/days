import Proof.Wfq.Complete
import Proof.Wfq.Inventory
import Proof.Wfq.Enqueue
import Proof.Queue.Role
import Mathlib.Data.List.Nodup

/-! The queue holds each live payload once. The same tag remains attached
to a selected packet through any number of intervening arrivals. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open PfcControl.PortQueue

variable {A T D : Type} {a : wfq.Arithmetic A Q Nat} {table : wfq.Tags T Q} {get : Lookup T}
  {s : State T} {p : PacketDescriptor} {ids rest : List PayloadId} {busy : Option PayloadId}
  {ops : pfc.host.Queue D} {values : D → List PayloadId} {q : D}

structure Live (get : Lookup T) (s : State T) (ids : List PayloadId)
    (busy : Option PayloadId) : Prop where
  valid : Valid s
  order : Disciplined (port get s ids busy)
  good : ∀ k f, get s.packet_finish_times k = some f → Good f

theorem Live.present (h : Live get s ids busy) (id : PayloadId)
    (mem : id ∈ ids ++ busy.toList) : Bound get s.packet_finish_times id.val := by
  have hit := (h.order.live.2 id.val).mpr (by
    simpa only [port, Option.toList_map, ← List.map_append] using List.mem_map_of_mem
      (f := UScalar.val) mem)
  obtain ⟨f, found⟩ := Option.isSome_iff_exists.mp (show (get s.packet_finish_times id.val).isSome by
    simpa [port, tags] using hit)
  exact ⟨f, found, h.good _ _ found⟩

theorem Live.insert (h : Live get s ids busy) {out : State T} {start finish : Rat}
    {now rate : Nat} (valid : Valid out) (fresh : get s.packet_finish_times p.id.val = none)
    (step : WfqSpec.enqueue (port get s ids busy) rate now (packet p) =
      .ok (port get out rest busy, start, finish)) (tag : Tagged get s out p start finish) :
    Live get out rest busy ∧
    ∀ id ∈ ids ++ busy.toList, get out.packet_finish_times id.val = get s.packet_finish_times id.val := by
  have ok := h.order.enqueued (by simp [port, tags, packet, fresh]) step
  refine ⟨⟨valid, ok, ?_⟩, ?_⟩
  · intro k f found
    by_cases eq : k = p.id.val
    · obtain ⟨g, entry, good⟩ := tag.kept
      rw [eq, entry, Option.some.injEq] at found
      exact found ▸ good
    · rw [tag.other k eq] at found
      exact h.good _ _ found
  · intro id mem
    obtain ⟨f, old, _⟩ := h.present id mem
    exact tag.other _ (by intro e; rw [e, fresh] at old; contradiction)

theorem Live.retire (h : Live get s ids (some p.id)) {out : State T} {now rate : Nat}
    (valid : Valid out) (step : WfqSpec.complete (port get s ids (some p.id)) rate now (packet p) =
      .ok (port get out ids none))
    (change : ∀ id, get out.packet_finish_times id =
      if id = p.id.val then none else get s.packet_finish_times id) :
    Live get out ids none ∧ get out.packet_finish_times p.id.val = none ∧
      ∀ id ∈ ids, get out.packet_finish_times id.val = get s.packet_finish_times id.val := by
  have ok := h.order.complete rfl step
  refine ⟨⟨valid, ok, ?_⟩, by simp [change], ?_⟩
  · intro k f found
    rw [change] at found
    split at found
    · contradiction
    · exact h.good _ _ found
  · intro id mem
    have nd := h.order.live.1
    change (ids.map UScalar.val ++ [p.id.val]).Nodup at nd
    have no := (List.nodup_cons.mp (List.perm_append_comm.nodup_iff.mp nd)).1
    have ne : id.val ≠ p.id.val := fun eq => no (eq ▸ List.mem_map_of_mem mem)
    simp [change, ne]

def wins (get : Lookup T) (s : State T) (ids : List PayloadId) (eligible : Nat → Bool) :=
  WfqSpec.winner (tags get s.packet_finish_times) ((ids.map UScalar.val).filter eligible)

theorem Live.head (h : Live get s ids none) :
    wins get s ids (fun _ => true) = ids.head?.map UScalar.val := by
  have sorted : WfqSpec.Ordered (tags get s.packet_finish_times) (ids.map UScalar.val) :=
    h.order.ordered
  simpa [wins] using eligible_head sorted (fun _ => true)

theorem Live.pick (h : Live get s ids none) {id : PayloadId} {i : Nat} {eligible : Nat → Bool}
    (win : wins get s ids eligible = some id.val)
    (pos : (ids.map UScalar.val)[i]? = some id.val) (erase : rest = ids.eraseIdx i) :
    WfqSpec.select (port get s ids none) eligible = port get s rest (some id) ∧
      Live get s rest (some id) ∧ Bound get s.packet_finish_times id.val := by
  have nd : (ids.map UScalar.val).Nodup := by simpa [port] using h.order.live.1
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp pos
  have drop : (ids.map UScalar.val).erase id.val = (ids.map UScalar.val).eraseIdx i := by
    rw [← eq, nd.erase_getElem i lt]
  have selected : WfqSpec.select (port get s ids none) eligible = port get s rest (some id) := by
    unfold wins at win
    simp only [WfqSpec.select, port, win, drop, erase, List.eraseIdx_map, Option.map_some]
  have ok := h.order.select rfl eligible
  rw [selected] at ok
  have after : Live get s rest (some id) := ⟨h.valid, ok, h.good⟩
  exact ⟨selected, after, after.present id (by simp)⟩

/-- Q1's head step with its actual WFQ tag read. The waiting byte debit
is the very one whose agreement with QueueSpec is proved in Q1-tail. -/
theorem plain_start (map : Table table get) (live : Live get s (values q) none)
    (pops : QueueRole.Pops ops values q) (node : NodeId) (bytes drops : U64) (pending : Bool)
    (xs : List QueueSpec.Packet)
    (same : (values q).map UScalar.val = (QueueRole.packetOf p :: xs).map QueueSpec.Packet.payload)
    (depth : bytes.val = (QueueRole.portOf (QueueRole.packetOf p :: xs) none pending drops).depth) :
    ∃ q' left post,
      queue.head ops (BuiltinFnOnce _ _) node q none bytes p.size_bytes
        (fun id => wfq.selected table s.packet_finish_times id node) =
        ok (.Ok p.id, q', some p.id, left) ∧
      (QueueRole.portOf (QueueRole.packetOf p :: xs) none pending drops).serve (fun _ => true) =
        some (post, some (QueueRole.packetOf p)) ∧ post.waiting = xs ∧ left.val = post.depth ∧
      WfqSpec.select (port get s (values q) none) (fun _ => true) = port get s (values q') (some p.id) ∧
      Live get s (values q') (some p.id) ∧ Bound get s.packet_finish_times p.id.val := by
  obtain ⟨out, busy', left, q', run, tail, served⟩ := QueueRole.head_refines
    (work := BuiltinFnOnce _ _) (ctx := fun id => wfq.selected table s.packet_finish_times id node)
    q pops node none bytes p.size_bytes (.Ok ()) (fun id first =>
      selected_refines map (live.present id (List.mem_append_left _ (List.mem_of_mem_head? first))) node)
  obtain ⟨post, serve, waiting, _, debit, id, outEq, payload, busyEq⟩ :=
    QueueRole.served_agrees (QueueRole.packetOf p) xs same depth rfl served
  have eq : id = p.id := UScalar.eq_of_val_eq payload
  rw [outEq, busyEq, eq] at run
  have pos : ((values q).map UScalar.val)[0]? = some p.id.val := by rw [same]; rfl
  have win : wins get s (values q) (fun _ => true) = some p.id.val := by
    rw [live.head, ← List.head?_map, same]; rfl
  exact ⟨q', left, post, run, serve, waiting, debit,
    live.pick win pos (by simp [tail, List.eraseIdx_zero])⟩

/-- After a credit grant the head-serving branch removes position zero.
The grant, ingress debit and credit return are the credit discipline. -/
theorem credit_start (map : Table table get) (live : Live get s (values q) none)
    (deque : Deque ops values q) (node : NodeId) {id : PayloadId}
    (front : (values q)[0]? = some id) :
    ∃ q', ops.remove q 0#usize = ok (some id, q') ∧
      wfq.selected table s.packet_finish_times id node = ok (.Ok ()) ∧
      WfqSpec.select (port get s (values q) none) (fun _ => true) = port get s (values q') (some id) ∧
      Live get s (values q') (some id) ∧ Bound get s.packet_finish_times id.val := by
  obtain ⟨q', take, remove⟩ := deque.remove 0#usize id front
  have pos : ((values q).map UScalar.val)[0]? = some id.val := by rw [List.getElem?_map, front]; rfl
  have win : wins get s (values q) (fun _ => true) = some id.val := by
    rw [live.head, List.head?_eq_getElem?, front]; rfl
  have result := live.pick win pos remove
  exact ⟨q', take, selected_refines map result.2.2 node, result⟩

end WfqProof
