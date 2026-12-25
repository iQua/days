import Proof.Wfq.Counts
import Proof.Wfq.Listing
import Proof.Wfq.Release

/-! Compositions at the switch boundary. Q1 leaves the waiting line
alone for ranked service. A successful admission runs the WFQ step on
that line. Its physical counts, tag table and full records agree. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics alloc.vec

/-- Pre- and post-admission positions on the plain Q1 path. This equality
also holds for a drop or refusal, which does not run the scheduler. -/
theorem ranked_plain {e : Event} {pending attached : Bool} {drops bytes : U64} {size : Nat}
    {busy : Option PayloadId} {ids : List PayloadId} {decision : Option QueueSpec.Action}
    {out : core.result.Result pfc.egress.Admission ExecutionError}
    {bytes' drops' : U64} {pending' : Bool} {ids' : List PayloadId}
    (step : QueueRole.Arrived e pending drops bytes size attached busy ids .Ranked decision
      (out, bytes', pending', drops', ids')) : ids' = ids := by
  cases decision with
  | none => exact congrArg (fun r => r.2.2.2.2) step
  | some action =>
    simp only [QueueRole.Arrived] at step
    split at step
    · obtain ⟨_, _, eq⟩ := step
      exact congrArg (fun r => r.2.2.2.2) eq
    split at step
    · obtain ⟨_, _, eq⟩ := step
      exact congrArg (fun r => r.2.2.2.2) eq
    · exact congrArg (fun r => r.2.2.2.2) step

theorem ranked_monitored (ids : List PayloadId) (id : PayloadId)
    (result : core.result.Result pfc.egress.Admission ExecutionError) :
    QueueRole.after .Ranked ids id result = ids := by
  cases result <;> simp [QueueRole.after, QueueRole.placed]

variable {A T D : Type} {a : wfq.Arithmetic A Q Nat} {table : wfq.Tags T Q}
  {get : Lookup T} {s : State T} {values : D → List PayloadId}
  {read : pfc.host.Queue D} {write : queue.Waiting D} {q : D}
  {classOf : Nat → Nat} {busy : Option PayloadId} {ids : List PayloadId} {p : PacketDescriptor}

theorem Valid.fits (valid : Valid s) (p : PacketDescriptor) :
    classId s p < (clock s).activePackets.length := by
  obtain ⟨i, _, _, slot⟩ := valid.slot p
  simpa only [clock, List.length_map, valid.counts, slot.value] using
    (show classId s p < s.weights.val.length by rw [slot.value]; exact slot.bound)

/-- A switch may set CE between insertion and the enqueue record. -/
theorem Tagged.mark {out : State T} {start finish : Rat}
    (h : Tagged get s out p start finish) (ce : Bool) :
    Tagged get s out { p with ecn_marked := ce } start finish :=
  ⟨h.kept, h.tag, h.nonnegative, h.service_eq, h.same, h.other⟩

theorem admitted (ex : Exact a) (map : Table table get)
    (live : Live get s ids busy) (counts : Accounted classOf (port get s ids busy))
    (line : QueueRole.Line write values) (deque : PfcControl.PortQueue.Deque read values q)
    (staged : values q = ids) (classEq : classOf p.id.val = classId s p)
    (e : Event) (rate : U64) (slot : Usize) (priority : U8) (ce : Bool)
    (same : e.payload = p.id) (fresh : get s.packet_finish_times e.payload.val = none)
    (time : s.last_updated_ns.val ≤ e.key.time_ns.val)
    (short : ids.length + busy.toList.length < U64.max) :
    ∃ out q' start finish r,
      wfq.enqueue a table read write s q p e.key.time_ns rate e.target = ok (.Ok (), out, q') ∧
      WfqSpec.enqueue (port get s ids busy) rate.val e.key.time_ns.val (packet p) =
        .ok (port get out (values q') busy, start, finish) ∧
      Live get out (values q') busy ∧ Accounted classOf (port get out (values q') busy) ∧
      (∀ id ∈ ids ++ busy.toList,
        get out.packet_finish_times id.val = get s.packet_finish_times id.val) ∧
      wfq.record a table .Enqueue e.key e.target slot rate out {p with ecn_marked := ce}
        priority (Vec.new _) (Vec.new _) = ok (.Ok r) ∧
      Recorded r (observation e.key e.target slot rate out p (.enqueue priority.val start finish)) := by
  subst ids
  rw [same] at fresh
  have room : count s p < U64.max :=
    counts.room (classId s p) (by simpa [port, Option.toList_map] using short)
  obtain ⟨out, q', start, finish, run, valid, step, tag⟩ :=
    enqueue_refines ex map live.valid e.key.time_ns rate e.target busy time room line deque
      (fun i mem => live.present i (List.mem_append_left _ mem)) live.order.ordered fresh
  obtain ⟨next, keep⟩ := live.insert valid fresh step tag
  have account := counts.enqueued (x := packet p) classEq
    (by rw [show (packet p).id = p.id.val from rfl, classEq]; exact live.valid.fits p) step
  obtain ⟨r, call, recd⟩ :=
    record_enqueue_refines ex map valid (tag.mark ce) e.key e.target slot rate priority
  exact ⟨_, _, _, _, _, run, step, next, account, keep, call, recd⟩

/-- Both the positive count and presence of the completing tag follow
from the busy slot and inventory. The record observes the retired state. -/
theorem completed (ex : Exact a) (map : Table table get)
    (live : Live get s ids (some p.id)) (counts : Accounted classOf (port get s ids (some p.id)))
    (classEq : classOf p.id.val = classId s p) (e : Event) (rate : U64) (slot : Usize)
    (same : e.payload = p.id) (time : s.last_updated_ns.val ≤ e.key.time_ns.val) :
    ∃ out r, Retired a table get s out ids p e rate ∧
      Accounted classOf (port get out ids none) ∧ get out.packet_finish_times e.payload.val = none ∧
      wfq.record a table .Complete e.key e.target slot rate out p 0#u8 (Vec.new _) (Vec.new _) =
        ok (.Ok r) ∧ Recorded r (observation e.key e.target slot rate out p .complete) := by
  have pos : 0 < count s p := counts.positive (x := packet p) rfl classEq
  obtain ⟨out, step, _⟩ := retire ex map live e rate time pos
  obtain ⟨r, call, recd⟩ := record_complete_refines ex table out p e.key e.target slot rate
  have account := counts.complete (x := packet p) rfl classEq
    (by rw [show (packet p).id = p.id.val from rfl, classEq]; exact live.valid.fits p) step.2.1
  exact ⟨out, r, step, account, same.symm ▸ step.2.2.2.1, call, recd⟩

/-- All service paths report the selected packet first, then both halves
of the remaining deque, even when the ready request named another packet. -/
theorem recorded_choice {R : Type} {lookup : Reader R} {ctx : R} {descriptor : Nat → Packet}
    {priority : Nat → Nat} (ex : Exact a) (map : Table table get)
    (left right : Slice PayloadId) (c : U8)
    (live : Live get s (left.val ++ right.val) (some p.id))
    (desc : packet p = descriptor p.id.val) (pv : c.val = priority p.id.val)
    (all : ∀ id ∈ left.val ++ right.val,
      ShowsPacket get s.packet_finish_times descriptor priority lookup ctx id)
    (fits : 1 + (left.val ++ right.val).length ≤ Usize.max)
    (e : Event) (rate : U64) (slot : Usize) (paused : Vec U8) :
    ∃ v r,
      wfq.listing a table lookup s.packet_finish_times e.target (some (p,c)) (left,right) ctx =
        ok (.Ok v) ∧
      wfq.record a table .Select e.key e.target slot rate s p 0#u8 v paused = ok (.Ok r) ∧
      Recorded r (observation e.key e.target slot rate s p
        (.select ((tags get s.packet_finish_times p.id.val).getD 0)
          (rows get s.packet_finish_times descriptor priority (p.id :: (left.val ++ right.val)))
          (paused.val.map UScalar.val))) := by
  have head := live.present p.id (by simp)
  obtain ⟨v, run, order⟩ := listing_refines ex map e.target left right (some (p,c)) all
    (by intro x h; cases h; exact ⟨rfl, desc, pv, head⟩)
    (by simpa [selectedIds, Nat.add_comm] using fits)
  obtain ⟨r, call, recd⟩ := record_select_refines (p := p) ex map head e.key e.target slot rate v paused
  rw [order] at recd
  exact ⟨v, r, run, call, recd⟩

end WfqProof
