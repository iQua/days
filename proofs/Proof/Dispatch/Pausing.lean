import Proof.Dispatch.HostPick
import Proof.Dispatch.SourceStore

/-! # A pause or resume frame at a port, as a host and a switch take it

The frame enters or leaves the controller set of one class (`Commands`). When the set becomes
empty, the port may serve the first queued packet whose class is open (`firstClear`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **What the frame does to the controller sets**: the shipped `apply` and `commit` for the
    set of the frame's class. `change` holds the gate bits after the frame, and whether it
    released the class. -/
def Commands (a : event.Event) (header : image.PfcHeader) (sets : Paused) (change : scalar.pfc.Change)
    (sets' : Paused) : Prop :=
  ∃ old row bits held new, sets.val[header.priority.val]? = some old ∧ setOps.members old = ok row ∧
    scalar.pfc.reception.mask setOps sets = ok bits ∧ scalar.pfc.apply row bits 0#u64 a header = ok change ∧
    scalar.pfc.commit setOps old change.record = ok (held, new) ∧
    sets'.val = sets.val.set header.priority.val new

/-- The state and the frame fix it. -/
theorem Commands.once {a : event.Event} {header : image.PfcHeader} {sets one two : Paused}
    {change change' : scalar.pfc.Change} (first : Commands a header sets change one)
    (second : Commands a header sets change' two) : change = change' ∧ one = two := by
  obtain ⟨old, row, bits, held, new, at', members, mask, apply, commit, is⟩ := first
  obtain ⟨old', row', bits', held', new', at2, members', mask', apply', commit', is'⟩ := second
  obtain rfl := Option.some.inj (at'.symm.trans at2)
  obtain rfl : row = row' := by simpa using members.symm.trans members'
  obtain rfl : bits = bits' := by simpa using mask.symm.trans mask'
  obtain rfl : change = change' := by simpa using apply.symm.trans apply'
  obtain ⟨rfl, rfl⟩ : held = held' ∧ new = new' := by simpa using commit.symm.trans commit'
  exact ⟨rfl, (Array.eq_iff ..).mpr (is.trans is'.symm)⟩

/-- The gate bits leave the packet's class open. -/
def clear (net : image.SimulationImage) (bits : Array Bool 8#usize) (packet : Seen) : Bool :=
  packet.all fun p => (flowAt net p.2.flow).all fun f =>
    (bits.val[PfcControl.Admission.packetClass f p.2.kind]?).all (!·)

/-- **The first queued packet whose class is open.** -/
def firstClear (net : image.SimulationImage) (bits : Array Bool 8#usize) (queue : List Nat) (seen : List Seen) :
    Option Nat :=
  ((queue.zip seen).find? fun q => clear net bits q.2).map (·.1)

section Scan

variable {T : Type} {lookup : PfcControl.Switch.ClassRead T} {ctx : T}
  {bits : Aeneas.Std.Array Bool 8#usize} {hit : Option (Usize × event.PayloadId)} {reads : Usize}
  {may : event.PayloadId → Bool}

/-- `position_slice` for the packet itself. -/
private theorem found_slice (agree : ∀ {b id}, Reads lookup ctx bits b id → may id = !b)
    (part : Slice event.PayloadId) (base i : Usize)
    (run : scalar.pfc.scan_slice_loop lookup part base bits ctx i = ok (.Ok (hit, reads))) :
    hit.map (·.2) = (part.val.drop i.val).find? may := by
  rw [scalar.pfc.scan_slice_loop.eq_def] at run
  dsimp only at run
  split at run
  · rename_i more
    have inside : i.val < part.val.length := by
      have := (UScalar.lt_equiv _ _).mp more; simpa using this
    obtain ⟨id, slot, run⟩ := bound run
    have here : part.val[i.val] = id := by
      rw [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem inside] at slot
      exact same slot
    obtain ⟨r, call, run⟩ := bound run
    rw [List.drop_eq_getElem_cons inside, here, List.find?_cons]
    cases r with
    | Err e => simp at run
    | Ok p =>
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    obtain ⟨b, bit, run⟩ := bound run
    have read : may id = !b := by
      refine agree ⟨p, call, ?_⟩
      rw [Array.index_usize, Array.getElem?_Usize_eq] at bit
      cases h : bits.val[p.val]? <;> simp [h] at bit; rw [bit]
    rw [read]
    cases b with
    | true =>
      obtain ⟨next, add, run⟩ := bound run
      have eq : next.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize
        rw [add] at this; simpa using this.2.1
      rw [found_slice agree part base next run, eq]; rfl
    | false =>
      obtain ⟨pos, add, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      cases same run; rfl
  · rename_i stop
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    have past : part.val.length ≤ i.val := by
      have := mt (UScalar.lt_equiv i (Slice.len part)).mpr stop
      simpa using this
    simp [List.drop_eq_nil_of_le past]
termination_by part.val.length - i.val
decreasing_by omega

/-- **The scan finds the first open packet of the whole ring**, itself. -/
theorem found (agree : ∀ {b id}, Reads lookup ctx bits b id → may id = !b)
    {left right : Slice event.PayloadId}
    (run : scalar.pfc.scan lookup left right bits ctx = ok (.Ok (hit, reads))) :
    hit.map (·.2) = (left.val ++ right.val).find? may := by
  unfold scalar.pfc.scan at run
  obtain ⟨r, first, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok pair =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨hit1, reads1⟩ := pair
  have one := found_slice agree left _ _ first
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at one
  rw [List.find?_append, ← one]
  cases hit1 with
  | some _ =>
    simp [core.option.Option.is_some] at run
    obtain ⟨rfl, _⟩ := run
    rfl
  | none =>
    simp only [core.option.Option.is_some] at run
    have two := found_slice agree right _ _ run
    simpa [show (0#usize).val = 0 from rfl] using two

end Scan

/-- **The packet that the shipped scan finds**, for the class test of the packet store. -/
theorem found_clear {x : Rust} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets) {q : Contents}
    {left right : Slice event.PayloadId} {bits : Array Bool 8#usize} {hit : Option (Usize × event.PayloadId)}
    {reads : Usize}
    {lookup : PfcControl.Switch.ClassRead (image.SimulationImage × packet_store.PacketStore scalar.ResidentPacket)}
    (reader : ∀ id, lookup.call (x.image, x.packets) id = scalar.resident_class x.image x.packets id)
    (cut : alloc.collections.vec_deque.VecDeque.as_slices q = ok (left, right))
    (run : scalar.pfc.scan lookup left right bits (x.image, x.packets) = ok (.Ok (hit, reads))) :
    hit.map (·.2.val) = firstClear x.image bits (q.contents.map UScalar.val) (seenOf x q.contents) := by
  have whole : left.val ++ right.val = q.contents := by
    unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
    split at cut
    · cases same cut; simp [Slice.from_val]
    · simp at cut
  have open' : ∀ {b id}, Reads lookup (x.image, x.packets) bits b id → clear x.image bits (seenAt x id) = !b := by
    rintro b id ⟨p, call, bit⟩
    rw [reader] at call
    unfold scalar.resident_class at call
    obtain ⟨r, read, call⟩ := bound call
    cases r with
    | Err e => simp at call
    | Ok d =>
    obtain ⟨cf, again, call⟩ := bound call
    cases same again
    obtain ⟨e, stored, rfl⟩ := packet_read inv read
    obtain ⟨f, flow, value⟩ := class_read call
    simp only [clear, seenAt, stored, Option.map_some, Option.all_some, Resident.seen, resident, flow, ← value, bit]
  have which := found (may := fun id => clear x.image bits (seenAt x id)) open' run
  rw [whole] at which
  have zip : (q.contents.map UScalar.val).zip (seenOf x q.contents) = q.contents.map fun id => (id.val, seenAt x id) := by
    rw [seenOf, List.zip_map']; rfl
  rw [firstClear, zip, List.find?_map, Option.map_map]
  have := congrArg (Option.map UScalar.val) which
  rw [Option.map_map] at this
  exact this

/-- **Whether the port wakes its transmitter**: only if it is idle and has no ready event
    pending. The result is the packet that the ready event names, and the ready bit. -/
def rung (busy : Option event.PayloadId) (pending : Bool) (candidate : Option event.PayloadId) :
    Option event.PayloadId × Bool :=
  if busy.isSome || pending then (none, pending) else (candidate, candidate.isSome)

/-- **The report of the frame**: the trace, if there is one, and then the end of its packet. -/
theorem finished {x y : Rust} {receipt : scalar.pfc.reception.Receipt}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.pfc.reception.Receipt.finish scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink
      receipt x = ok (.Ok (), y)) :
    receipt.result = .Ok () ∧ ∃ trace ps, y = { x with packets := ps, mechanism_transitions := trace } ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧
      StoreSpec.drop (packets x) receipt.terminal.val false = .ok (packets y) := by
  unfold scalar.pfc.reception.Receipt.finish at run
  obtain ⟨mode, _, rest⟩ := bound run
  clear run
  obtain ⟨x1, traced, run⟩ := bound rest
  clear rest
  obtain ⟨trace, rfl⟩ : ∃ trace, x1 = { x with mechanism_transitions := trace } := by
    cases mode with
    | Summary => cases same traced; exact ⟨x.mechanism_transitions, rfl⟩
    | Full =>
      obtain ⟨x2, push, extend⟩ := bound traced
      dsimp only [scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink] at push extend
      unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.push at push
      unfold scalar.TransitionState.Insts.Days_executorScalarPfcReceptionSink.extend at extend
      obtain ⟨_, _, push⟩ := bound push
      cases same push
      obtain ⟨⟨_, _⟩, _, extend⟩ := bound extend
      cases same extend
      exact ⟨_, rfl⟩
  obtain ⟨⟨r, x3⟩, mark, rest⟩ := bound run
  clear run
  cases r with
  | Err e => simp [uncurry] at rest
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at rest
  have eq := same rest
  simp only [Prod.mk.injEq] at eq
  obtain ⟨good, rfl⟩ := eq
  have mark' : scalar.TransitionState.mark_terminal_mode false { x with mechanism_transitions := trace } receipt.terminal
      = ok (.Ok (), x3) := by
    change scalar.TransitionState.mark_terminal _ _ = _ at mark
    simp [scalar.TransitionState.mark_terminal_mode, mark, uncurry]
  obtain ⟨⟨ps, rfl⟩, store1, ends⟩ := SourceTick.retired (x := { x with mechanism_transitions := trace }) store mark'
  exact ⟨good, trace, ps, rfl, store1, ends⟩

end DispatchProof.HostArm
