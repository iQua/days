import Proof.Rendezvous.Append

/-! A successor of a named collective refers to the old message. Its local
completion becomes the sender window. The delivery becomes either a receiver
window or a local copy. Bytes are replaced only on the receiving side. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open RustEndpoints.scenario.compile
open RustEndpoints.scenario.compile.rendezvous (Wait)
open RustEndpoints.scenario.compile.rendezvous_join (Exit)
open CollectiveProof (PKeys Stamp keysOf)

def Routed (w : Wait) : Prop := ∀ i, Atom.message i ∉ atomsOf w

private theorem chunks_routed (t : RTask) (k f e : U32) : Routed (.Chunks t k f e) := by
  simp [Routed, atomsOf]

theorem widen (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U128_numBits_eq]
  have := x.hBounds
  simp only [UScalarTy.U64_numBits_eq] at this
  exact Nat.mod_eq_of_lt (by omega)

/-- An empty row slice suffices at an exit. No routed wait reads a discarded row. -/
theorem append_routed (stamp : Stamp) (pos : Positions) (keys : PKeys) (w : Wait)
    (routed : Routed w) (room : (keysOf keys).length + (atomsOf w).length < Usize.max) :
    ∃ out, rendezvous_join.Stamp.append stamp keys (Array.to_slice (Std.Array.empty FlowInput)) w =
        ok out ∧ keysOf out = keysOf keys ++ (atomsOf w).map (address stamp pos) :=
  append_spec stamp pos keys _ w (fun i h => False.elim (routed i h)) room

/-- The exact append destination, key order, untouched keys and byte balance
of a single replacement, before the final narrowing to the image field. -/
theorem receive_spec (x : Exit) (pos : Positions) (own incoming : PKeys) (bytes : U128)
    (routed : Routed x.delivery) (side : x.consumes = aside x.delivery)
    (room : (keysOf (if x.consumes then own else incoming)).length +
      (atomsOf x.delivery).length < Usize.max)
    (old : x.old_bytes.val ≤ bytes.val)
    (fits : bytes.val - x.old_bytes.val + x.new_bytes.val ≤ U128.max) :
    ∃ total l r, x.receive own incoming bytes = ok (total, l, r) ∧
      keysOf l = keysOf own ++ (ownPart x.delivery).map (address x.stamp pos) ∧
      keysOf r = keysOf incoming ++ (incomingPart x.delivery).map (address x.stamp pos) ∧
      total.val = bytes.val - x.old_bytes.val + x.new_bytes.val := by
  obtain ⟨rest, sub, rv, -⟩ := success (U128.sub_spec (x := bytes)
    (y := UScalar.cast .U128 x.old_bytes) (by rw [widen]; exact old))
  rw [widen] at rv
  obtain ⟨total, add, tv⟩ := success (U128.add_spec (x := rest)
    (y := UScalar.cast .U128 x.new_bytes) (by rw [rv, widen]; exact fits))
  rw [rv, widen] at tv
  obtain ⟨out, append, result⟩ := append_routed x.stamp pos _ x.delivery routed room
  cases useCopy : x.consumes with
  | true =>
    simp only [useCopy, ite_true] at append result
    refine ⟨total, out, incoming, ?_, ?_, ?_, tv⟩
    · simp only [Exit.receive, useCopy, ite_true, bind_ok, uncurry_apply_pair, lift,
        append, sub, add]
    · simpa [ownPart, ← side, useCopy] using result
    · simp [incomingPart, ← side, useCopy]
  | false =>
    simp only [useCopy, Bool.false_eq_true, ite_false] at append result
    refine ⟨total, own, out, ?_, ?_, ?_, tv⟩
    · simp only [Exit.receive, useCopy, Bool.false_eq_true, ite_false, bind_ok,
        uncurry_apply_pair, lift, append, sub, add]
    · simp [ownPart, ← side, useCopy]
    · simpa [incomingPart, ← side, useCopy] using result

/-- The fields saved for a routed row. The three calls below are the ones
used to construct the exit, including the new byte sum. -/
structure ExitIs (c : Config) (D : Exchange) (i : Nat) (x : Exit) : Prop where
  ack : Routed x.completion
  receipt : Routed x.delivery
  consumes : x.consumes = aside x.delivery
  completion : atomsOf x.completion = D.ackedOwn c i
  own : ownPart x.delivery = D.deliveredOwn c i
  incoming : incomingPart x.delivery = D.deliveredIncoming c i
  before : x.old_bytes.val = (D.stages[i]?.map (·.bytes)).getD 0
  after : x.new_bytes.val = ((D.deliveredIncoming c i).map (D.weight c)).sum

/-- For a routed message the waits returned by the plan are windows on its
connection. Consumption moves delivery to a local timer with zero wire bytes. -/
private theorem exit_waits (c : RConfig) (hv : (configOf c).valid = true) (D : Exchange)
    (p : RPlan) (hp : Planned (configOf c) D p) (i : U32) (lt : i.val < D.stages.length)
    (k m : Nat) (place : D.place i.val = some (k,m))
    (positive : 0 < first (configOf c) (D.sizes k) (m + 1))
    (a w : Wait) (ack : rendezvous.completion c p i = ok a)
    (receipt : rendezvous.delivery c p i = ok w) :
    Routed a ∧ Routed w ∧ Proper w ∧ (c.consume_ns != 0#u64) = aside w ∧
      load (configOf c) D [w] = ((incomingPart w).map (D.weight (configOf c))).sum := by
  obtain ⟨o, ho, ov⟩ := place_get hp i lt
  rw [place, Option.map_some, Option.map_eq_some_iff] at ov
  obtain ⟨q, rfl, qv⟩ := ov
  simp only [Prod.mk.injEq] at qv
  have epos : 0 < q.end.val := by rw [qv.2]; exact positive
  obtain ⟨u, hu, -, ⟨f, fu, flt⟩, -⟩ :=
    through_refines (configOf c) .Data q.connection c.slots q.end
  simp only [rendezvous.completion, lift, bind_ok, alloc.vec.Vec.index_slice_index,
    ho, hu, ok.injEq] at ack
  subst a
  refine ⟨by rw [fu]; exact chunks_routed _ _ _ _, ?_⟩
  simp only [rendezvous.delivery, lift, bind_ok, alloc.vec.Vec.index_slice_index, ho,
    rendezvous.consumed] at receipt
  by_cases z : c.consume_ns = 0#u64
  · simp only [z, ite_true, hu, ok.injEq] at receipt
    subst w
    rw [fu]
    refine ⟨chunks_routed _ _ _ _, flt epos (slots_range hv).1, by simp [aside, z], ?_⟩
    simp [load, incomingPart, aside]
  · obtain ⟨v, hv', -, ⟨j, jv, jlt⟩, -⟩ :=
      through_refines (configOf c) .Copy q.connection 1#u32 q.end
    simp only [z, ite_false, hv', ok.injEq] at receipt
    subst w
    rw [jv]
    refine ⟨chunks_routed _ _ _ _, jlt epos (by simp), by simp [aside, z], ?_⟩
    simp [load, incomingPart, aside, atomsOf, Function.comp_def, Exchange.weight, taskOf,
      RendezvousSpec.Task.bytes]

def oneWait (w : Wait) : Slice Wait := Slice.from [w] (by scalar_tac)

/-- Make an exit from a planned message. The byte count belongs to the
replacement window, even if the window spans multiple messages. -/
theorem exit_spec (c : RConfig) (hv : (configOf c).valid = true) (D : Exchange)
    (p : RPlan) (hp : Planned (configOf c) D p) (ms : Slice RMessage) (hm : Describes D ms.val)
    (i : U32) (lt : i.val < D.stages.length)
    (k m : Nat) (place : D.place i.val = some (k,m))
    (positive : 0 < first (configOf c) (D.sizes k) (m + 1))
    (stamp : Stamp) (bytes : U64) (old : bytes.val = D.stages[i.val].bytes) :
    ∃ result, rendezvous_join.Stamp.exit stamp c p ms i bytes = ok result ∧
      match result with
      | .Ok x => x.stamp = stamp ∧ x.consumes = (c.consume_ns != 0#u64) ∧
          ExitIs (configOf c) D i.val x
      | .Err .Bytes => 2 ^ 64 ≤
          ((D.deliveredIncoming (configOf c) i.val).map (D.weight (configOf c))).sum
      | .Err _ => False := by
  obtain ⟨a, ack, -, aa⟩ := completion_refines c D p hp i lt
  obtain ⟨w, receipt, -, wo, wi⟩ := delivery_refines c D p hp i lt
  obtain ⟨ar, wr, proper, side, weight⟩ := exit_waits c hv D p hp i lt k m place positive
    a w ack receipt
  rw [wi] at weight
  have known : ∀ b ∈ atomsOf w, D.Known (configOf c) b := by
    obtain ⟨l, r⟩ := delivered_known (configOf c) D i.val lt
    rw [← wo] at l
    rw [← wi] at r
    cases h : aside w with
    | true => simpa [ownPart, h] using l
    | false => simpa [incomingPart, h] using r
  obtain ⟨sum, call, result⟩ := inbound_bytes_refines c D p hp ms hm (oneWait w)
    (by simpa [oneWait] using proper) (by simpa [oneWait] using known)
  have singleton : Array.to_slice (Array.make 1#usize [w]) = oneWait w := by
    apply Slice.ext
    simp [oneWait, Array.val_to_slice]
  simp only [rendezvous_join.Stamp.exit, receipt, ack, lift, bind_ok, singleton, call]
  simp only [oneWait, Slice.from_val] at result
  rw [weight] at result
  cases sum with
  | Ok v =>
    simp only [branch_ok, bind_ok]
    refine ⟨_, rfl, rfl, rfl, ar, wr, side, aa, wo, wi, ?_, result⟩
    simpa [List.getElem?_eq_getElem lt] using old
  | Err e =>
    refine ⟨.Err e, by simp only [branch_err, bind_ok, residual], ?_⟩
    cases e <;> exact result

/-- Apply either replacement in a later collective or compute stage. The
completion is appended locally. A receipt updates both lists and the sum. -/
theorem rewrite_spec (c : Config) (D : Exchange) (i : Nat) (x : Exit) (valid : ExitIs c D i x)
    (pos : Positions) (key : StageKey) (own incoming : PKeys) (bytes : U128)
    (ackRoom : (keysOf own).length + (D.ackedOwn c i).length < Usize.max)
    (room : (keysOf (if x.consumes then own else incoming)).length +
      (atomsOf x.delivery).length < Usize.max)
    (old : x.old_bytes.val ≤ bytes.val)
    (fits : bytes.val - x.old_bytes.val + x.new_bytes.val ≤ U128.max) :
    (∃ out, rendezvous_join.send own key (some x) = ok out ∧
      keysOf out = keysOf own ++ (D.ackedOwn c i).map (address x.stamp pos)) ∧
    (∃ total l r, rendezvous_join.receive own incoming bytes key (some x) = ok (total, l, r) ∧
      keysOf l = keysOf own ++ (D.deliveredOwn c i).map (address x.stamp pos) ∧
      keysOf r = keysOf incoming ++ (D.deliveredIncoming c i).map (address x.stamp pos) ∧
      total.val = bytes.val - (D.stages[i]?.map (·.bytes)).getD 0 +
        ((D.deliveredIncoming c i).map (D.weight c)).sum) := by
  constructor
  · rw [← valid.completion]
    simp only [rendezvous_join.send, lift, bind_ok]
    exact append_routed x.stamp pos own x.completion valid.ack (by rw [valid.completion]; exact ackRoom)
  · rw [← valid.before, ← valid.after, ← valid.own, ← valid.incoming]
    exact receive_spec x pos own incoming bytes valid.receipt valid.consumes room old fits

end RendezvousProof
