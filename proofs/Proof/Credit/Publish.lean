import Proof.Credit.Release
import Proof.Pfc.SwitchSuffix

/-! Publication of a credit return. The control message owns the first
child number of the service event: its payload is installed and its
remote arrival is issued before the ordinary completion and forward
arrival. With no return, the step is the ordinary suffix alone. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar CreditSpec
open EventProof (Children wire)

abbrev Insert (T : Type) := core.ops.function.FnMut T (PacketDescriptor × U64)
  (core.result.Result Unit ExecutionError)

variable {T : Type} {put : Insert T} {ctx : T}

theorem publish_none (e : Event) (op : pfc.egress.Suffix) (channels : Slice RemoteChannel)
    (nodes seq : U64) (children : Children) (status : core.result.Result Unit ExecutionError)
    (last : U64) (out : Children) (emit : op.emit e seq children = ok (status, last, out)) :
    credit.publish put e none op channels nodes seq ctx children = ok (status, last, ctx, out) := by
  simp only [credit.publish, emit, bind_ok, uncurry]

/-- The descriptor handed to the packet store. -/
def frame (id : PayloadId) (r : CreditReturnPlan) : PacketDescriptor :=
  ⟨id, r.flow, image.CREDIT_RETURN_FRAME_BYTES, false, .CreditReturn r.header⟩

/-- A return lane that is not in the image is refused before any
identity, store or child change. Lane admission excludes it. -/
theorem publish_unknown (e : Event) (r : CreditReturnPlan) (op : pfc.egress.Suffix)
    (channels : Slice RemoteChannel) (nodes seq : U64) (children : Children)
    (missing : channels.val[r.channel_index.val]? = none) :
    credit.publish put e (some r) op channels nodes seq ctx children =
      ok (.Err (.UnknownLink r.header.controlled_link), seq, ctx, children) := by
  simp only [credit.publish, lift, bind_ok, ge_iff_le, UScalar.le_equiv,
    U32.cast_Usize_val_eq, Slice.len_val, Slice.length, List.getElem?_eq_none_iff.mp missing,
    ↓reduceIte]

/-- The issued message is the specification's `message`: the node-strided
identity at the parent's cursor, carrying the plan's link and amount to
the lane target after the lane delay. The store receives that frame at
the parent's time. The ordinary suffix then continues at the next child
number. Overflow of the identity, cursor or clock words is excluded. -/
theorem publish_refines (e : Event) (r : CreditReturnPlan) (op : pfc.egress.Suffix)
    (channels : Slice RemoteChannel) (nodes seq : U64) (children : Children)
    (ch : RemoteChannel) (lane : channels.val[r.channel_index.val]? = some ch)
    (positive : 0 < ch.min_delay_ns.val)
    (fresh : seq.val + 1 < U64.max ∧ e.target.val + nodes.val * seq.val ≤ U64.max)
    (clock : e.key.time_ns.val + ch.min_delay_ns.val ≤ U64.max)
    (space : children.val.length < Usize.max)
    (stored : ∀ id : PayloadId, id.val = e.target.val + nodes.val * seq.val →
      ∃ ctx', put.call_mut ctx (frame id r, e.key.time_ns) = ok (.Ok (), ctx')) :
    let m := message e.target.val nodes.val seq.val r.flow.val r.header.controlled_link.val
      r.header.credits.val ch.target.val e.key.time_ns.val ch.min_delay_ns.val
    ∃ id ctx' next mid child, id.val = m.id ∧
      put.call_mut ctx (frame id r, e.key.time_ns) = ok (.Ok (), ctx') ∧
      next.val = seq.val + 1 ∧ mid.val = children.val ++ [child] ∧
      wire child false = ⟨⟨m.time, DaysExecutor.eventPhase .remoteArrival, e.target.val, seq.val⟩,
        m.target, .remoteArrival, m.id, false⟩ ∧
      ∀ status last out, op.emit e next mid = ok (status, last, out) →
        credit.publish put e (some r) op channels nodes seq ctx children =
          ok (status, last, ctx', out) := by
  intro m
  have index : r.channel_index.val < channels.val.length :=
    (List.getElem?_eq_some_iff.mp lane).choose
  have payload := EventProof.from_node_sequence_refines e.target nodes seq
  dsimp only at payload
  rw [ite_eq_left ⟨by omega, fresh.2⟩] at payload
  obtain ⟨id, ident, value⟩ := payload
  obtain ⟨ctx', write⟩ := stored id value
  obtain ⟨due, add, dueVal⟩ := plus clock
  have issued := PfcControl.Switch.issue_one e seq children
    ⟨ch.target, .RemoteArrival, id, due⟩ space (.inl (by simp only; omega))
  rw [ite_eq_right (by have := U64.max_eq; unfold PfcControl.maxWord; omega)] at issued
  obtain ⟨next, mid, child, emit, inc, append, row⟩ := issued
  refine ⟨id, ctx', next, mid, child, by simp [m, message, value, Nat.mul_comm, Nat.add_comm], write, inc, append, ?_, ?_⟩
  · rw [row]
    simp only [m, message, dueVal, EventProof.kind, value]
    ac_rfl
  · intro status last out suffix
    simp only [credit.publish, lift, bind_ok, ge_iff_le, UScalar.le_equiv,
      U32.cast_Usize_val_eq, Slice.len_val, Slice.length, Nat.not_le_of_lt index, ↓reduceIte,
      Slice.index_usize, Slice.getElem?_Usize_eq, lane, ident, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch]
    simp only [frame] at write
    simp only [write, bind_ok, uncurry, add, emit, suffix]

end CreditProof
