import Proof.Dispatch.AdaptiveSlot
import Proof.Dispatch.SwitchLeave

/-! # The three summands read at a candidate queue

Inverting a successful read also supplies both no-overflow bounds.
There is no size hypothesis on a port that the switch did not read. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion SwitchArm

def high (q : image.SwitchQueueState) : U64 :=
  ((trimOf q.pfc).map (·.high_bytes)).getD 0#u64

def Sent (x : State) (l : event.LinkId) (q : image.SwitchQueueState) (n : U64) : Prop :=
  match q.in_service with
  | none => n = 0#u64
  | some id => scalar.adaptive.TransitionState.sent_bytes x (some l) id = ok (.Ok n)

def Reading (x : State) (slot : Usize) (l : event.LinkId) (n : U64) : Prop :=
  ∃ (s : image.SwitchState) (j : Usize) (q : image.SwitchQueueState)
      (row : alloc.vec.Vec U64) (cached wire : U64),
    x.switch_states.val[slot.val]? = some s ∧ s.queues.val[j.val]? = some q ∧ q.egress_link = some l ∧
    x.switch_queue_bytes.val[slot.val]? = some row ∧ row.val[j.val]? = some cached ∧
    Sent x l q wire ∧ n.val = cached.val + (high q).val + wire.val

variable {x : State} {l : event.LinkId} {q : image.SwitchQueueState} {slot j : Usize} {n : U64}

private theorem add {a b c : U64} (run : a + b = ok c) : c.val = a.val + b.val := by
  have value := UScalar.add_equiv a b
  rw [run] at value
  exact value.2.1

private def total (x : State) (slot j : Usize) (top wire : U64) :
    Result (core.result.Result U64 scalar.ExecutionError) := do
  let row ← Slice.index_usize x.switch_queue_bytes slot
  let cached ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) row j
  let both ← cached + top
  let n ← both + wire
  ok (.Ok n)

private theorem summed {s : image.SwitchState} {wire : U64}
    (atSlot : x.switch_states.val[slot.val]? = some s) (atPort : s.queues.val[j.val]? = some q)
    (link : q.egress_link = some l) (busy : Sent x l q wire)
    (run : total x slot j (high q) wire = ok (.Ok n)) : Reading x slot l n := by
  unfold total at run
  obtain ⟨row, read, run⟩ := bound run
  obtain ⟨cached, bytes, run⟩ := bound run
  obtain ⟨sum, plus, run⟩ := bound run
  obtain ⟨n', whole, run⟩ := bound run
  cases same run
  exact ⟨s, j, q, row, cached, wire, atSlot, atPort, link, Start.slice_at read, Start.vec_at bytes,
    busy, by rw [add whole, add plus]⟩

theorem reading {a : Arrival} {m : U32} (link : adaptive.uplink a.plan.fabric a.node.state_slot m = ok (some l))
    (run : a.measure m = ok (.Ok n)) : Reading a.x a.slot l n := by
  simp only [Arrival.measure, scalar.adaptive.TransitionState.uplink_load, link, bind_ok] at run
  obtain ⟨s, read, run⟩ := bound run
  obtain ⟨j, lookup, run⟩ := bound run
  split at run
  · cases same run
  rename_i inside
  obtain ⟨q, queue, run⟩ := bound run
  have found := Start.vec_at queue
  obtain ⟨q', at', feeds⟩ := addressed lookup (Nat.lt_of_not_ge inside)
  cases Option.some.inj (at'.symm.trans found)
  have done := fun {wire} => summed (n := n) (wire := wire) (Start.vec_at read) at' feeds
  rw [SwitchReady.trim_read, bind_ok] at run
  cases busy : q.in_service with
  | none =>
    apply done (wire := 0#u64) (by simp [Sent, busy])
    cases top : trimOf q.pfc <;> simp only [top, busy] at run <;> simp only [high, top] <;> exact run
  | some id =>
    cases top : trimOf q.pfc <;> simp only [top, busy] at run
    all_goals
      obtain ⟨r, sent, run⟩ := bound run
      cases r with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok wire =>
        apply done (wire := wire) (by simp [Sent, busy, sent])
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        simp only [high, top]
        exact run

end DispatchProof.AdaptiveArm
