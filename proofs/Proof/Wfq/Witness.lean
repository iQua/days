import Proof.Wfq.Capture
import Proof.Wfq.Service
import Proof.Wfq.Observation
import Proof.Queue.WitnessRole

/-! Concrete premises for the unedited WFQ/PFC checkpoint. The CI
comparison ties the entire ordered capture to the role, and the
application below calls the extracted arrival and observation functions
using concrete queue, arithmetic and tag operations. -/
namespace WfqWitness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open WfqProof LeanGuard.Days.Semantics alloc.vec

def deque : pfc.host.Queue (List PayloadId) where
  head xs := ok xs.head?
  slices xs := if h : xs.length ≤ Usize.max then
    ok (Slice.from xs h, Slice.from [] (Nat.zero_le _)) else fail .panic
  pop xs := ok (xs.head?, xs.tail)
  remove xs i := ok (xs[i.val]?, xs.eraseIdx i.val)

private theorem model (xs : List PayloadId) (fits : xs.length ≤ Usize.max) :
    PfcControl.PortQueue.Deque deque id xs := by
  refine ⟨rfl, ⟨_, _, dite_eq_left fits, by simp⟩, fits, ?_, ⟨_, rfl, rfl⟩⟩
  intro i payload atI
  exact ⟨xs.eraseIdx i.val, by simp [deque, show xs[i.val]? = _ from atI], rfl⟩

private theorem before : Live id initialState waiting (some 199#u64) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> simp [initialState, Good]
  · rw [source_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change [54,217,235,72,253,90,199].Nodup
      decide
    · intro k
      change ((initialTags k).map rat).isSome = true ↔ k ∈ [54,217,235,72,253,90,199]
      unfold initialTags
      split_ifs <;> simp_all <;> omega
    · unfold WfqSpec.Ordered
      decide +kernel
  · intro k x h
    change initialTags k = some x at h
    unfold initialTags at h
    split_ifs at h <;> cases h <;> simp [Good]

def key : EventKey := ⟨17000#u64, 0#u16, 7#u64, 47#u64⟩

/-- In particular the retained arrival is fresh, its class has room
and this queue is fully represented, with a valid in-service tag. -/
structure Realized (c : Capture) : Prop where
  run : replay = some c
  live : Live id initialState waiting (some 199#u64)
  room : count initialState incoming < U64.max
  time : initialState.last_updated_ns.val ≤ key.time_ns.val
  fresh : initialTags incoming.id.val = none
  length : waiting.length ≤ Usize.max
  bypass : eligible 54 = false ∧ eligible 217 = true ∧
    (source.tags 54).getD 0 < (source.tags 217).getD 0

theorem applies : Realized captured :=
  ⟨replay_matches, before, by
    simp only [count, clock, initialState, classId, weights, Vec.from_val, U64.max_eq]
    decide +kernel, by decide, by decide,
    by change 6 ≤ Usize.max; scalar_tac, by decide +kernel⟩

def arrival : WfqSpec.Port :=
  {source with
    clock := ⟨30000,17000,[48000,128000/3],[3,5]⟩
    waiting := [54,217,235,72,253,271,90]
    tags := WfqSpec.put source.tags 271 (some (128000/3))}

theorem except_ok {α : Type} {r : Except String α} {x : α}
    (h : r.toOption = some x) : r = .ok x := by
  cases r <;> simp_all [Except.toOption]

set_option maxRecDepth 4096 in
private theorem arrival_ok :
    WfqSpec.enqueue source rate.val key.time_ns.val (packet incoming) =
      .ok (arrival, 40000, 128000/3) := by
  have clockEq : Wfq.enqueue 0 rate.val source.weights source.clock
      (packetClass (packet incoming) source.weights.length) (packet incoming).sizeBytes
      key.time_ns.val = .ok (arrival.clock, 40000, 128000/3) := by
    apply except_ok
    simp only [Wfq.enqueue, reference_advance, pairSort_eq]
    decide +kernel
  have rank : WfqSpec.rank source.tags source.waiting (128000/3) = 5 := by decide +kernel
  simp only [WfqSpec.enqueue, clockEq, Bind.bind, Except.bind, Pure.pure, Except.pure, rank]
  rfl

theorem enqueue_applies :
    ∃ out qs r, wfq.enqueue arithmetic entries deque QueueRole.Witness.listOps initialState waiting
        incoming key.time_ns rate 14#u64 = ok (.Ok (), out, qs) ∧
      port id out qs (some 199#u64) = arrival ∧ Live id out qs (some 199#u64) ∧
      out.packet_finish_times 199 = initialTags 199 ∧
      wfq.record arithmetic entries .Enqueue key 14#u64 0#usize rate out incoming 0#u8
        (Vec.new _) (Vec.new _) = ok (.Ok r) ∧
      Recorded r (observation key 14#u64 0#usize rate out incoming (.enqueue 0 40000 (128000/3))) := by
  obtain ⟨out, qs, start, finish, run, valid, step, tag⟩ :=
    enqueue_refines arithmetic_exact table_exact applies.live.valid key.time_ns rate 14#u64
      (some 199#u64) applies.time applies.room QueueRole.Witness.listLine (model waiting applies.length)
      (fun i mem => applies.live.present i (List.mem_append_left _ mem))
      applies.live.order.ordered applies.fresh
  obtain ⟨live, keep⟩ := applies.live.insert (p := incoming) valid applies.fresh step tag
  have spec := step
  simp only [id_eq] at spec
  rw [source_eq] at spec
  rw [arrival_ok, Except.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at spec
  obtain ⟨after, rfl, rfl⟩ := spec
  obtain ⟨r, call, record⟩ :=
    record_enqueue_refines arithmetic_exact table_exact valid tag key 14#u64 0#usize rate 0#u8
  exact ⟨out, qs, r, run, after.symm, live, keep 199#u64 (by simp), call, record⟩

end WfqWitness
