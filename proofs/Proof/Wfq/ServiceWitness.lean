import Proof.Wfq.Steps
import Proof.Wfq.Witness

/-! Continue the extracted enqueue at the real cut. Use its returned
state, including the in-service tag, for both departures. The choice
is independent of the payload on the ready request. -/
namespace WfqWitness

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open WfqProof LeanGuard.Days.Semantics alloc.vec

private def old : PacketDescriptor := ⟨199#u64,1#u64,1000#u64,false,.Data⟩
private def picked : PacketDescriptor := ⟨217#u64,1#u64,1000#u64,false,.Data⟩
private def first : Event := ⟨⟨17000#u64,1#u16,14#u64,46#u64⟩,14#u64,.TxComplete,old.id⟩
private def ready (id : PayloadId) : Event :=
  ⟨⟨17000#u64,2#u16,14#u64,48#u64⟩,14#u64,.TxReady,id⟩
private def last : Event := ⟨⟨18000#u64,1#u16,14#u64,49#u64⟩,14#u64,.TxComplete,picked.id⟩

private def classes (n : Nat) := (descriptor n).flow

private def released : WfqSpec.Port :=
  {arrival with
    serving := none
    tags := WfqSpec.put arrival.tags 199 none
    clock := ⟨30000,17000,[48000,128000/3],[3,4]⟩}

private def winner : WfqSpec.Port :=
  {released with serving := some 217, waiting := [54,235,72,253,271,90]}

private def done : WfqSpec.Port :=
  {winner with
    serving := none
    tags := WfqSpec.put winner.tags 217 none
    clock := ⟨32000,18000,[48000,128000/3],[3,3]⟩}

private theorem counted : Accounted classes arrival := by
  intro c
  match c with
  | 0 | 1 => decide +kernel
  | c + 2 =>
    simp [arrival, source, classes, descriptor, List.getD]

set_option maxRecDepth 4096 in
private theorem release_ok :
    WfqSpec.complete arrival rate.val first.key.time_ns.val (packet old) = .ok released := by
  have clockEq : Wfq.complete 0 rate.val arrival.weights arrival.clock
      (packetClass (packet old) arrival.weights.length) first.key.time_ns.val =
      .ok released.clock := by
    apply except_ok
    simp only [Wfq.complete, reference_advance, pairSort_eq]
    decide +kernel
  simp only [WfqSpec.complete, show arrival.serving = some (packet old).id from rfl,
    beq_self_eq_true, ite_true, clockEq, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

set_option maxRecDepth 4096 in
private theorem final_ok :
    WfqSpec.complete winner rate.val last.key.time_ns.val (packet picked) = .ok done := by
  have clockEq : Wfq.complete 0 rate.val winner.weights winner.clock
      (packetClass (packet picked) winner.weights.length) last.key.time_ns.val =
      .ok done.clock := by
    apply except_ok
    simp only [Wfq.complete, reference_advance, pairSort_eq]
    decide +kernel
  simp only [WfqSpec.complete, show winner.serving = some (packet picked).id from rfl,
    beq_self_eq_true, ite_true, clockEq, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

private theorem win :
    WfqSpec.winner released.tags (released.waiting.filter eligible) = some picked.id.val := by
  decide +kernel

private theorem choice : WfqSpec.select released eligible = winner := by
  rw [WfqSpec.select, win]
  rfl

def description (i : PayloadId) : PacketDescriptor × U8 :=
  if [54,72,90].contains i.val then (⟨i,0#u64,1000#u64,false,.Data⟩,3#u8)
  else (⟨i,1#u64,1000#u64,false,.Data⟩,0#u8)

private def read (i : PayloadId) : Result Description := ok (.Ok (description i))

private def paused : Vec U8 := Vec.from [3#u8] (by change 1 ≤ Usize.max; scalar_tac)

private theorem shows {s : State Entries} {ids : List PayloadId}
    (live : Live id s ids (some picked.id)) (i : PayloadId) (h : i ∈ ids) :
    ShowsPacket id s.packet_finish_times descriptor priority (BuiltinFn _ _) read i := by
  obtain ⟨p,c,hp⟩ : ∃ p c, description i = (p,c) := ⟨_, _, rfl⟩
  refine ⟨p,c,by simp [BuiltinFn, read, hp], ?_, ?_, ?_,
    live.present i (List.mem_append_left _ h)⟩ <;>
    unfold description at hp <;> split at hp <;> rename_i eq <;>
    cases hp <;> simp only [packet, priority, descriptor, eq] <;> simp

private def ListsWinner (s : State Entries) (ids : List PayloadId) (e : Event) : Prop :=
  ∃ (left right : Slice PayloadId), ∃ v r, left.val ++ right.val = ids ∧
    wfq.listing arithmetic entries (BuiltinFn _ _) s.packet_finish_times e.target
      (some (picked, 0#u8)) (left, right) read = ok (.Ok v) ∧
    wfq.record arithmetic entries .Select e.key e.target 0#usize rate s picked 0#u8 v paused =
      ok (.Ok r) ∧
    Recorded r (observation e.key e.target 0#usize rate s picked
      (.select (104000/3) (WfqSpec.listing winner.tags descriptor priority
        (217 :: winner.waiting)) [3]))

private theorem listing_ok {s : State Entries} {ids : List PayloadId}
    (live : Live id s ids (some picked.id)) (after : port id s ids (some picked.id) = winner)
    (e : Event) : ListsWinner s ids e := by
  have names : ids.map UScalar.val = winner.waiting := congrArg WfqSpec.Port.waiting after
  have same : tags id s.packet_finish_times = winner.tags := congrArg WfqSpec.Port.tags after
  have n := congrArg List.length names
  rw [List.length_map] at n
  change ids.length = 6 at n
  have fits : 1 + ids.length ≤ Usize.max := by rw [n]; scalar_tac
  let left := Slice.from ids (by omega)
  let right := Slice.from ([] : List PayloadId) (Nat.zero_le _)
  have order : left.val ++ right.val = ids := by simp [left, right]
  obtain ⟨v, r, run, call, observed⟩ := recorded_choice (p := picked) arithmetic_exact
    table_exact left right 0#u8 (by rw [order]; exact live) (descriptor := descriptor)
    (priority := priority) rfl rfl (by rw [order]; exact shows live)
    (by rw [order]; exact fits) e rate 0#usize paused
  refine ⟨left, right, v, r, order, run, call, ?_⟩
  have tag : (winner.tags picked.id.val).getD 0 = 104000/3 := by decide +kernel
  simp only [rows, order, List.map_cons, names, same, tag, paused, Vec.from_val, List.map_nil] at observed
  exact observed

/-- All three following steps use the state and queue returned by the
preceding step. The winner and bypassed payload both come from the cut. -/
def Continued (wake : PayloadId) : Prop :=
  ∃ a b d q u r t,
    wfq.enqueue arithmetic entries deque QueueRole.Witness.listOps initialState waiting
      incoming key.time_ns rate 14#u64 = ok (.Ok (), a, q) ∧
    wfq.record arithmetic entries .Enqueue key 14#u64 0#usize rate a incoming 0#u8
      (Vec.new _) (Vec.new _) = ok (.Ok u) ∧
    Recorded u (observation key 14#u64 0#usize rate a incoming (.enqueue 0 40000 (128000/3))) ∧
    Retired arithmetic entries id a b q old first rate ∧
    wfq.record arithmetic entries .Complete first.key first.target 0#usize rate b old 0#u8
      (Vec.new _) (Vec.new _) = ok (.Ok r) ∧
    Recorded r (observation first.key first.target 0#usize rate b old .complete) ∧
    wfq.selected entries b.packet_finish_times picked.id 14#u64 = ok (.Ok ()) ∧
    WfqSpec.select (port id b q none) eligible = port id b (q.eraseIdx 1) (some picked.id) ∧
    ListsWinner b (q.eraseIdx 1) (ready wake) ∧
    Retired arithmetic entries id b d (q.eraseIdx 1) picked last rate ∧
    wfq.record arithmetic entries .Complete last.key last.target 0#usize rate d picked 0#u8
      (Vec.new _) (Vec.new _) = ok (.Ok t) ∧
    Recorded t (observation last.key last.target 0#usize rate d picked .complete) ∧
    port id d (q.eraseIdx 1) none = done

set_option maxHeartbeats 1000000 in
theorem service_applies (wake : PayloadId) : Continued wake := by
  obtain ⟨a, q, u, call, qa, live, _, row0, rec0⟩ := enqueue_applies
  change port id a q (some old.id) = arrival at qa
  have names : weights a = arrival.weights := congrArg WfqSpec.Port.weights qa
  have clk : clock a = arrival.clock := congrArg WfqSpec.Port.clock qa
  have same : classes old.id.val = classId a old := by rw [classId, names]; rfl
  have time : a.last_updated_ns.val ≤ first.key.time_ns.val := by
    change (clock a).lastUpdatedNs ≤ _
    rw [clk]; decide
  obtain ⟨b, r, retire1, counts, _, row1, rec1⟩ := completed (p := old) arithmetic_exact table_exact
    live (by rw [qa]; exact counted) same first rate 0#usize rfl time
  have qb := retire1.2.1
  rw [qa, release_ok, Except.ok.injEq] at qb
  have before : port id b q none = released := qb.symm
  have next := retire1.2.2.1
  have order : q.map UScalar.val = released.waiting := congrArg WfqSpec.Port.waiting before
  have won : wins id b q eligible = some picked.id.val := by
    unfold wins
    rw [order, show tags id b.packet_finish_times = released.tags from congrArg WfqSpec.Port.tags before]
    exact win
  have atOne : (q.map UScalar.val)[1]? = some picked.id.val := by rw [order]; rfl
  obtain ⟨choose, active, present⟩ := next.pick won atOne rfl
  have listed : port id b (q.eraseIdx 1) (some picked.id) = winner := by
    rw [← choose, before, choice]
  have kept := counts.select next.order rfl eligible
  rw [choose] at kept
  have classNames : weights b = released.weights := congrArg WfqSpec.Port.weights before
  have time' : b.last_updated_ns.val ≤ last.key.time_ns.val := by
    change (clock b).lastUpdatedNs ≤ _
    rw [show clock b = released.clock from congrArg WfqSpec.Port.clock before]; decide
  have cls : classes picked.id.val = classId b picked := by rw [classId, classNames]; rfl
  obtain ⟨d, t, retire2, _, _, row2, rec2⟩ := completed (p := picked) arithmetic_exact table_exact
    active kept cls last rate 0#usize rfl time'
  have post := retire2.2.1
  rw [listed, final_ok, Except.ok.injEq] at post
  exact ⟨a, b, d, q, u, r, t, call, row0, rec0, retire1, row1, rec1,
    selected_refines table_exact present 14#u64, choose, listing_ok active listed (ready wake),
    retire2, row2, rec2, post.symm⟩

end WfqWitness
