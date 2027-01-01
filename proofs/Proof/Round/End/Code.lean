import Proof.Round.End.Loops
import Proof.Round.End.Equal
import Proof.Dispatch.Resumed
import Proof.Dispatch.Recording
import Proof.Dispatch.Owners
import Proof.Local.Part

/-! # What `gather` does

The functions that `gather_lp` calls, one after the other: each theorem says what a call that returns `Ok` adds to `GatheredLps`. Nothing here speaks of a serial engine. -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchProof LocalProof
open DispatchProof.Start (bound same next slice_at carried)
open DispatchProof.Completion (ledger)
open DispatchProof.Resumed (segments)
open StoreProof (StoreInv storeMap payloadOf)
open QueueRecord (totalsOf)

variable {H M : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M}

/-! ## The packets in use -/

theorem refer_adds {s : Slice event.PayloadId} {r r' : PacketSet} (run : cpu.end.refer s r = ok r') : Refers s.val r r' := by
  have := over_slice (s := s) (loop := cpu.end.refer_loop s) (f := fun q r => do let p ← alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd r q; ok p.2)
    (fun x i => by rw [cpu.end.refer_loop.eq_1]; simp only [Aeneas.Std.bind_assoc, bind_ok]; rfl) _ (i := 0#usize) rfl run
  have := this.refers (ids := fun q => [q]) fun q r r' one => by
    obtain ⟨⟨b, r''⟩, put, one⟩ := bound one
    cases same one
    exact inserted put
  simpa using this

theorem refer_events_adds {s : Slice event.Event} {r r' : PacketSet} (run : cpu.end.refer_events s r = ok r') : Refers (s.val.map (·.payload)) r r' := by
  have := over_slice (s := s) (loop := cpu.end.refer_events_loop s) (f := fun (e : event.Event) r => do
      let p ← alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd r e.payload; ok p.2)
    (fun x i => by rw [cpu.end.refer_events_loop.eq_1]; simp only [Aeneas.Std.bind_assoc, bind_ok]; rfl) _ (i := 0#usize) rfl run
  have := this.refers (ids := fun e => [e.payload]) fun q r r' one => by
    obtain ⟨⟨b, r''⟩, put, one⟩ := bound one
    cases same one
    exact inserted put
  simpa [← List.map_eq_flatMap] using this

/-- The packets that wait in a queue and the one in service. -/
def port (queue : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) (serves : Option event.PayloadId) : List event.PayloadId := queue.contents ++ serves.toList

theorem refer_port_adds {queue : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {s : Slice event.PayloadId × Slice event.PayloadId}
    (cut : alloc.collections.vec_deque.VecDeque.as_slices queue = ok s) {serves : Option event.PayloadId} {r r' : PacketSet}
    (run : cpu.end.refer_port s serves r = ok r') : Refers (port queue serves) r r' := by
  unfold alloc.collections.vec_deque.VecDeque.as_slices at cut
  split at cut
  swap
  · simp at cut
  cases same cut
  unfold cpu.end.refer_port at run
  obtain ⟨r₁, one, run⟩ := bound run
  obtain ⟨r₂, two, run⟩ := bound run
  have both := (refer_adds one).trans (refer_adds two)
  simp only [Slice.from_val, List.take_append_drop] at both
  cases serves with
  | none => cases same run; simpa [port] using both
  | some q =>
    obtain ⟨⟨b, r₃⟩, put, run⟩ := bound run
    cases same run
    exact both.trans (inserted put)

/-- The packets at the ports of an LP, also those in the high FIFO of a port that trims. -/
def ports : scalar.LocalNodeState → List event.PayloadId
  | .Host h => port h.queue h.in_service
  | .Switch w => w.queues.val.flatMap fun u => port u.queue u.in_service ++ Completion.high u.pfc

theorem refer_high_adds {u : image.SwitchQueueState} {r r' : PacketSet} (run : cpu.end.refer_high u r = ok r') : Refers (Completion.high u.pfc) r r' := by
  unfold cpu.end.refer_high at run
  obtain ⟨o, control, run⟩ := bound run
  rw [Owners.high_read control]
  cases o with
  | none => cases same run; exact fun q => by simp
  | some trim =>
    obtain ⟨⟨s, s'⟩, cut, run⟩ := bound run
    have run : cpu.end.refer_port (s, s') none r = ok r' := run
    simpa [port] using refer_port_adds cut run

theorem refer_ports_adds {s : Slice image.SwitchQueueState} {r r' : PacketSet} (run : cpu.end.refer_ports s r = ok r') :
    Refers (s.val.flatMap fun u => port u.queue u.in_service ++ Completion.high u.pfc) r r' := by
  have := over_slice (s := s) (loop := cpu.end.refer_ports_loop s) (f := fun (u : image.SwitchQueueState) r => do
      let s ← alloc.collections.vec_deque.VecDeque.as_slices u.queue; let r ← cpu.end.refer_port s u.in_service r; cpu.end.refer_high u r)
    (fun x i => by rw [cpu.end.refer_ports_loop.eq_1]; simp only [Aeneas.Std.bind_assoc]; rfl) _ (i := 0#usize) rfl run
  have := this.refers (ids := fun u => port u.queue u.in_service ++ Completion.high u.pfc) fun u r r' one => by
    obtain ⟨s, cut, one⟩ := bound one
    obtain ⟨r₁, first, one⟩ := bound one
    exact (refer_port_adds cut first).trans (refer_high_adds one)
  simpa using this

/-! ## The packets -/

theorem install_residents_adds {ps : Slice image.PacketDescriptor} {used : PacketSet} {x y : alloc.vec.Vec image.PacketDescriptor}
    (run : cpu.end.install_residents ps used x = ok y) : y.val = x.val ++ ps.val.filter fun d => d.id ∈ used.entries := by
  have := over_slice (s := ps) (loop := fun x i => cpu.end.install_residents_loop ps used x i) (f := fun d x => cpu.end.install_resident d used x) (fun x i => cpu.end.install_residents_loop.eq_1 ..) _ (i := 0#usize) rfl run
  rw [this.pushes (out := fun d => if d.id ∈ used.entries then [d] else []) fun d _ x y one => ?_]
  · congr 1
    simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
    induction ps.val with
    | nil => rfl
    | cons d l ih => rw [List.flatMap_cons, ih, List.filter_cons]; by_cases h : d.id ∈ used.entries <;> simp [h]
  · unfold cpu.end.install_resident at one
    obtain ⟨b, has, one⟩ := bound one
    have has := contained has
    cases b with
    | true => rw [ite_eq_left rfl] at one; rw [ite_eq_left (has.mp rfl)]; exact pushed one
    | false => simp only [Bool.false_eq_true, false_iff, ite_false] at has one; cases same one; simp [has]

theorem install_flows_adds {table : TcpLedger.Table} {x y : alloc.vec.Vec image.PacketDescriptor} (run : cpu.end.install_flows table x = ok y) :
    y.val = x.val ++ segments table.entries := by
  have := over_map (ord := event.FlowId.Insts.CoreCmpOrd) (loop := cpu.end.install_flows_loop) (f := cpu.end.install_segments) (fun m x => by rw [cpu.end.install_flows_loop.eq_1]; congr 1; funext ⟨o, m'⟩; cases o <;> rfl) _ rfl run
  rw [this.pushes (out := fun sent => sent.entries.reverse.map (·.2)) fun sent _ x y one => ?_, segments, List.flatMap_map]
  have := over_map (ord := core.cmp.OrdU64) (loop := cpu.end.install_segments_loop) (f := fun p x => alloc.vec.Vec.push x p) (fun m x => by rw [cpu.end.install_segments_loop.eq_1]; congr 1; funext ⟨o, m'⟩; cases o <;> rfl) _ rfl one
  rw [this.pushes (out := fun p => [p]) fun p _ x y one => pushed one, List.flatMap_singleton']

/-- What `finish_local` returns of the packet table. -/
theorem listed_packets {t : packet_store.PacketStore scalar.ResidentPacket} (inv : StoreInv payloadOf t) {v : alloc.vec.Vec scalar.ResidentPacket}
    (list : packet_store.PacketStore.into_sorted_with scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy
      scalar.TransitionState.finish_local.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket t () = ok v) :
    ∀ k r, storeMap payloadOf t k = some r ↔ r ∈ v.val ∧ (payloadOf r).val = k := by
  unfold packet_store.PacketStore.into_sorted_with at list
  cases t with
  | Small l =>
    simp only [bind_ok] at list
    obtain rfl : (l : alloc.vec.Vec _) = v := same list
    exact fun k r => StoreProof.lookup_eq_some inv.1
  | Large s =>
    obtain ⟨w, run', spec⟩ := StoreProof.slab_packets scalar.ResidentPacket.Insts.CoreMarkerCopy inv
    simp only [run', bind_ok] at list
    obtain rfl : w = v := same list
    exact spec.2

theorem descriptors_are {s : Slice scalar.ResidentPacket} {v : alloc.vec.Vec image.PacketDescriptor} (run : scalar.descriptors s = ok v) : v.val = s.val.map (·.descriptor) := by
  have := over_slice (s := s) (loop := fun x i => scalar.descriptors_loop s x i) (f := fun r x => alloc.vec.Vec.push x r.descriptor) (fun x i => scalar.descriptors_loop.eq_1 ..) _ (i := 0#usize) rfl run
  rw [this.pushes (out := fun r => [r.descriptor]) fun p _ x y one => pushed one]
  simp [alloc.vec.Vec.with_capacity, ← List.map_eq_flatMap]

/-! ## The totals -/

theorem summed {a b c : U128} (run : U128.checked_add a b = some c) : c.val = a.val + b.val := by
  have := U128.checked_add_bv_spec a b
  rw [run] at this
  exact this.2.1

/-- What a run counts, as numbers. -/
abbrev counts (s : scalar.RunSummary) : DaysExecutor.RunSummary := Trace.summary (totalsOf s)

theorem summary_adds {t l t' : scalar.RunSummary} {n : event.NodeId} (run : cpu.end.add_summary_checked t l n = ok (.Ok (), t')) : counts t' = (counts t).add (counts l) := by
  unfold cpu.end.add_summary_checked at run
  iterate 12
    obtain ⟨o, add, run⟩ := bound run
    have add := same add
    rcases o with _ | v
    · simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    replace add := summed add
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases same run
  simp_all [counts, totalsOf, Trace.summary, QueueRecord.pair, DaysExecutor.RunSummary.add]

/-! ## The recorded packets -/

private theorem placed {k : event.PayloadId} {v : image.PacketDescriptor} : ∀ {es out : List (event.PayloadId × image.PacketDescriptor)},
    Entries.place event.PayloadId.Insts.CoreCmpOrd.cmp k v es = ok out → ∃ a b, es = a ++ b ∧ out = a ++ (k, v) :: b
  | [], out, run => by cases same run; exact ⟨[], [], rfl, rfl⟩
  | (t, w) :: es, out, run => by
    unfold Entries.place at run
    rw [DispatchProof.Library.compared] at run
    obtain ⟨o, eq, run⟩ := bound run
    cases o with
    | lt => cases same run; exact ⟨[], _, rfl, rfl⟩
    | _ =>
      obtain ⟨tail, go, run⟩ := bound run
      cases same run
      obtain ⟨a, b, rfl, rfl⟩ := placed go
      exact ⟨(t, w) :: a, b, rfl, rfl⟩

open DispatchProof.Completion (retainedIn)

/-- An insertion returns the old packet with this id and stores the new one. -/
theorem retained_put {m m' : alloc.collections.btree.map.BTreeMap event.PayloadId image.PacketDescriptor alloc.alloc.Global} {k : event.PayloadId} {v : image.PacketDescriptor}
    {o : Option image.PacketDescriptor}
    (run : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd m k v = ok (o, m')) :
    o = retainedIn m k ∧ ∀ i, retainedIn m' i = if i = k then some v else retainedIn m i := by
  unfold alloc.collections.btree.map.BTreeMap.insert Entries.insert at run
  obtain ⟨⟨o', es⟩, go, run⟩ := bound run
  cases same run
  unfold retainedIn
  have other {i : event.PayloadId} (ne : ¬i = k) : ¬k.val = i.val := fun eq => ne (UScalar.eq_of_val_eq eq.symm)
  rcases DispatchProof.Library.split k m.entries with ⟨none', absent⟩ | ⟨before, t, w, after, some', is, eq, first⟩
  · rw [none'] at go
    simp only [bind_ok] at go
    obtain ⟨out, place, go⟩ := bound go
    cases same go
    obtain ⟨a, b, is, rfl⟩ := placed place
    rw [is] at absent ⊢
    have gone : ∀ e ∈ a, ¬(decide (e.1.val = k.val) = true) := fun e mem => by simpa using absent e (List.mem_append_left _ mem)
    refine ⟨by rw [List.find?_eq_none.mpr fun e mem => by simpa using absent e mem]; rfl, fun i => ?_⟩
    split
    · next eq => subst eq; rw [List.find?_append, List.find?_eq_none.mpr gone]; simp
    · next ne => rw [List.find?_append, List.find?_append, List.find?_cons_of_neg (by simpa using other ne)]
  · rw [some'] at go
    simp only [bind_ok] at go
    cases same go
    obtain rfl : t = k := UScalar.eq_of_val_eq eq
    rw [is]
    have gone : ∀ e ∈ before, ¬(decide (e.1.val = t.val) = true) := fun e mem => by simpa using first e mem
    refine ⟨by rw [List.find?_append, List.find?_eq_none.mpr gone]; simp, fun i => ?_⟩
    split
    · next eq => subst eq; rw [List.find?_append, List.find?_eq_none.mpr gone]; simp
    · next ne => rw [List.find?_append, List.find?_append, List.find?_cons_of_neg (by simpa using other ne), List.find?_cons_of_neg (by simpa using other ne)]

/-- A process has recorded the packet `p`. The packet is marked if one process has recorded it marked, and the record is the original data if one
    process has seen it before a port cut it. -/
def noted (kept : event.PayloadId → Option image.PacketDescriptor) (p : image.PacketDescriptor) (i : event.PayloadId) : Option image.PacketDescriptor :=
  if i = p.id then some ((kept i).elim p (QueueRecord.join · p)) else kept i

theorem observed_adds (n : Nat) : ∀ {m t t' : alloc.collections.btree.map.BTreeMap event.PayloadId image.PacketDescriptor alloc.alloc.Global}, m.entries.length = n →
    cpu.end.install_observed_loop m t = ok (.Ok (), t') → retainedIn t' = (m.entries.reverse.map (·.2)).foldl noted (retainedIn t) := by
  induction n with
  | zero =>
    intro m t t' size run
    have none' := List.eq_nil_of_length_eq_zero size
    rw [cpu.end.install_observed_loop.eq_1] at run
    simp only [alloc.collections.btree.map.BTreeMap.pop_last, none', List.getLast?_nil, bind_ok] at run
    cases same run
    rw [none']; rfl
  | succ n ih =>
    intro m t t' size run
    obtain ⟨front, last, is⟩ : ∃ front last, m.entries = front ++ [last] := ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_eq_add_one size)).symm⟩
    obtain ⟨_, p⟩ := last
    rw [cpu.end.install_observed_loop.eq_1] at run
    simp only [alloc.collections.btree.map.BTreeMap.pop_last, is, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat, bind_ok] at run
    have size : front.length = n := by rw [is] at size; simpa using size
    obtain ⟨⟨o, back⟩, read, run⟩ := bound run
    obtain ⟨old, gone, new⟩ := Completion.retained_mut read
    rw [is, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, List.foldl_cons]
    -- the next step starts from the table `t₂`
    have go {t₂} (table : retainedIn t₂ = noted (retainedIn t) p) (run : cpu.end.install_observed_loop ⟨front⟩ t₂ = ok (.Ok (), t')) :
        retainedIn t' = (front.reverse.map (·.2)).foldl noted (noted (retainedIn t) p) := by rw [← table]; exact ih size run
    cases o with
    | none =>
      obtain ⟨⟨_, t₁⟩, put, run⟩ := bound run
      refine go (funext fun i => ?_) run
      rw [(retained_put put).2 i, gone rfl, noted]
      split
      · next eq => rw [eq, ← old]; rfl
      · rfl
    | some e =>
      by_cases copies : QueueRecord.Copies e p
      case neg =>
        simp [QueueRecord.merge_conflict copies, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      simp only [uncurry, QueueRecord.merge_observed copies, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
      refine go (t₂ := back (some (QueueRecord.join e p))) (funext fun i => ?_) run
      rw [new _ (by simp) i, noted]
      by_cases eq : i = p.id
      · rw [ite_eq_left (congrArg _ eq), ite_eq_left eq, eq, ← old]; rfl
      · rw [ite_eq_right fun h => eq (UScalar.eq_of_val_eq h), ite_eq_right eq]

/-! ## One LP -/

/-- The state of the host or the switch that `finish_local` takes out of `x`. -/
def Out (x : scalar.TransitionState) (n : Node) : scalar.LocalNodeState → Prop
  | .Host h => n.kind = .Host ∧ scalar.HostStore.into_local_state x.hosts = ok (some h)
  | .Switch w => n.kind = .Switch ∧ vec x.switch_states 0 = some w

/-- The state goes to its place, which was free. -/
def Placed (n : Node) (a b : cpu.end.GatheredLps) : scalar.LocalNodeState → Prop
  | .Host h => a.host_states.val[(home n).val]? = some none ∧ b.host_states.val = a.host_states.val.set (home n).val (some h) ∧ b.switch_states = a.switch_states
  | .Switch w => a.switch_states.val[(home n).val]? = some none ∧ b.switch_states.val = a.switch_states.val.set (home n).val (some w) ∧ b.host_states = a.host_states

/-- Packet `q` is in use: the LP pinned it, an event has it, or it is at a port. -/
def Used (lp : cpu.CpuLp H M) (es : List event.Event) (s : scalar.LocalNodeState) (q : event.PayloadId) : Prop :=
  q ∈ lp.pinned_packets.entries ∨ (∃ e ∈ es, e.payload = q) ∨ q ∈ ports s

/-- A worker returns its own row at local index zero. Only this
    worker can write the corresponding global slot. -/
def addMemory (n : Node) (before : List adaptive.AdaptiveState) (runtime : Option scalar.SprayRuntime) :
    List adaptive.AdaptiveState :=
  match runtime.bind (fun r => r.switches.val.head?) with
  | none => before
  | some row => before.set (home n).val row

theorem runtime_memory (r : scalar.SprayRuntime) : r.memory = ok r.switches.val.head? := by
  simp [scalar.SprayRuntime.memory, core.slice.Slice.first, alloc.vec.Vec.deref,
    core.option.OptionShared0T.copied]
  <;> cases r.switches.val <;> rfl

/-- **What one LP adds**, if `gather_lp` returns `Ok`. `n` is the node of its state, `s` the state of this node, and `es` are its pending events. -/
structure Adds (P : fel.PendingHeap H) (F : fel.TimerMap M) (lp : cpu.CpuLp H M) (n : Node) (s : scalar.LocalNodeState) (es : alloc.vec.Vec event.Event)
    (a b : cpu.end.GatheredLps) (u v : List scalar.SprayRuntime) : Prop where
  node : lp.transitions.local_node = some n
  out : Out lp.transitions n s
  placed : Placed n a b s
  drained : fel.FutureEvents.into_events P F lp.futures = ok es
  events : b.pending_events.val = a.pending_events.val ++ es.val
  summary : counts b.summary = (counts a.summary).add (counts lp.transitions.summary)
  residents : ∃ ds, b.resident_packets.val = a.resident_packets.val ++ ds ∧ (StoreInv payloadOf lp.transitions.packets →
    ∀ d, d ∈ ds ↔ (∃ r, storeMap payloadOf lp.transitions.packets d.id.val = some r ∧ r.descriptor = d) ∧ Used lp es.val s d.id)
  segments : b.tcp_segment_ledger.val = a.tcp_segment_ledger.val ++ segments lp.transitions.tcp_sent_segments.entries
  observed : retainedIn b.observed_packets = (lp.transitions.observed_packets.entries.reverse.map (·.2)).foldl noted (retainedIn a.observed_packets)
  departures : b.departures.val = a.departures.val ++ lp.transitions.departures.val
  arrivals : b.arrivals.val = a.arrivals.val ++ lp.transitions.arrivals.val
  spray : v = u ++ lp.transitions.spray.toList
  /-- The sprayers are kept apart, so the record itself stays without one. -/
  apart : b.spray = a.spray
  memory : b.switches.val = addMemory n a.switches.val lp.transitions.spray

theorem install_state_puts {n : Node} {s : scalar.LocalNodeState} {a b : cpu.end.GatheredLps} (run : cpu.end.install_state n s a = ok (.Ok (), b)) :
    Placed n a b s ∧ ∃ hs ws, b = { a with host_states := hs, switch_states := ws } := by
  unfold cpu.end.install_state at run
  obtain ⟨slot, cast, run⟩ := bound run
  obtain rfl : home n = slot := same cast
  obtain ⟨free, look, run⟩ := bound run
  cases free with
  | false => simp at run
  | true =>
    simp only [ite_true] at run
    cases s with
    | Host h =>
      simp only at look run
      split at look
      swap
      · simp at look
      obtain ⟨o, read, look⟩ := bound look
      have read := DispatchProof.Start.vec_at read
      obtain ⟨⟨o', back⟩, take, run⟩ := bound run
      cases same run
      have none' : o = none := by cases o <;> simp_all
      exact ⟨⟨none' ▸ read, by have := DispatchProof.SwitchArm.taken take; simp [this.2], rfl⟩, _, _, rfl⟩
    | Switch w =>
      simp only at look run
      split at look
      swap
      · simp at look
      obtain ⟨o, read, look⟩ := bound look
      have read := DispatchProof.Start.vec_at read
      obtain ⟨⟨o', back⟩, take, run⟩ := bound run
      cases same run
      have none' : o = none := by cases o <;> simp_all
      exact ⟨⟨none' ▸ read, by have := DispatchProof.SwitchArm.taken take; simp [this.2], rfl⟩, _, _, rfl⟩

/-- What `finish_local` returns. -/
theorem finish_local_is {x : scalar.TransitionState} {r : scalar.LocalTransitionResult} (run : scalar.TransitionState.finish_local x = ok r) :
    x.local_node = some r.node ∧ Out x r.node r.state ∧
      (StoreInv payloadOf x.packets → ∀ d, d ∈ r.resident_packets.val ↔ ∃ e, storeMap payloadOf x.packets d.id.val = some e ∧ e.descriptor = d) ∧
      r.summary = x.summary ∧ r.tcp_segments = x.tcp_sent_segments ∧ r.observed_packets = x.observed_packets ∧ r.departures = x.departures ∧ r.arrivals = x.arrivals ∧
      r.spray = x.spray := by
  unfold scalar.TransitionState.finish_local at run
  have listed {v : alloc.vec.Vec scalar.ResidentPacket} {w : alloc.vec.Vec image.PacketDescriptor}
      (list : packet_store.PacketStore.into_sorted_with scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy
        scalar.TransitionState.finish_local.closure.Insts.CoreOpsFunctionFnOnceTupleVecResidentPacketVecResidentPacket x.packets () = ok v)
      (take : scalar.descriptors (alloc.vec.Vec.deref v) = ok w) (inv : StoreInv payloadOf x.packets) (d : image.PacketDescriptor) :
      d ∈ w.val ↔ ∃ e, storeMap payloadOf x.packets d.id.val = some e ∧ e.descriptor = d := by
    have all := listed_packets inv list
    rw [descriptors_are take, List.mem_map]
    constructor
    · rintro ⟨e, mem, rfl⟩
      exact ⟨e, (all _ e).mpr ⟨by simpa [alloc.vec.Vec.deref] using mem, rfl⟩, rfl⟩
    · rintro ⟨e, at', is⟩
      exact ⟨e, by simpa [alloc.vec.Vec.deref] using ((all _ e).mp at').1, is⟩
  split at run
  · simp at run
  next node is =>
    split at run
    · next kind =>
      obtain ⟨o, state, run⟩ := bound run
      cases o with
      | none => simp at run
      | some h =>
        obtain ⟨v, list, run⟩ := bound run
        obtain ⟨w, take, run⟩ := bound run
        cases same run
        exact ⟨is, ⟨kind, state⟩, listed list take, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · next kind =>
      obtain ⟨it, start, run⟩ := bound run
      cases same start
      obtain ⟨⟨o, rest⟩, pop, run⟩ := bound run
      cases o with
      | none => simp at run
      | some h =>
        obtain ⟨v, list, run⟩ := bound run
        obtain ⟨w, take, run⟩ := bound run
        cases same run
        have first : x.switch_states.val[0]? = some h := by
          unfold alloc.vec.into_iter.IteratorIntoIter.next at pop
          split at pop
          · cases same pop
          · next eq => cases same pop; simp [show x.switch_states.val = _ from eq]
        exact ⟨is, ⟨kind, first⟩, listed list take, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`gather_lp` adds what one LP has.** -/
theorem gather_lp_adds {lp : cpu.CpuLp H M} {a b : cpu.end.GatheredLps} {u v : alloc.vec.Vec scalar.SprayRuntime}
    (run : cpu.end.gather_lp P F lp a u = ok (.Ok (), b, v)) : ∃ n s es, Adds P F lp n s es a b u.val v.val := by
  unfold cpu.end.gather_lp at run
  obtain ⟨es, drained, run⟩ := bound run
  obtain ⟨used, pinned, run⟩ := bound run
  obtain ⟨⟨pending, _⟩, events, run⟩ := bound run
  obtain ⟨l, finish, run⟩ := bound run
  obtain ⟨node, out, resident, summary, sent, seen, departed, arrived, sprayed⟩ := finish_local_is finish
  obtain ⟨⟨used', s⟩, refer, run⟩ := bound run
  obtain ⟨rfl, uses⟩ : l.state = s ∧ Refers (ports l.state) used used' := by
    split at refer
    · next h is =>
      obtain ⟨⟨s₁, s₂⟩, cut, refer⟩ := bound refer
      obtain ⟨used₁, one, refer⟩ := bound refer
      cases same refer
      exact ⟨rfl, by rw [is]; exact refer_port_adds cut one⟩
    · next w is =>
      obtain ⟨used₁, one, refer⟩ := bound refer
      cases same refer
      exact ⟨rfl, by rw [is]; have := refer_ports_adds one; rw [show (alloc.vec.Vec.deref w.queues).val = w.queues.val from Slice.from_val _ _] at this; exact this⟩
  dsimp only at run
  obtain ⟨⟨r, all₁⟩, install, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨put, hs, ws, rfl⟩ := install_state_puts install
  dsimp only at run
  obtain ⟨⟨r, total⟩, add, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  dsimp only at run
  obtain ⟨ps, residents, run⟩ := bound run
  obtain ⟨ss, flows, run⟩ := bound run
  obtain ⟨⟨r, os⟩, observed, run⟩ := bound run
  obtain ⟨cf, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  dsimp only at run
  obtain ⟨⟨ds, _⟩, deps, run⟩ := bound run
  obtain ⟨⟨ars, _⟩, arrs, run⟩ := bound run
  obtain ⟨⟨_, _⟩, _, run⟩ := bound run
  obtain ⟨⟨_, _⟩, _, run⟩ := bound run
  obtain ⟨⟨_, _⟩, _, run⟩ := bound run
  have use : ∀ q, q ∈ used'.entries ↔ Used lp es.val l.state q := fun q => by
    rw [uses, refer_events_adds pinned, Used, List.mem_map]
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    exact ⟨fun | .inl p => .inr (.inr p) | .inr (.inl e) => .inr (.inl e) | .inr (.inr p) => .inl p,
      fun | .inl p => .inr (.inr p) | .inr (.inl e) => .inr (.inl e) | .inr (.inr p) => .inl p⟩
  have facts {b : cpu.end.GatheredLps} (host : b.host_states = hs) (switch : b.switch_states = ws) (e₁ : b.pending_events = pending) (e₂ : b.summary = total)
      (e₃ : b.resident_packets = ps) (e₄ : b.tcp_segment_ledger = ss) (e₅ : b.observed_packets = os) (e₆ : b.departures = ds) (e₇ : b.arrivals = ars)
      {v : List scalar.SprayRuntime} (e₈ : v = u.val ++ l.spray.toList) (e₉ : b.spray = a.spray)
      (rows : b.switches.val = addMemory l.node a.switches.val l.spray) : Adds P F lp l.node l.state es a b u.val v := by
    refine ⟨node, out, ?_, drained, by rw [e₁]; exact appended events, by rw [e₂, summary_adds add, summary], ?_, by rw [e₄, install_flows_adds flows, sent],
      by rw [e₅, observed_adds _ rfl observed, seen], by rw [e₆, appended deps, departed], by rw [e₇, appended arrs, arrived], by rw [e₈, sprayed], e₉, by rw [← sprayed]; exact rows⟩
    · cases is : l.state <;> rw [is] at put <;> simpa [Placed, host, switch] using put
    · refine ⟨_, by rw [e₃]; exact install_residents_adds residents, fun inv d => ?_⟩
      simp only [List.mem_filter, decide_eq_true_eq, use, alloc.vec.Vec.deref, Slice.from_val, resident inv d]
  cases is : l.spray with
  | none =>
    rw [is] at run
    cases same run
    exact ⟨_, _, _, facts rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp [is]) rfl (by rw [is]; rfl)⟩
  | some y =>
    simp only [is, runtime_memory, bind_ok] at run
    obtain ⟨rows, save, run⟩ := bound run
    obtain ⟨v', push, run⟩ := bound run
    cases same run
    refine ⟨_, _, _, facts rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [pushed push, is]; rfl) rfl ?_⟩
    simp only [addMemory, is, Option.bind_some]
    cases row : y.switches.val.head? <;> rw [row] at save
    · cases same save; rfl
    · obtain ⟨i, cast, save⟩ := bound save
      obtain rfl : home l.node = i := same cast
      obtain ⟨⟨_, back⟩, read, save⟩ := bound save
      cases same save
      exact (SwitchArm.taken read).2 _

/-! ## All LPs -/

/-- What the LPs add, one after the other. -/
inductive AddsAll (P : fel.PendingHeap H) (F : fel.TimerMap M) : List (cpu.CpuLp H M) → cpu.end.GatheredLps → cpu.end.GatheredLps → List scalar.SprayRuntime →
    List scalar.SprayRuntime → Prop
  | nil (a u) : AddsAll P F [] a a u u
  | cons {lp lps a b c u v w n s es} (one : Adds P F lp n s es a b u v) (rest : AddsAll P F lps b c v w) : AddsAll P F (lp :: lps) a c u w

theorem gather_adds {lps : alloc.vec.Vec (cpu.CpuLp H M)} {a b : cpu.end.GatheredLps} {u v : alloc.vec.Vec scalar.SprayRuntime}
    (run : cpu.end.gather P F lps a u = ok (.Ok (), b, v)) : AddsAll P F lps.val a b u.val v.val := by
  have loop (n : Nat) : ∀ {l : alloc.vec.into_iter.IntoIter (cpu.CpuLp H M)} {a : cpu.end.GatheredLps} {u : alloc.vec.Vec scalar.SprayRuntime}, l.val.length = n →
      cpu.end.gather_loop P F l a u = ok (.Ok (), b, v) → AddsAll P F l.val a b u.val v.val := by
    induction n with
    | zero =>
      intro l a u size run
      have none' := List.eq_nil_of_length_eq_zero size
      rw [cpu.end.gather_loop.eq_1] at run
      unfold alloc.vec.into_iter.IteratorIntoIter.next at run
      split at run
      · simp only [bind_ok] at run; cases same run; rw [none']; exact .nil _ _
      · next eq => simp [none'] at eq
    | succ n ih =>
      intro l a u size run
      rw [cpu.end.gather_loop.eq_1] at run
      unfold alloc.vec.into_iter.IteratorIntoIter.next at run
      split at run
      · next eq => simp [eq] at size
      next lp tail eq =>
      simp only [bind_ok] at run
      obtain ⟨⟨r, b₁, v₁⟩, one, run⟩ := bound run
      obtain ⟨cf, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      obtain ⟨n', s, es, adds⟩ := gather_lp_adds one
      rw [eq] at size ⊢
      have := ih (by simpa using size) run
      exact .cons adds (by simpa using this)
  unfold cpu.end.gather at run
  obtain ⟨it, start, run⟩ := bound run
  cases same start
  exact loop _ rfl run

end EndCode
