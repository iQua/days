import Proof.Round.End.Loops
import Proof.Dispatch.Resumed
import Proof.Dispatch.Recording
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

/-- The packets at the ports of an LP. -/
def ports : scalar.LocalNodeState → List event.PayloadId
  | .Host h => port h.queue h.in_service
  | .Switch w => w.queues.val.flatMap fun u => port u.queue u.in_service

theorem refer_ports_adds {s : Slice image.SwitchQueueState} {r r' : PacketSet} (run : cpu.end.refer_ports s r = ok r') :
    Refers (s.val.flatMap fun u => port u.queue u.in_service) r r' := by
  have := over_slice (s := s) (loop := cpu.end.refer_ports_loop s) (f := fun (u : image.SwitchQueueState) r => do let s ← alloc.collections.vec_deque.VecDeque.as_slices u.queue; cpu.end.refer_port s u.in_service r)
    (fun x i => by rw [cpu.end.refer_ports_loop.eq_1]; simp only [Aeneas.Std.bind_assoc]; rfl) _ (i := 0#usize) rfl run
  have := this.refers (ids := fun u => port u.queue u.in_service) fun u r r' one => by
    obtain ⟨s, cut, one⟩ := bound one
    exact refer_port_adds cut one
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

end EndCode
