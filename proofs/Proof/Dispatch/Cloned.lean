import Proof.PacketStore.Shipped2

/-! # The derived `Clone` of the host and switch tables

`TransitionState::new` clones the image's role states. Each derived `Clone`
returns an equal value. The one exception is the ring of a `VecDeque`: a clone
has the same contents, and its wrap point may differ. -/

namespace DispatchProof.Cloned

open Aeneas Aeneas.Std Result RustTime

/-- The instance returns its argument. -/
abbrev Copies {T : Type} (c : core.clone.Clone T) : Prop := ∀ a, c.clone a = ok a

variable {T : Type} {c : core.clone.Clone T}

theorem slice (h : Copies c) (s : Slice T) : Slice.clone c.clone s = ok s := by
  obtain ⟨y, run, eq⟩ := Protocols.success (Slice.clone_spec (s := s) fun x _ => h x)
  rw [run, eq]

theorem vec (h : Copies c) (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone c v = ok v := by
  simp [alloc.vec.CloneVec.clone, slice h]

theorem array {N : Usize} (h : Copies c) (a : Array T N) : core.array.CloneArray.clone c a = ok a := by
  obtain ⟨y, run, eq⟩ := Protocols.success (core.array.CloneArray.clone_spec c a fun x _ => h x)
  rw [run, eq]

theorem option (h : Copies c) (o : Option T) :
    core.option.Option.Insts.CoreCloneClone.clone c o = ok o := by
  cases o <;> simp [core.option.Option.Insts.CoreCloneClone.clone, h]

theorem mapped {f : T → Result T} (h : ∀ a, f a = ok a) (l : List T) : l.mapM f = ok l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, h, ih, bind_tc_ok]; rfl

theorem boxed {A : Type} {a : core.clone.Clone A} (h : Copies c) (s : Slice T) :
    BoxSlice.Insts.CoreCloneClone.clone c a s = ok s := by
  simp [BoxSlice.Insts.CoreCloneClone.clone, slice h]

theorem set {A : Type} {a : core.alloc.AllocatorClone A} (h : Copies c)
    (s : alloc.collections.btree.set.BTreeSet T A) :
    alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone c a s = ok s := by
  simp [alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone, mapped h]

theorem map {V A : Type} {v : core.clone.Clone V} {a : core.alloc.AllocatorClone A} (h : Copies c)
    (k : Copies v) (m : alloc.collections.btree.map.BTreeMap T V A) :
    alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone c v a m = ok m := by
  have each : ∀ e : T × V, (do let x ← c.clone e.1; let y ← v.clone e.2; ok (x, y)) = ok e := by
    intro e; simp [h, k]
  simp [alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone, mapped each]

/-- A cloned queue holds the same packets in the same order. -/
theorem deque {A : Type} {a : core.clone.Clone A} (h : Copies c)
    (q : alloc.collections.vec_deque.VecDeque T A) :
    ∃ r, alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone c a q = ok r ∧
      r.contents = q.contents := by
  simp [alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone, mapped h]

theorem ids : Copies event.PayloadId.Insts.CoreCloneClone := fun _ => rfl
theorem nodes : Copies event.NodeId.Insts.CoreCloneClone := fun _ => rfl
theorem words : Copies core.clone.CloneU64 := fun _ => rfl
theorem flags : Copies core.clone.CloneBool := fun _ => rfl
theorem places : Copies core.clone.CloneUsize := fun _ => rfl
theorem ratio (h : Copies c) : Copies (num_rational.Ratio.Insts.CoreCloneClone c) := by
  intro r; simp [num_rational.Ratio.Insts.CoreCloneClone.clone, h]
theorem big : Copies num_bigint.biguint.BigUint.Insts.CoreCloneClone := fun _ => rfl

theorem sender : Copies roce_selective.RoceSelectiveSenderState.Insts.CoreCloneClone := by
  intro s
  simp [roce_selective.RoceSelectiveSenderState.Insts.CoreCloneClone.clone, boxed words,
    option words, lift, event.FlowId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone]

theorem receiver : Copies roce_selective.RoceSelectiveReceiverState.Insts.CoreCloneClone := by
  intro s
  simp [roce_selective.RoceSelectiveReceiverState.Insts.CoreCloneClone.clone, boxed words, lift,
    event.FlowId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneU32.clone]

theorem selectiveRows : Copies roce_selective.SelectiveRows.Insts.CoreCloneClone := by
  intro s
  simp [roce_selective.SelectiveRows.Insts.CoreCloneClone.clone, boxed sender, boxed receiver]

theorem nsccSender : Copies nscc.NsccSender.Insts.CoreCloneClone := by
  intro s
  simp [nscc.NsccSender.Insts.CoreCloneClone.clone, boxed words, event.FlowId.Insts.CoreCloneClone.clone,
    nscc.NsccConfig.Insts.CoreCloneClone.clone, nscc.NsccState.Insts.CoreCloneClone.clone]

theorem nsccTable : Copies roce_selective.NsccHost.Insts.CoreCloneClone := by
  intro s
  have flows : Copies event.FlowId.Insts.CoreCloneClone := fun _ => rfl
  simp [roce_selective.NsccHost.Insts.CoreCloneClone.clone,
    map (a := alloc.alloc.Global.Insts.CoreAllocAllocatorClone) flows nsccSender,
    map (a := alloc.alloc.Global.Insts.CoreAllocAllocatorClone) flows words]

theorem selective : Copies roce_selective.HostSelectiveRoceState.Insts.CoreCloneClone := by
  intro s
  cases s <;> simp [roce_selective.HostSelectiveRoceState.Insts.CoreCloneClone.clone,
    core.clone.CloneTuple2.clone, show ∀ x, roce_selective.SelectiveRows.Insts.CoreCloneClone.clone x = ok x from selectiveRows,
    show ∀ x, roce_selective.NsccHost.Insts.CoreCloneClone.clone x = ok x from nsccTable]

theorem ranges : Copies image.TcpReceiveRange.Insts.CoreCloneClone := fun _ => rfl

theorem tcp : Copies image.TcpReceiverState.Insts.CoreCloneClone := by
  intro s
  have out := vec ranges s.out_of_order
  simp [image.TcpReceiverState.Insts.CoreCloneClone.clone, out, lift,
    event.FlowId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone]

abbrev global := alloc.alloc.Global.Insts.CoreAllocAllocatorClone

theorem sackRows : Copies image.SackReply.Insts.CoreCloneClone := fun _ => rfl

theorem sackRing (r : sack.ring.RangeRing) :
    sack.ring.RangeRing.Insts.CoreCloneClone.clone r = ok r := by
  simp [sack.ring.RangeRing.Insts.CoreCloneClone.clone,
    vec (c := sack.Range.Insts.CoreCloneClone) (fun _ => rfl), lift, core.clone.impls.CloneUsize.clone]

theorem bbrSender : Copies sack.bbr.BbrSender.Insts.CoreCloneClone := by
  intro b
  simp [sack.bbr.BbrSender.Insts.CoreCloneClone.clone, option words, lift, core.clone.impls.CloneU64.clone,
    event.PayloadId.Insts.CoreCloneClone.clone, bbr.Bbr.Insts.CoreCloneClone.clone, bbr.packets.Packets.Insts.CoreCloneClone.clone,
    vec (c := bbr.packets.Packet.Insts.CoreCloneClone) (fun _ => rfl)]

theorem bbrHost : Copies (core.clone.CloneBox image.BbrHost.Insts.CoreCloneClone) := by
  intro h
  simp [core.clone.CloneBox, alloc.boxed.CloneBox.clone, image.BbrHost.Insts.CoreCloneClone.clone,
    map (a := global) (c := event.FlowId.Insts.CoreCloneClone) (fun _ => rfl) bbrSender]

theorem receivers (s : image.TcpReceivers) :
    image.TcpReceivers.Insts.CoreCloneClone.clone s = ok s := by
  have flows : Copies event.FlowId.Insts.CoreCloneClone := fun _ => rfl
  have send : Copies sack.SackSender.Insts.CoreCloneClone := by
    intro b
    simp [sack.SackSender.Insts.CoreCloneClone.clone, sackRing, lift, core.clone.impls.CloneU64.clone]
  have receive : Copies sack.SackReceiver.Insts.CoreCloneClone := by
    intro r
    simp [sack.SackReceiver.Insts.CoreCloneClone.clone, sackRing]
  cases s <;> simp [image.TcpReceivers.Insts.CoreCloneClone.clone,
    image.SackHost.Insts.CoreCloneClone.clone, boxed tcp, map (a := global) flows send,
    map (a := global) flows receive, map (a := global) ids sackRows, option bbrHost]

/-! The INT records of HPCC and the receivers of Swift. -/

theorem records : Copies hpcc.HpccPacketInt.Insts.CoreCloneClone := by
  intro s
  have hops := vec (c := hpcc.HpccIntHop.Insts.CoreCloneClone) (fun _ => rfl) s.hops
  simp [hpcc.HpccPacketInt.Insts.CoreCloneClone.clone, hops, event.PayloadId.Insts.CoreCloneClone.clone]

theorem history : Copies hpcc.HpccSenderHistory.Insts.CoreCloneClone := by
  intro s
  have entries := vec (c := hpcc.HpccHistoryEntry.Insts.CoreCloneClone) (fun _ => rfl) s.entries
  simp [hpcc.HpccSenderHistory.Insts.CoreCloneClone.clone, entries, event.FlowId.Insts.CoreCloneClone.clone]

theorem hostInt (s : hpcc.HostHpccState) :
    hpcc.HostHpccState.Insts.CoreCloneClone.clone s = ok s := by
  simp [hpcc.HostHpccState.Insts.CoreCloneClone.clone, vec history, vec records, lift,
    core.clone.impls.CloneBool.clone]

theorem switchInt (s : hpcc.SwitchIntState) :
    hpcc.SwitchIntState.Insts.CoreCloneClone.clone s = ok s := by
  simp [hpcc.SwitchIntState.Insts.CoreCloneClone.clone, vec records, lift,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone]

theorem swift : Copies image.SwiftReceiverState.Insts.CoreCloneClone := by
  intro s
  simp [image.SwiftReceiverState.Insts.CoreCloneClone.clone,
    option (c := image.RoceNackMark.Insts.CoreCloneClone) (fun _ => rfl),
    vec (c := image.SwiftRxReservation.Insts.CoreCloneClone) (fun _ => rfl), lift,
    event.FlowId.Insts.CoreCloneClone.clone, event.PayloadId.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneU128.clone, core.clone.impls.CloneBool.clone]

theorem falconSender : Copies falcon.FalconSender.Insts.CoreCloneClone := by
  intro s
  simp [falcon.FalconSender.Insts.CoreCloneClone.clone,
    image.SwiftGenerator.Insts.CoreCloneClone.clone, falcon.FalconConfig.Insts.CoreCloneClone.clone,
    falcon_window.FalconWindow.Insts.CoreCloneClone.clone, boxed words,
    boxed (c := falcon_window.FalconRepeats.Insts.CoreCloneClone) (fun _ => rfl),
    lift, core.clone.impls.CloneU64.clone, core.clone.impls.CloneBool.clone]

theorem falconReceiver : Copies falcon.FalconReceiver.Insts.CoreCloneClone := by
  intro s
  simp [falcon.FalconReceiver.Insts.CoreCloneClone.clone, falcon.FalconConfig.Insts.CoreCloneClone.clone,
    falcon.FalconPool.Insts.CoreCloneClone.clone, array words, option words,
    boxed (c := image.SwiftRxReservation.Insts.CoreCloneClone) (fun _ => rfl),
    lift, event.PayloadId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneU128.clone,
    core.clone.impls.CloneBool.clone]

theorem falconTable : Copies image.FalconHost.Insts.CoreCloneClone := by
  intro s
  have flows : Copies event.FlowId.Insts.CoreCloneClone := fun _ => rfl
  simp [image.FalconHost.Insts.CoreCloneClone.clone, map (a := global) flows falconSender,
    map (a := global) flows falconReceiver, map (a := global) ids sackRows]

theorem swiftHost : Copies image.SwiftHostReceivers.Insts.CoreCloneClone := by
  intro s
  have table : Copies (core.clone.CloneBox image.FalconHost.Insts.CoreCloneClone) := falconTable
  simp [image.SwiftHostReceivers.Insts.CoreCloneClone.clone, boxed swift, option table]

theorem controllers : Copies (alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone
    event.NodeId.Insts.CoreCloneClone global) := set (a := global) nodes

theorem parked : Copies (alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone
    core.clone.CloneUsize global) := set (a := global) places

theorem hostPfc : Copies image.HostPfcState.Insts.CoreCloneClone := by
  intro s
  have extra : Copies (core.clone.CloneBox image.HostLinkExtra.Insts.CoreCloneClone) := by
    intro e
    change image.HostLinkExtra.Insts.CoreCloneClone.clone e = ok e
    cases e <;> simp [image.HostLinkExtra.Insts.CoreCloneClone.clone,
      image.CreditEgressState.Insts.CoreCloneClone.clone, hostInt]
  simp [image.HostPfcState.Insts.CoreCloneClone.clone,
    array controllers, array parked,
    option extra, lift]

/-- **A cloned host is the host**, up to the wrap point of its queue. -/
theorem host (h : image.HostState) :
    ∃ q, image.HostState.Insts.CoreCloneClone.clone h = ok { h with queue := q } ∧
      q.contents = h.queue.contents := by
  obtain ⟨q, queue, same⟩ := deque (a := core.clone.CloneGlobal) ids h.queue
  have generators := vec (c := image.FlowGeneratorState.Insts.CoreCloneClone) (fun _ => rfl) h.generators
  have stages := vec (c := core.option.Option.Insts.CoreCloneClone
    image.CollectiveStage.Insts.CoreCloneClone) (option fun _ => rfl) h.stages
  have roce : Copies (BoxSlice.Insts.CoreCloneClone image.RoceReceiverState.Insts.CoreCloneClone
    core.clone.CloneGlobal) := boxed (a := core.clone.CloneGlobal) fun _ => rfl
  have select : Copies (core.clone.CloneBox
    roce_selective.HostSelectiveRoceState.Insts.CoreCloneClone) := selective
  have pfc : Copies (core.clone.CloneBox image.HostPfcState.Insts.CoreCloneClone) := hostPfc
  have swift : Copies (core.clone.CloneBox image.SwiftHostReceivers.Insts.CoreCloneClone) := swiftHost
  refine ⟨q, ?_, same⟩
  simp [image.HostState.Insts.CoreCloneClone.clone, queue, generators, stages, receivers,
    option roce, option select, option swift, option pfc, option ids, lift,
    event.LinkId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneBool.clone]

theorem wrr (s : model.WrrSchedulerState) :
    model.WrrSchedulerState.Insts.CoreCloneClone.clone s = ok s := by
  have a := vec words s.weights
  have b := vec words s.packets_sent_in_round
  simp [model.WrrSchedulerState.Insts.CoreCloneClone.clone, a, b, lift, core.clone.impls.CloneU64.clone]

theorem drr (s : model.DrrSchedulerState) :
    model.DrrSchedulerState.Insts.CoreCloneClone.clone s = ok s := by
  have a := vec words s.quanta_bytes
  have b := vec words s.deficits_bytes
  simp [model.DrrSchedulerState.Insts.CoreCloneClone.clone, a, b, lift, core.clone.impls.CloneU64.clone]

theorem wfq {Tags Fraction : Type} {t : core.clone.Clone Tags} {f : core.clone.Clone Fraction}
    (ht : Copies t) (hf : Copies f) : Copies (model.WfqSchedulerState.Insts.CoreCloneClone t f) := by
  intro s
  have a := vec words s.weights
  have b := vec hf s.finish_times
  have d := vec words s.active_packets
  simp [model.WfqSchedulerState.Insts.CoreCloneClone.clone, a, b, d, ht, hf, lift,
    core.clone.impls.CloneU64.clone]

theorem scheduler {Fair : Type} {f : core.clone.Clone Fair} (hf : Copies f)
    (s : model.SchedulerKind Fair) : model.SchedulerKind.Insts.CoreCloneClone.clone f s = ok s := by
  have a := fun v => vec words v
  cases s <;> simp [model.SchedulerKind.Insts.CoreCloneClone.clone, a, hf, drr, wrr]

theorem ingress : Copies image.PfcIngressState.Insts.CoreCloneClone := by
  intro s
  simp [image.PfcIngressState.Insts.CoreCloneClone.clone, array words, array flags, lift,
    event.LinkId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone]

theorem pfcQueue (s : image.PfcQueueState) :
    image.PfcQueueState.Insts.CoreCloneClone.clone s = ok s := by
  simp [image.PfcQueueState.Insts.CoreCloneClone.clone, vec ingress, array controllers]

theorem creditQueue (s : image.CreditQueueState) :
    image.CreditQueueState.Insts.CoreCloneClone.clone s = ok s := by
  simp [image.CreditQueueState.Insts.CoreCloneClone.clone,
    vec (c := image.CreditIngressState.Insts.CoreCloneClone) (fun _ => rfl),
    option (c := image.CreditEgressState.Insts.CoreCloneClone) (fun _ => rfl)]

/-- The high FIFO can acquire a new wrap point independently of the data FIFO. -/
def copiedTrim (t : trim.TrimQueueState) : trim.TrimQueueState :=
  { t with high := ⟨t.high.contents,
      alloc.collections.vec_deque.VecDeque.moved 2 t.high.ring t.high.contents.length⟩ }

def copiedControl : image.SwitchLinkControl → image.SwitchLinkControl
  | .Trim t => .Trim (copiedTrim t)
  | .Sack p => .Sack { p with trim := p.trim.map copiedTrim }
  | s => s

theorem trimmed (t : trim.TrimQueueState) :
    trim.TrimQueueState.Insts.CoreCloneClone.clone t = ok (copiedTrim t) := by
  simp [copiedTrim, trim.TrimQueueState.Insts.CoreCloneClone.clone,
    trim.TrimConfig.Insts.CoreCloneClone.clone,
    alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone, mapped ids, lift,
    core.clone.impls.CloneU64.clone]

theorem sackPort (s : image.SackPort) :
    image.SackPort.Insts.CoreCloneClone.clone s = ok { s with trim := s.trim.map copiedTrim } := by
  have pfc : Copies (core.clone.CloneBox image.PfcQueueState.Insts.CoreCloneClone) := pfcQueue
  have telemetry : Copies (core.clone.CloneBox hpcc.SwitchIntState.Insts.CoreCloneClone) := switchInt
  have port : core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneBox
      trim.TrimQueueState.Insts.CoreCloneClone) s.trim = ok (s.trim.map copiedTrim) := by
    have clone : ∀ t, alloc.boxed.CloneBox.clone trim.TrimQueueState.Insts.CoreCloneClone t =
        ok (copiedTrim t) := trimmed
    cases s.trim <;> simp [core.option.Option.Insts.CoreCloneClone.clone, clone]
  simp [image.SackPort.Insts.CoreCloneClone.clone, map (a := global) ids sackRows, option pfc,
    option telemetry, port]

theorem control (s : image.SwitchLinkControl) :
    image.SwitchLinkControl.Insts.CoreCloneClone.clone s = ok (copiedControl s) := by
  cases s <;> simp [image.SwitchLinkControl.Insts.CoreCloneClone.clone, copiedControl,
    hpcc.PfcIntQueueState.Insts.CoreCloneClone.clone,
    hpcc.CreditIntQueueState.Insts.CoreCloneClone.clone, pfcQueue, creditQueue, switchInt,
    trimmed, sackPort]

theorem controls (s : Option image.SwitchLinkControl) :
    core.option.Option.Insts.CoreCloneClone.clone image.SwitchLinkControl.Insts.CoreCloneClone s =
      ok (s.map copiedControl) := by
  cases s <;> simp [core.option.Option.Insts.CoreCloneClone.clone, control]

/-- A cloned switch queue is the queue, up to the wrap point. -/
theorem queue (q : image.SwitchQueueState) :
    ∃ r, image.SwitchQueueState.Insts.CoreCloneClone.clone q = ok { q with queue := r, pfc := q.pfc.map copiedControl } ∧
      r.contents = q.queue.contents := by
  obtain ⟨r, run, same⟩ := deque (a := core.clone.CloneGlobal) ids q.queue
  have fair := scheduler (wfq (t := alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone _ _
    global) (map (a := global) ids (ratio big)) (ratio big)) q.scheduler
  refine ⟨r, ?_, same⟩
  simp [image.SwitchQueueState.Insts.CoreCloneClone.clone, run, fair, controls, option ids,
    option (c := event.LinkId.Insts.CoreCloneClone) (fun _ => rfl), lift,
    model.DropMarkPolicy.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneBool.clone]

/-- A cloned flow of the sprayer is the flow. -/
theorem flows_copied : Copies spray.SprayFlowState.Insts.CoreCloneClone := by
  have label : Copies (core.clone.CloneBox plb.PlbFlow.Insts.CoreCloneClone) := by
    intro s
    change plb.PlbFlow.Insts.CoreCloneClone.clone s = ok s
    simp [plb.PlbFlow.Insts.CoreCloneClone.clone, plb.PlbConfig.Insts.CoreCloneClone.clone,
      plb.PlbState.Insts.CoreCloneClone.clone, lift, core.clone.impls.CloneU64.clone]
  have words32 : Copies core.clone.CloneU32 := fun _ => rfl
  have back : Copies spray.SprayFeedbackState.Insts.CoreCloneClone := by
    intro s
    simp [spray.SprayFeedbackState.Insts.CoreCloneClone.clone, vec words, vec words32, lift,
      core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone]
  intro s
  simp [spray.SprayFlowState.Insts.CoreCloneClone.clone, option back, option label, lift,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone]

end DispatchProof.Cloned
