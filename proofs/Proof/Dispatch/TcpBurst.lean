import Proof.Dispatch.Attempts
import Proof.Dispatch.TcpIssued
import Proof.Dispatch.TcpInside

/-! # The first window of a TCP sender

A TCP sender whose stage starts sends its first window at once. `Bursts` is this step on the
sending side of its host: the segments of `tcp::prepare` are recorded, they join the queue, and an
idle transmitter wakes. `Attempted.bursts` says that the shipped calls take this step.
`Bursts.kept` and `Bursts.recorded` say what the run may rely on after it. -/

namespace DispatchProof.TcpBurst

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm
open TcpSend (ledger)

/-- **The sending side of a host.** `queue` holds the waiting packets with what a policy sees of
    them, and `busy` the packet in service. `sent` holds the segments of the flows that start here. -/
structure Port where
  queue : List Nat × List Seen
  busy : List Nat
  wake : Bool
  sourced : U64
  sent : TcpLedger.Table

/-- The sending side of the host `h`. `keep` accepts the flows of its senders. -/
def portOf (keep : event.FlowId → Bool) (x : Rust) (h : image.HostState) : Port where
  queue := (h.queue.contents.map (·.val), (h.queue.contents.map (·.val)).map (seesIn (packets x)))
  busy := (h.in_service.map (·.val)).toList
  wake := h.tx_ready_pending
  sourced := h.sourced_packets
  sent := TcpLedger.slice keep x.tcp_sent_segments

/-- **The first window of a sender.** `count` is the number of LPs. The segments `ps` leave, `timer` is armed, and `ready` wakes the transmitter. -/
structure Bursts (node : event.NodeId) (count : Nat) (flow : event.FlowId) (now : U64)
    (g g' : image.FlowGeneratorState) (next next' : U64) (p p' : Port) (ps : List image.PacketDescriptor)
    (timer : Option image.TcpTimerState) (ready : Option event.PayloadId) : Prop where
  plans : ∃ (nodes : U64) (plan : scalar.TcpSendPlan), nodes.val = count ∧
    scalar.tcp.prepare { node := node, nodes := nodes, flow := flow, now := now } g next p.sourced none true false =
      ok (.Ok plan, g', next', p'.sourced) ∧
    plan.packets.val = ps ∧ plan.timer = timer ∧
    scalar.tcp.record_attempts ledger p.sent plan.packets.deref = ok (.Ok (), p'.sent)
  queue : p'.queue = line now p.queue ps
  busy : p'.busy = p.busy
  wakes : ready.map (·.val) = TcpTimeout.wakes p.busy p.wake p'.queue.1
  wake : p'.wake = (p.wake || ready.isSome)

/-- **State and time fix the first window.** -/
theorem Bursts.once {node : event.NodeId} {count : Nat} {flow : event.FlowId} {now : U64}
    {g g1 g2 : image.FlowGeneratorState} {next next1 next2 : U64} {p p1 p2 : Port} {ps1 ps2 : List image.PacketDescriptor}
    {timer1 timer2 : Option image.TcpTimerState} {ready1 ready2 : Option event.PayloadId}
    (one : Bursts node count flow now g g1 next next1 p p1 ps1 timer1 ready1)
    (two : Bursts node count flow now g g2 next next2 p p2 ps2 timer2 ready2) :
    g2 = g1 ∧ next2 = next1 ∧ p2 = p1 ∧ ps2 = ps1 ∧ timer2 = timer1 ∧ ready2 = ready1 := by
  obtain ⟨n, plan, many, prepares, rfl, rfl, records⟩ := one.plans
  obtain ⟨n', plan', many', prepares', rfl, rfl, records'⟩ := two.plans
  obtain rfl : n' = n := UScalar.eq_of_val_eq (many'.trans many.symm)
  have eq := same (prepares.symm.trans prepares')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl, rfl, sourced⟩ := eq
  have eq := same (records.symm.trans records')
  simp only [Prod.mk.injEq, true_and] at eq
  have queue := two.queue.trans one.queue.symm
  have ready : ready2 = ready1 := by
    have wakes := two.wakes
    rw [queue, ← one.wakes] at wakes
    cases ready1 <;> cases ready2 <;> simp at wakes ⊢
    exact UScalar.eq_of_val_eq wakes
  subst ready
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  have wake := two.wake.trans one.wake.symm
  have busy := two.busy.trans one.busy.symm
  cases p1; cases p2
  simp_all

/-- **The shipped calls take this step.** `apart` says that no waiting packet has the id of a new
    one. -/
theorem _root_.DispatchProof.HostArm.Attempted.bursts {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {h h' : image.HostState} {i : stage_index.HostStageSlot} {position : Usize}
    {g g' : image.FlowGeneratorState} {choice : Option (U64 × U64)} {nodes cursor sourced : U64}
    {plan : scalar.TcpSendPlan} {sent : TcpLedger.Table} {ready : Option event.PayloadId} {blank out : Children}
    (A : Attempted SPRAY x y node a flow scalar.tcp.Request.START h h' i position g g' choice nodes cursor sourced plan sent ready
      blank out) {keep : event.FlowId → Bool} (on : keep flow = true)
    (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries)
    (apart : ∀ o ∈ h.queue.contents, ∀ p ∈ plan.packets.val, o.val ≠ p.id.val) :
    Bursts node.id x.image.nodes.val.length flow a.key.time_ns g g' h.next_payload_seq
      h'.next_payload_seq (portOf keep x h) (portOf keep y h') plan.packets.val plan.timer ready := by
  obtain rfl : choice = none := by
    have := A.chooses
    simp only [scalar.tcp.Request.START, scalar.tcp.select] at this
    simpa using this.symm
  have prepares := A.prepares
  have own : ∀ p ∈ plan.packets.deref.val, p.flow = flow := fun p mem => by
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem (show p ∈ plan.packets.val by simpa [alloc.vec.Vec.deref] using mem)
    exact ((TcpMade.prepared prepares).1.each i _ (List.getElem?_eq_getElem inside)).2.1
  have line := A.line apart
  obtain ⟨q, pending, seq, shape⟩ := A.row
  refine ⟨⟨nodes, plan, A.size, ?_, rfl, rfl, ?_⟩, line, by rw [shape]; rfl, ?_, A.wake.2⟩
  · simp only [scalar.tcp.Request.START] at prepares
    rw [shape]; exact prepares
  · change _ = ok (_, TcpLedger.slice keep y.tcp_sent_segments)
    rw [A.segments]
    exact TcpLedger.recorded_slice sorted own on A.records
  · exact A.wake.1

/-! ## What the step keeps -/

section
variable {node : event.NodeId} {count : Nat} {flow : event.FlowId} {now : U64}
  {g g' : image.FlowGeneratorState} {next next' : U64} {p p' : Port} {ps : List image.PacketDescriptor}
  {timer : Option image.TcpTimerState} {ready : Option event.PayloadId}

/-- **The sender keeps its counters and its fixed part.** -/
theorem Bursts.kept {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready) (counted : Counted sel g) :
    Counted sel g' ∧ fixedOf g' = fixedOf g := by
  obtain ⟨_, _, _, prepares, _⟩ := B.plans
  exact TcpCounts.prepared counted prepares

/-- **Each new segment has its own number**, belongs to the flow and is data without a mark. -/
theorem Bursts.minted (B : Bursts node count flow now g g' next next' p p' ps timer ready) (low : node.val < count) :
    next'.val = next.val + ps.length ∧ ∀ q ∈ ps, q.id.val % count = node.val ∧ next.val ≤ q.id.val / count ∧
      q.id.val / count < next'.val ∧ q.flow = flow ∧ (∃ h, q.kind = .TcpData h) ∧ q.ecn_marked = false := by
  obtain ⟨n, plan, rfl, prepares, rfl, _, _⟩ := B.plans
  obtain ⟨made, _⟩ := TcpMade.prepared prepares
  have used : next'.val = next.val + plan.packets.val.length := made.used
  refine ⟨used, fun q mem => ?_⟩
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨⟨c, number, issue⟩, rest⟩ := made.each i _ (List.getElem?_eq_getElem inside)
  have number : c.val = next.val + i := number
  rw [DispatchProof.made issue]
  dsimp only
  rw [idOf_mod low, idOf_div low]
  exact ⟨rfl, by omega, by omega, rest⟩

/-- **Each new segment lies within the flow.** -/
theorem Bursts.inside {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready) (counted : Counted sel g)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) : ∀ q ∈ ps, TcpLedger.Inside t.total_bytes q := by
  obtain ⟨_, _, _, prepares, rfl, _⟩ := B.plans
  exact TcpCounts.planned kind ((TcpCounts.counted_tcp kind).mp counted).1.within (fun _ _ is => by cases is) prepares

/-- **The sender's timer**: it stays, or a sender without a timer arms one in the future. -/
theorem Bursts.timed {sel} (B : Bursts node count flow now g g' next next' p p' ps timer ready) (counted : Counted sel g)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) :
    ∃ t', g'.kind = .Tcp t' ∧ ((timer = none ∧ t'.active_timer = t.active_timer) ∨
      ∃ e, timer = some e ∧ t.active_timer = none ∧ t'.active_timer = some e ∧ now.val < e.deadline_ns.val) := by
  obtain ⟨_, _, _, prepares, _, rfl, _⟩ := B.plans
  exact TcpCounts.timed kind ((TcpCounts.counted_tcp kind).mp counted).1.rto prepares

/-- **The host issued the attempts of the sender.** The timer of a sender that had nothing in flight carries
    the id of a new segment. -/
theorem Bursts.names (B : Bursts node count flow now g g' next next' p p' ps timer ready) (low : node.val < count)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) (old : TcpIssued.Drawn count next.val t) :
    ∃ t', g'.kind = .Tcp t' ∧ TcpIssued.Drawn count next'.val t' ∧
      (t.bytes_in_flight.val = 0 → ∀ e, timer = some e → ∃ q ∈ ps, q.id = e.attempt) := by
  obtain ⟨_, _, rfl, prepares, rfl, rfl, _⟩ := B.plans
  exact TcpIssued.prepared low kind old prepares

/-- The new segments join the queue. -/
theorem Bursts.joins (B : Bursts node count flow now g g' next next' p p' ps timer ready)
    (even : p.queue.1.length = p.queue.2.length) : p'.queue.1.Perm (p.queue.1 ++ ps.map (·.id.val)) := by
  rw [B.queue]; exact line_perm even

end

/-! ## The segments of a host -/

/-- **What a call at a host with the senders `gs` does to the table of segments**: it keeps the order,
    the bounds of the host's TCP flows, and the entries of all other flows. It adds at most the packets `ps`. -/
structure Notes (gs : List image.FlowGeneratorState) (l l' : TcpLedger.Table) (ps : List image.PacketDescriptor) : Prop where
  order : TcpLedger.Ordered l.entries → TcpLedger.Ordered l'.entries
  within : (∀ g ∈ gs, ∀ t, g.kind = .Tcp t → TcpLedger.Within g.flow t.total_bytes l) →
    ∀ g ∈ gs, ∀ t, g.kind = .Tcp t → TcpLedger.Within g.flow t.total_bytes l'
  aside : ∀ keep : event.FlowId → Bool, (∀ g ∈ gs, ∀ t, g.kind = .Tcp t → keep g.flow = false) →
    l'.entries.filter (keep ·.1) = l.entries.filter (keep ·.1)
  adds : TcpLedger.Adds l l' ps

theorem Notes.refl (gs : List image.FlowGeneratorState) (l : TcpLedger.Table) (ps : List image.PacketDescriptor) : Notes gs l l ps :=
  ⟨id, id, fun _ _ => rfl, .refl _ _⟩

/-- `Notes` reads only the flow and the size of each sender. -/
theorem Notes.fixed {gs gs' : List image.FlowGeneratorState} {l l' : TcpLedger.Table} {ps : List image.PacketDescriptor}
    (fixed : gs'.map fixedOf = gs.map fixedOf) (N : Notes gs' l l' ps) : Notes gs l l' ps := by
  have there : ∀ {old new : List image.FlowGeneratorState}, new.map fixedOf = old.map fixedOf → ∀ g ∈ old, ∀ t, g.kind = .Tcp t →
      ∃ g' ∈ new, ∃ t', g'.kind = .Tcp t' ∧ g'.flow = g.flow ∧ t'.total_bytes = t.total_bytes := by
    intro old new eq g mem t kind
    obtain ⟨g', mem', eq'⟩ := List.mem_map.mp (eq ▸ List.mem_map_of_mem mem)
    obtain ⟨t', kind', total⟩ := TcpCounts.same_total eq' kind
    exact ⟨g', mem', t', kind', congrArg Prod.fst eq', total⟩
  refine ⟨N.order, fun old g mem t kind => ?_, fun keep off => N.aside keep fun g mem t kind => ?_, N.adds⟩
  · obtain ⟨g', mem', t', kind', flow, total⟩ := there fixed g mem t kind
    rw [← flow, ← total]
    refine N.within (fun g mem t kind => ?_) g' mem' t' kind'
    obtain ⟨g', mem', t', kind', flow, total⟩ := there fixed.symm g mem t kind
    rw [← flow, ← total]
    exact old g' mem' t' kind'
  · obtain ⟨g', mem', t', kind', flow, _⟩ := there fixed.symm g mem t kind
    rw [← flow]; exact off g' mem' t' kind'

theorem Notes.trans {gs : List image.FlowGeneratorState} {l m n : TcpLedger.Table} {ps qs : List image.PacketDescriptor} (one : Notes gs l m ps)
    (two : Notes gs m n qs) : Notes gs l n (ps ++ qs) :=
  ⟨two.order ∘ one.order, two.within ∘ one.within, fun keep off => (two.aside keep off).trans (one.aside keep off), one.adds.trans two.adds⟩

/-- **The first window is recorded within its flow.** -/
theorem _root_.DispatchProof.HostArm.Attempted.notes {SPRAY : Bool} {sel} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {h h' : image.HostState} {i : stage_index.HostStageSlot} {position : Usize}
    {g g' : image.FlowGeneratorState} {choice : Option (U64 × U64)} {nodes cursor sourced : U64}
    {plan : scalar.TcpSendPlan} {sent : TcpLedger.Table} {ready : Option event.PayloadId} {blank out : Children}
    (A : Attempted SPRAY x y node a flow scalar.tcp.Request.START h h' i position g g' choice nodes cursor sourced plan sent ready
      blank out) (sorted : TcpLedger.Ordered x.tcp_sent_segments.entries) (own : g.flow = flow) (counted : Counted sel g)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t)
    (sole : ∀ g1 ∈ h.generators.val, ∀ t1, g1.kind = .Tcp t1 → g1.flow = flow → t1.total_bytes = t.total_bytes) :
    Notes h.generators.val x.tcp_sent_segments y.tcp_sent_segments plan.packets.val := by
  obtain rfl : choice = none := by
    have := A.chooses
    simp only [scalar.tcp.Request.START, scalar.tcp.select] at this
    simpa using this.symm
  have flows : ∀ p ∈ plan.packets.deref.val, p.flow = flow := fun p mem => by
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem (show p ∈ plan.packets.val by simpa [alloc.vec.Vec.deref] using mem)
    exact ((TcpMade.prepared A.prepares).1.each i _ (List.getElem?_eq_getElem inside)).2.1
  obtain ⟨aside, order⟩ := TcpLedger.recorded_attempts sorted flows A.records
  have inside := TcpCounts.planned kind ((TcpCounts.counted_tcp kind).mp counted).1.within (fun _ _ is => by cases is) A.prepares
  rw [A.segments]
  refine ⟨fun _ => order, fun old g1 mem t1 kind1 => ?_, fun keep off => aside keep ?_, by simpa [alloc.vec.Vec.deref] using TcpLedger.recorded_adds A.records⟩
  · by_cases same' : g1.flow = flow
    · have total := sole g1 mem t1 kind1 same'
      refine TcpLedger.recorded_within (old g1 mem t1 kind1) (fun p is => ?_) A.records
      rw [total]
      exact inside p (by simpa [alloc.vec.Vec.deref] using is)
    · intro e mem' eq s is
      have was : e ∈ x.tcp_sent_segments.entries.filter fun e => decide (e.1 ≠ flow) := by
        rw [← aside (fun f => decide (f ≠ flow)) (by simp)]
        exact List.mem_filter.mpr ⟨mem', by simpa [eq] using same'⟩
      exact old g1 mem t1 kind1 e (List.mem_filter.mp was).1 eq s is
  · rw [← own]; exact off g (List.mem_of_getElem? A.generator) t kind

/-- **The table stays within the flows of the run.** -/
theorem Notes.segments {net : image.SimulationImage} {x : Completion.Rust} {l' : TcpLedger.Table} {ps : List image.PacketDescriptor} (still : Still net x)
    (single : Edges.Single net) {slot : Nat} {h : image.HostState} (host : (states x.hosts)[slot]? = some h)
    (N : Notes h.generators.val x.tcp_sent_segments l' ps) : Segments net l' := by
  have row : (senders x)[slot]? = some h.generators.val := by unfold senders; rw [List.getElem?_map, host]; rfl
  have within := N.within fun g mem t kind => by
    obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp mem
    exact still.sent.mine still row here kind
  have old : ∀ e ∈ l'.entries, (¬∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ e.1 = g.flow) → e ∈ x.tcp_sent_segments.entries := by
    classical
    intro e mem own
    have was : e ∈ x.tcp_sent_segments.entries.filter
        fun e => decide (¬∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ e.1 = g.flow) := by
      rw [← N.aside (fun f => decide (¬∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ f = g.flow)) fun g is t kind => by
        simp only [decide_eq_false_iff_not, not_not]; exact ⟨g, is, ⟨t, kind⟩, rfl⟩]
      exact List.mem_filter.mpr ⟨mem, by simpa using own⟩
    exact (List.mem_filter.mp was).1
  refine ⟨N.order still.sent.order, fun e mem s inside => ?_, fun e mem some' => ?_⟩
  swap
  · by_cases own : ∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ e.1 = g.flow
    · obtain ⟨g, is, _, eq⟩ := own
      obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp is
      obtain ⟨s, inS, g₀, inG, same, _⟩ := Edges.source still row here
      exact ⟨s, inS, g₀, inG, (congrArg Prod.fst same).trans eq.symm⟩
    · exact still.sent.sender e (old e mem own) some'
  by_cases own : ∃ g ∈ h.generators.val, (∃ t, g.kind = .Tcp t) ∧ e.1 = g.flow
  · obtain ⟨g, is, ⟨t, kind⟩, eq⟩ := own
    obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp is
    obtain ⟨full, ends⟩ := within g is t kind e mem eq s inside
    exact ⟨full, eq ▸ Edges.reaches still single row here kind ends⟩
  · exact still.sent.within e (old e mem own) s inside

end DispatchProof.TcpBurst
