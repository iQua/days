import Proof.Dispatch.TcpCounts
import Proof.Dispatch.Edges
import Proof.Dispatch.TcpLedger

/-! # Every planned TCP segment lies within its flow

A segment of `tcp::prepare` carries at least one byte and ends at most at the last byte of the
flow (`Inside`). A new segment has this from the sender's own test. A repeated segment has the
sequence number and the size that the table of sent segments records for it. -/

namespace DispatchProof.TcpCounts

open Aeneas Aeneas.Std Result RustTime
open Completion Sizes HostArm
open TcpLedger (Inside Within Logs)

private theorem pushed {total : U64} {ps qs : alloc.vec.Vec image.PacketDescriptor} {x : scalar.tcp.Source}
    {id : event.PayloadId} {sequence size : U64} {again : Bool} {p : image.PacketDescriptor}
    (all : ∀ q ∈ ps.val, Inside total q) (full : 1 ≤ size.val) (within : sequence.val + size.val ≤ total.val)
    (data : x.data id sequence size again = ok p) (run : alloc.vec.Vec.push ps p = ok qs) :
    ∀ q ∈ qs.val, Inside total q := by
  cases Completion.same data
  intro q mem
  rw [CollectiveProof.push_inv _ _ _ run] at mem
  rcases List.mem_append.mp mem with old | new
  · exact all q old
  · cases List.mem_singleton.mp new; exact ⟨full, _, rfl, within⟩

private theorem nonzero {size : U64} (h : ¬size = 0#u64) : 1 ≤ size.val :=
  Nat.pos_of_ne_zero fun zero => h (UScalar.eq_of_val_eq zero)

attribute [local irreducible] scalar.tcp.add core.result.Result.Insts.CoreOpsTry.branch

private theorem filling (x : scalar.tcp.Source) (total : U64) : ∀ sender cursor count bytes packets,
    sender.total_bytes = total → sender.next_sequence.val ≤ total.val → (∀ q ∈ packets.val, Inside total q) →
    Holds (scalar.tcp.fill_loop x sender cursor count bytes packets) fun res =>
      ∀ q ∈ res.2.2.2.2.2.val, Inside total q := by
  refine scalar.tcp.fill_loop.fixpoint_induct x
    (fun loop => ∀ sender cursor count bytes packets, sender.total_bytes = total → sender.next_sequence.val ≤ total.val →
      (∀ q ∈ packets.val, Inside total q) →
      Holds (loop sender cursor count bytes packets) fun res => ∀ q ∈ res.2.2.2.2.2.val, Inside total q) ?_ ?_
  · repeat' apply Aeneas.DspecInduction.curry_admissible
    repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
  · intro loop ih sender cursor count bytes packets same' within all
    subst same'
    unwind
    all_goals first
      | exact all
      | (have a := added ‹scalar.tcp.add _ sender.next_sequence _ = _› ‹_›
         have room := allowed within ‹scalar.tcp.allowance sender = ok _›
         have more := pushed all (nonzero ‹_›) room ‹x.data _ _ _ _ = _› ‹_›
         first
           | exact more
           | exact ih _ _ _ _ _ rfl (a ▸ room) more)

private theorem kept {reserved : Bool} {a b c : U64} {e : image.ScheduledEmission} {t : image.TcpGenerator}
    {ps : alloc.vec.Vec image.PacketDescriptor} {status : Result image.GeneratorStatus}
    {f : image.GeneratorStatus → image.ScheduledEmission} {y}
    (run : (if reserved = true then ok (a, b, e, c, t, ps)
      else do let gs ← status; ok (a, b, f gs, c, t, ps)) = ok y) : y.2.2.2.2.2 = ps := by
  split at run
  · cases Completion.same run; rfl
  · obtain ⟨_, _, run⟩ := Completion.bound run
    cases Completion.same run; rfl

/-- **Every segment that TCP plans lies within the flow**, if the recorded segment that it
    repeats does. -/
theorem planned {x : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {t : image.TcpGenerator}
    {cursor sourced cursor' sourced' : U64} {retry : Option (U64 × U64)} {fill reserved : Bool}
    {plan : scalar.TcpSendPlan} (kind : g.kind = .Tcp t) (within : t.next_sequence.val ≤ t.total_bytes.val)
    (again : ∀ at' size, retry = some (at', size) → 1 ≤ size.val ∧ at'.val + size.val ≤ t.total_bytes.val)
    (run : scalar.tcp.prepare x g cursor sourced retry fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    ∀ p ∈ plan.packets.val, Inside t.total_bytes p := by
  have none' : ∀ q ∈ (alloc.vec.Vec.new image.PacketDescriptor).val, Inside t.total_bytes q := fun _ mem => by simp at mem
  have all : Holds (scalar.tcp.prepare x g cursor sourced retry fill reserved) fun res =>
      ∀ plan, res.1 = .Ok plan → ∀ p ∈ plan.packets.val, Inside t.total_bytes p := by
    unfold scalar.tcp.prepare scalar.tcp.fill
    rw [kind]
    dsimp only
    unwind
    all_goals intro plan eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact none')
      | (cases eq; exact pushed none' (again _ _ rfl).1 (again _ _ rfl).2 ‹x.data _ _ _ _ = _› ‹_›)
      | (cases eq
         have full := fun same inside => filling x t.total_bytes _ _ _ _ _ same inside none' _
           ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _›
         rw [kept ‹_›]; exact full rfl within)
      | (cases eq
         have full := fun same inside => filling x t.total_bytes _ _ _ _ _ same inside
           (pushed none' (again _ _ rfl).1 (again _ _ rfl).2 ‹x.data _ _ _ _ = _› ‹_›) _
           ‹scalar.tcp.fill_loop _ _ _ _ _ _ = _›
         rw [kept ‹_›]; exact full rfl within)
  exact all _ run _ rfl

/-- A sender with the same fixed part is a TCP sender with as many bytes. -/
theorem same_total {g g' : image.FlowGeneratorState} {t : image.TcpGenerator} (fixed : fixedOf g' = fixedOf g)
    (kind : g.kind = .Tcp t) : ∃ t', g'.kind = .Tcp t' ∧ t'.total_bytes = t.total_bytes := by
  have eq := congrArg Prod.snd fixed
  simp only [fixedOf, kind] at eq
  cases now : g'.kind <;> rw [now] at eq <;> try cases eq
  rename_i t'
  exact ⟨t', rfl, (Transport.tcp.inj eq).2.2⟩

/-- `tcp::initial` accepts only the sender's next segment, in its place and with its size. -/
theorem started {node : event.NodeId} {now sourced sourced' : U64} {packet : image.PacketDescriptor}
    {header : image.TcpDataHeader} {g g' : image.FlowGeneratorState}
    (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) :
    ∃ t, g.kind = .Tcp t ∧ header.sequence = t.next_sequence ∧
      packet.size_bytes.val = min t.mss_bytes.val (t.total_bytes.val - t.next_sequence.val) := by
  have all : Holds (scalar.tcp.initial node now packet header g sourced) fun res => res.1 = .Ok () →
      ∃ t, g.kind = .Tcp t ∧ header.sequence = t.next_sequence ∧
      packet.size_bytes.val = min t.mss_bytes.val (t.total_bytes.val - t.next_sequence.val) := by
    unfold scalar.tcp.initial
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | (intro _
         have kind : g.kind = .Tcp _ := ‹_›
         exact ⟨_, kind, UScalar.eq_of_val_eq (by simpa using ‹¬(header.sequence != _) = true›),
           next ‹scalar.source.next_packet packet (image.TcpGenerator.mss_bytes _) _ _ = _› ‹_›⟩)
  exact all _ run rfl

private theorem equal {a b : image.GeneratorStatus} {other : Bool}
    (run : core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus a b = ok other)
    (same : ¬other = true) : a = b := by
  obtain ⟨equal, test, run⟩ := Completion.bound run
  cases Completion.same run
  cases Completion.same test
  cases a <;> cases b <;> first | rfl | exact absurd rfl same

/-- `tcp::initial` accepts only a sender with a scheduled packet. -/
theorem scheduled {node : event.NodeId} {now sourced sourced' : U64} {packet : image.PacketDescriptor}
    {header : image.TcpDataHeader} {g g' : image.FlowGeneratorState}
    (run : scalar.tcp.initial node now packet header g sourced = ok (.Ok (), g', sourced')) :
    g.next_emission.status = .Scheduled := by
  have all : Holds (scalar.tcp.initial node now packet header g sourced) fun res => res.1 = .Ok () →
      g.next_emission.status = .Scheduled := by
    unfold scalar.tcp.initial
    unwind
    all_goals first
      | (intro eq; cases eq; done)
      | (intro _
         exact equal ‹core.cmp.PartialEq.ne.trait_default _ _ _ = _› ‹_›)
  exact all _ run rfl

/-- **What a sender plans lies within its flow**, by its counters. `choice` is a segment of the
    table. -/
theorem plans {sel : Option roce_selective.HostSelectiveRoceState} {x : scalar.tcp.Source}
    {g g' : image.FlowGeneratorState} {t : image.TcpGenerator} {cursor sourced cursor' sourced' : U64}
    {l : TcpLedger.Table} {flow : event.FlowId} {ask : Option U64}
    {choice : Option (U64 × U64)} {fill reserved : Bool} {plan : scalar.TcpSendPlan} (counted : Counted sel g)
    (kind : g.kind = .Tcp t) (old : Within flow t.total_bytes l)
    (chooses : scalar.tcp.select TcpSend.ledger l flow ask = ok (.Ok choice))
    (run : scalar.tcp.prepare x g cursor sourced choice fill reserved = ok (.Ok plan, g', cursor', sourced')) :
    ∀ p ∈ plan.packets.val, Inside t.total_bytes p :=
  planned kind ((counted_tcp kind).mp counted).1.within
    (fun _ _ is => TcpLedger.select_within old (is ▸ chooses)) run

end DispatchProof.TcpCounts

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open TcpLedger (Within Logs)
open SwitchArm (factsOf)

/-- The recorded segments of a sender's flow are within it. -/
theorem Segments.mine {net : image.SimulationImage} {x : Completion.Rust} {l : TcpLedger.Table}
    (sent : Segments net l) (still : Still net x) {slot i : Nat} {gs : List image.FlowGeneratorState}
    {g : image.FlowGeneratorState} (host : (senders x)[slot]? = some gs) (here : gs[i]? = some g)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) : Within g.flow t.total_bytes l := fun e mem own s inside =>
  have ⟨full, ends⟩ := sent.within e mem s inside
  ⟨full, Edges.within still host here (own ▸ ends) kind⟩

/-- **The table stays within the flows**, after a call of one host. -/
theorem Segments.logs {net : image.SimulationImage} {x : Completion.Rust} {l' : TcpLedger.Table} (still : Still net x)
    (single : Edges.Single net) {slot : Nat} {h : image.HostState} (host : (states x.hosts)[slot]? = some h)
    {ps : List image.PacketDescriptor} (logs : Logs h x.tcp_sent_segments l' ps) : Segments net l' := by
  have row : (senders x)[slot]? = some h.generators.val := by unfold senders; rw [List.getElem?_map, host]; rfl
  rcases logs fun i g t here kind => still.sent.mine still row here kind with ⟨rfl, _⟩ |
    ⟨i, g, t, here, kind, aside, order, within, _⟩
  · exact still.sent
  · have old : ∀ e ∈ l'.entries, e.1 ≠ g.flow → e ∈ x.tcp_sent_segments.entries := by
      intro e mem own
      have was : e ∈ x.tcp_sent_segments.entries.filter fun e => decide (e.1 ≠ g.flow) := by
        rw [← aside (fun f => decide (f ≠ g.flow)) (by simp)]
        exact List.mem_filter.mpr ⟨mem, by simpa using own⟩
      exact (List.mem_filter.mp was).1
    refine ⟨order, fun e mem s inside => ?_, fun e mem some' => ?_⟩
    swap
    · by_cases own : e.1 = g.flow
      · obtain ⟨s, inS, g₀, inG, same, _⟩ := Edges.source still row here
        exact ⟨s, inS, g₀, inG, (congrArg Prod.fst same).trans own.symm⟩
      · exact still.sent.sender e (old e mem own) some'
    by_cases own : e.1 = g.flow
    · obtain ⟨full, ends⟩ := within e mem own s inside
      exact ⟨full, own ▸ Edges.reaches still single row here kind ends⟩
    · exact still.sent.within e (old e mem own) s inside

/-- **A new segment passes the validator's channel check**: it comes from a sender that is
    not done, has at least one byte and ends within the flow. -/
theorem Segments.fits {net : image.SimulationImage} {x : Completion.Rust} {l' : TcpLedger.Table} (still : Still net x)
    (single : Edges.Single net) {slot : Nat} {h : image.HostState} (host : (states x.hosts)[slot]? = some h)
    {ps : List image.PacketDescriptor} (logs : Logs h x.tcp_sent_segments l' ps) :
    ∀ p ∈ ps, Edges.Fits net (factsOf p) := by
  have row : (senders x)[slot]? = some h.generators.val := by unfold senders; rw [List.getElem?_map, host]; rfl
  intro p mem
  rcases logs fun i g t here kind => still.sent.mine still row here kind with ⟨_, rfl⟩ |
    ⟨i, g, t, here, kind, _, _, _, new⟩
  · cases mem
  · obtain ⟨flow, ⟨full, header, data, ends⟩, busy⟩ := new p mem
    refine Edges.fits_data still single row here busy flow ?_
    simp only [fixedOf, kind]
    exact Edges.tcp_new data full ends

end DispatchProof.HostArm
