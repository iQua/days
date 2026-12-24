import Proof.Dispatch.Facts
import Proof.Dispatch.Sizes

/-! # The shipped functions keep the packet boundaries

`Edge` (`Facts.lean`) is a place in a transfer where a packet starts or ends. A
RoCE, HPCC or Swift sender keeps its two sequence numbers at edges, and a RoCE or
HPCC receiver the next number that it expects. The lemmas here say this for each
shipped function, from its success alone. `Keeps` gives an arm the parts of
`Counted` and of `fixedOf` that it owes for the sender that it writes. -/

namespace DispatchProof.Edges

open Aeneas Aeneas.Std Result RustTime
open Sizes DaysExecutor
open HostArm
open SwitchArm (edgeOf factsOf)

/-- The next packet ends at an edge. -/
theorem _root_.DispatchProof.HostArm.Edge.next {mtu total n bytes : Nat} (edge : Edge mtu total n) (value : bytes = min mtu (total - n)) :
    Edge mtu total (n + bytes) := by
  subst value
  rcases Nat.le_total mtu (total - n) with full | last
  · rw [min_eq_left full]
    rcases edge with rfl | whole
    · left; omega
    · right; rw [Nat.add_mod_right, whole]
  · rw [min_eq_right last]
    rcases Nat.le_total n total with inside | past
    · left; omega
    · rw [Nat.sub_eq_zero_of_le past]; exact edge

theorem _root_.DispatchProof.HostArm.Edge.max {mtu total a b : Nat} (one : Edge mtu total a) (two : Edge mtu total b) :
    Edge mtu total (max a b) := by
  rcases Nat.le_total a b with le | le
  · rwa [max_eq_right le]
  · rwa [max_eq_left le]

/-- A packet that starts at an edge below the end has the size that the validator
    counts with, or more. -/
theorem _root_.DispatchProof.HostArm.Edge.least {mtu total n bytes : Nat} (edge : Edge mtu total n) (inside : n < total)
    (value : bytes = min mtu (total - n)) : Sizes.least total mtu ≤ bytes :=
  roce_least inside (edge.resolve_left (by omega)) value

private theorem ite {α : Type} {c : Prop} [Decidable c] {a b : Result α} {P : α → Prop}
    (yes : c → Holds a P) (no : ¬c → Holds b P) : Holds (if c then a else b) P := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- `unwind`, where `split` cannot see the condition of an `if`. -/
local macro "walk" : tactic => `(tactic| repeat' first
  | refine Holds.back fun _ => ?_
  | refine Holds.back' fun _ => ?_
  | refine ite (fun _ => ?_) (fun _ => ?_)
  | refine Holds.bind fun _ _ => ?_
  | refine Holds.pair ?_
  | exact Holds.fail
  | refine Holds.pure ?_
  | split)

private theorem sum {x y z : U64} (run : x + y = ok z) : z.val = x.val + y.val := by
  have value := UScalar.add_equiv x y
  rw [run] at value
  simp only [Result.match.ok] at value
  exact value.2.1

private theorem most {a b c : U64} (run : lift (core.cmp.impls.OrdU64.max a b) = ok c) :
    c.val = max a.val b.val := by
  cases Completion.same run
  exact core.cmp.impls.OrdU64.max_val a b

/-- What `if` returns has the property that both branches have. -/
private theorem either {b : Bool} {x y z : U64} {P : Nat → Prop} (run : (if b then ok x else ok y) = ok z)
    (one : P x.val) (two : P y.val) : P z.val := by
  split at run <;> (cases Completion.same run; assumption)

/-- A step that establishes `Q` for its value, and the rest of the call. -/
private theorem step {α β : Type} {m : Result α} {f : α → Result β} {Q : α → Prop} {P : β → Prop}
    (one : Holds m Q) (two : ∀ a, Q a → Holds (f a) P) : Holds (m >>= f) P :=
  Holds.bind fun a eq => two a (one a eq)

/-- What the edges of a sender depend on. `fixed` is its part of `fixedOf`. -/
structure Marks where
  fixed : Transport
  mtu : U64
  total : U64
  una : U64
  next : U64

def roce (r : image.RoceGenerator) : Marks :=
  ⟨.roce r.pacing_timer_payload r.pacer.mtu_bytes r.pacer.total_bytes, r.pacer.mtu_bytes, r.pacer.total_bytes, r.snd_una, r.next_psn⟩
def hpcc (q : hpcc.HpccGenerator) : Marks :=
  ⟨.hpcc q.pacing_timer_payload q.pacer.mtu_bytes q.int_wire_bytes q.pacer.total_bytes, q.pacer.mtu_bytes, q.pacer.total_bytes, q.snd_una, q.next_psn⟩
def swift (q : image.SwiftGenerator) : Marks :=
  ⟨.swift q.pacing_timer_payload q.mtu_bytes q.total_bytes q.min_cwnd_q16 q.max_cwnd_packets q.flow_scale_ns,
    q.mtu_bytes, q.total_bytes, q.snd_una, q.next_psn⟩

/-- A place in the transfer. -/
abbrev Marks.edge (m : Marks) (n : Nat) : Prop := Edge m.mtu.val m.total.val n

/-- **The sequence numbers of a sender are edges.** -/
structure Marks.Whole (m : Marks) : Prop where
  una : m.edge m.una.val
  next : m.edge m.next.val

/-- **The same transfer, and the sequence numbers are edges again.** -/
structure Keeps (m m' : Marks) : Prop where
  fixed : m'.fixed = m.fixed
  /-- The next packet is not below the acknowledged data. -/
  order : m.una.val ≤ m.next.val → m'.una.val ≤ m'.next.val
  mtu : m'.mtu = m.mtu
  total : m'.total = m.total
  whole : m'.Whole

private theorem Marks.Whole.keeps {m : Marks} (whole : m.Whole) : Keeps m m := ⟨rfl, id, rfl, rfl, whole⟩

/-- An acknowledgment at an edge moves both numbers to edges. -/
private theorem Marks.Whole.acked {m : Marks} (whole : m.Whole) {ack una next next' : U64} {nack : Bool}
    (edge : m.edge ack.val) (one : lift (core.cmp.impls.OrdU64.max m.una ack) = ok una)
    (two : lift (core.cmp.impls.OrdU64.max m.next una) = ok next)
    (pick : (if nack then ok una else ok next) = ok next') : Keeps m ⟨m.fixed, m.mtu, m.total, una, next'⟩ := by
  have una' : m.edge una.val := most one ▸ whole.una.max edge
  have next' : m.edge next.val := most two ▸ whole.next.max una'
  have up : una.val ≤ next.val := most two ▸ le_max_right _ _
  exact ⟨rfl, fun _ => either (P := (una.val ≤ ·)) pick (Nat.le_refl _) up, rfl, rfl, una',
    either (P := m.edge) pick una' next'⟩

/-- A packet of the transfer moves the next number to its end. -/
private theorem Marks.Whole.sent {m : Marks} (whole : m.Whole) {size next : U64}
    (value : size.val = min m.mtu.val (m.total.val - m.next.val)) (moved : m.next + size = ok next) :
    Keeps m ⟨m.fixed, m.mtu, m.total, m.una, next⟩ :=
  ⟨rfl, fun order => (order.trans (Nat.le_add_right _ _)).trans (sum moved).ge, rfl, rfl, whole.una,
    sum moved ▸ whole.next.next value⟩

/-- A timeout goes back to the acknowledged number. -/
private theorem Marks.Whole.back {m : Marks} (whole : m.Whole) : Keeps m ⟨m.fixed, m.mtu, m.total, m.una, m.una⟩ :=
  ⟨rfl, fun _ => Nat.le_refl _, rfl, rfl, whole.una, whole.una⟩

/-! ## Go-back-N -/

private theorem roce_restart {g : image.FlowGeneratorState} {r : image.RoceGenerator} {now stop : U64}
    {back : Bool} : Holds (scalar.restart_roce_pacer g r now stop back) fun res => roce res.2.2 = roce r := by
  unfold scalar.restart_roce_pacer
  dsimp only [core.mem.replace, uncurry]
  walk
  all_goals rfl

private theorem roce_recheck {g : image.FlowGeneratorState} {r : image.RoceGenerator} {now stop : U64} :
    Holds (scalar.recheck_window_park_due g r now stop) fun res => roce res.2.2 = roce r := by
  unfold scalar.recheck_window_park_due
  unwind
  all_goals rfl

private theorem roce_reschedule {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {flow : event.FlowId} {sent : Option roce.RoceEmission} {now stop : U64} :
    Holds (scalar.qp.reschedule g r flow sent now stop) fun res => roce res.2.2 = roce r := by
  unfold scalar.qp.reschedule
  dsimp only
  walk
  all_goals rfl

private theorem roce_send {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {next sourced count now : U64} {node : event.NodeId} {flow : event.FlowId} (whole : (roce r).Whole) :
    Holds (scalar.qp.send g r next sourced node count now flow) fun res => Keeps (roce r) (roce res.2.2.1) := by
  unfold scalar.qp.send
  unwind
  all_goals first
    | exact whole.keeps
    | exact whole.sent (packet_size ‹roce.packet_size _ _ = _›) ‹r.next_psn + _ = ok _›

private theorem roce_acknowledge {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {packet : image.PacketDescriptor} {ack now stop : U64} {nack : Bool} (whole : (roce r).Whole)
    (edge : (roce r).edge ack.val) :
    Holds (scalar.qp.acknowledge g r packet ack nack now stop) fun res => Keeps (roce r) (roce res.2.2) := by
  unfold scalar.qp.acknowledge
  walk
  all_goals first
    | exact whole.keeps
    | exact whole.acked edge ‹lift (core.cmp.impls.OrdU64.max r.snd_una _) = ok _›
        ‹lift (core.cmp.impls.OrdU64.max r.next_psn _) = ok _› ‹(if nack then ok _ else ok _) = ok _›
    | (have same := roce_restart _ ‹scalar.restart_roce_pacer _ _ _ _ _ = ok _›
       rw [same]
       exact whole.acked edge ‹lift (core.cmp.impls.OrdU64.max r.snd_una _) = ok _›
         ‹lift (core.cmp.impls.OrdU64.max r.next_psn _) = ok _› ‹(if nack then ok _ else ok _) = ok _›)

/-- **Pacing keeps the edges.** -/
theorem roce_pace {T : Type} {cls : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {next sourced count stop : U64}
    {node : event.NodeId} {flow : event.FlowId} {parent : event.Event} {priority : T} (whole : (roce r).Whole) :
    Holds (scalar.qp.pace cls g r next sourced node count parent flow stop priority) fun res =>
      Keeps (roce r) (roce res.2.2.1) := by
  unfold scalar.qp.pace
  unwind
  all_goals first
    | exact whole.keeps
    | exact roce_send whole _ ‹scalar.qp.send _ _ _ _ _ _ _ _ = ok _›
    | (rw [roce_reschedule _ ‹scalar.qp.reschedule _ _ _ _ _ _ = ok _›]; exact whole.keeps)
    | (rw [roce_reschedule _ ‹scalar.qp.reschedule _ _ _ _ _ _ = ok _›]
       exact roce_send whole _ ‹scalar.qp.send _ _ _ _ _ _ _ _ = ok _›)

/-- **A timeout keeps the edges.** -/
theorem roce_timeout {g : image.FlowGeneratorState} {r : image.RoceGenerator} {flow : event.FlowId}
    {now stop : U64} (whole : (roce r).Whole) :
    Holds (scalar.qp.timeout g r flow now stop) fun res => Keeps (roce r) (roce res.2.2) := by
  unfold scalar.qp.timeout
  unwind
  all_goals first
    | exact whole.back
    | (rw [roce_restart _ ‹scalar.restart_roce_pacer _ _ _ _ _ = ok _›]; exact whole.back)

/-- **An ACK or NACK at an edge keeps the edges.** -/
theorem roce_feedback {g : image.FlowGeneratorState} {r : image.RoceGenerator} {node : event.NodeId}
    {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack full : Bool}
    {stop : U64} (whole : (roce r).Whole) (edge : (roce r).edge header.acknowledgment.val) :
    Holds (scalar.qp.feedback g r node parent packet header nack stop full) fun res =>
      Keeps (roce r) (roce res.2.2) := by
  unfold scalar.qp.feedback
  refine Holds.bind fun _ _ => Holds.pair (Holds.bind fun _ _ => ?_)
  refine step (roce_acknowledge (r := { r with controller := _ }) whole edge) fun acked keeps => ?_
  change Keeps (roce r) (roce acked.2.2) at keeps
  refine Holds.pair (Holds.pair (Holds.bind fun _ _ => ?_))
  split; swap
  · exact Holds.back fun _ => Holds.pure keeps
  refine step (Q := fun x => roce x.2.1 = roce acked.2.2) (by unwind <;> rfl) fun x same => ?_
  rw [← same] at keeps
  refine Holds.pair (Holds.pair (step (Q := fun y => roce y.1 = roce x.2.1) (by unwind <;> rfl) fun y same => ?_))
  rw [← same] at keeps
  refine Holds.pair (step (Q := fun z => roce z.1 = roce y.1) (by unwind <;> rfl) fun z same => ?_)
  rw [← same] at keeps
  refine Holds.pair (step (Q := fun w => roce w.2.1 = roce z.1) ?_ fun w same => ?_)
  · split
    · refine Holds.bind fun _ _ => Holds.pair (Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.bind fun _ _ => ?_)
      refine step (Q := fun v => roce v.2.1 = roce z.1) ?_ fun v same => Holds.pair (Holds.pair (Holds.pure same))
      unwind
      all_goals first
        | rfl
        | (have same := roce_recheck _ ‹scalar.recheck_window_park_due _ _ _ _ = ok _›
           exact same)
    · exact Holds.pure rfl
  rw [← same] at keeps
  unwind
  all_goals exact keeps

/-- `roce_feedback` in terms of the numbers themselves. -/
theorem acks_at_edges {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {node : event.NodeId}
    {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack full : Bool}
    {stop : U64} {v} (run : scalar.qp.feedback g r node parent packet header nack stop full = ok (v, g', r'))
    (una : (roce r).edge r.snd_una.val) (next : (roce r).edge r.next_psn.val)
    (edge : (roce r).edge header.acknowledgment.val) :
    (roce r).edge r'.snd_una.val ∧ (roce r).edge r'.next_psn.val ∧
      (r.snd_una.val ≤ r.next_psn.val → r'.snd_una.val ≤ r'.next_psn.val) := by
  have keeps := roce_feedback (r := r) ⟨una, next⟩ edge _ run
  have one := keeps.whole.una
  have two := keeps.whole.next
  rw [Marks.edge, keeps.mtu, keeps.total] at one two
  exact ⟨one, two, keeps.order⟩

/-! ## The receiver of a queue pair

HPCC has the receiver of RoCE. -/

/-- **The same receiver, and it expects a packet boundary again.** -/
structure Awaits (mtu total : Nat) (r r' : image.RoceReceiverState) : Prop where
  flow : r'.flow = r.flow
  size : r'.ack_size_bytes = r.ack_size_bytes
  edge : Edge mtu total r'.expected_psn.val

/-- The receiver keeps its flow and the size of its answers. It expects the same byte as
    before, or the one after the packet. -/
theorem roce_receive {r r' : image.RoceReceiverState} {psn bytes now : U64} {out : roce.RoceReceiverAction}
    (run : roce.receive r psn bytes now = ok (out, r')) :
    (r'.flow = r.flow ∧ r'.ack_size_bytes = r.ack_size_bytes) ∧
      ∀ P : Nat → Prop, P r.expected_psn.val → P (psn.val + bytes.val) → P r'.expected_psn.val := by
  have all : Holds (roce.receive r psn bytes now) fun res =>
      (res.2.flow = r.flow ∧ res.2.ack_size_bytes = r.ack_size_bytes) ∧
        ∀ P : Nat → Prop, P r.expected_psn.val → P (psn.val + bytes.val) → P res.2.expected_psn.val := by
    unfold roce.receive
    refine step (Q := fun moved => ∀ P : Nat → Prop, P r.expected_psn.val →
      P (psn.val + bytes.val) → P moved.1.val) ?_ fun moved edge => ?_
    · unwind
      all_goals intro P whole packet
      all_goals first
        | exact whole
        | (have here := ‹psn = r.expected_psn›
           rw [sum ‹r.expected_psn + bytes = ok _›, ← here]
           exact packet)
    unwind
    all_goals exact ⟨⟨rfl, rfl⟩, edge⟩
  exact all _ run

private theorem receive {r : image.RoceReceiverState} {psn bytes now : U64} {mtu total : Nat}
    (whole : Edge mtu total r.expected_psn.val) (packet : Edge mtu total (psn.val + bytes.val)) :
    Holds (roce.receive r psn bytes now) fun res => Awaits mtu total r res.2 := fun _ run =>
  have ⟨⟨flow, size⟩, edge⟩ := roce_receive run
  ⟨flow, size, edge (Edge mtu total) whole packet⟩

/-- **RoCE data that ends at an edge keeps the edge of the receiver.** -/
theorem roce_arrive {r : image.RoceReceiverState} {packet : image.PacketDescriptor}
    {header : image.RoceDataHeader} {now : U64} {mtu total : Nat} (whole : Edge mtu total r.expected_psn.val)
    (kind : packet.kind = .RoceData header) (ends : ∀ n, edgeOf packet = some n → Edge mtu total n) :
    Holds (scalar.qp.arrive r packet header now) fun res => Awaits mtu total r res.2 := by
  unfold scalar.qp.arrive
  unwind
  all_goals first
    | exact ⟨rfl, rfl, whole⟩
    | exact receive (psn := header.psn) (bytes := packet.size_bytes) whole (ends _ (by simp [edgeOf, kind])) _
        ‹roce.receive _ _ _ _ = ok _›

/-- **An ACK or NACK acknowledges what the receiver expects.** -/
theorem roce_answer {node : event.NodeId} {count received next sourced received' next' sourced' : U64}
    {key : event.EventKey} {packet : image.PacketDescriptor} {header : image.RoceDataHeader}
    {r : image.RoceReceiverState} {arrival : scalar.qp.Arrival} {idle pending pending' ready : Bool}
    {f : scalar.qp.Feedback} {record : mechanism_trace.MechanismTransitionRecord}
    (run : scalar.qp.answer node count key packet header r arrival received next sourced idle pending =
      ok (.Ok (some f, ready, record), received', next', sourced', pending')) :
    f.frontier = r.expected_psn := by
  have mapped {ids : Option event.PayloadId} {ce : Bool} {f : scalar.qp.Feedback}
      (run : core.option.Option.map
        scalar.qp.answer.closure_2.Insts.CoreOpsFunctionFnOnceTuplePayloadIdFeedback ids
          (r, arrival.action, ce) = ok (some f)) : f.frontier = r.expected_psn := by
    cases ids with
    | none => cases Completion.same run
    | some id =>
      obtain ⟨made, call, run⟩ := Completion.bound run
      cases Completion.same run
      obtain ⟨_, _, call⟩ := Completion.bound call
      cases Completion.same call; rfl
  have all : Holds (scalar.qp.answer node count key packet header r arrival received next sourced
      idle pending) fun res => ∀ f ready record, res.1 = .Ok (some f, ready, record) →
        f.frontier = r.expected_psn := by
    unfold scalar.qp.answer
    unwind
    all_goals intro f ready record eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact mapped ‹_›)
  exact all _ run _ _ _ rfl

theorem roce_reply {packet made : image.PacketDescriptor} {d : image.RoceDataHeader}
    {f : scalar.qp.Feedback} (run : scalar.qp.reply packet d f = ok (.Ok made)) :
    made.flow = packet.flow ∧ edgeOf made = some f.frontier.val := by
  have all : Holds (scalar.qp.reply packet d f) fun res =>
      ∀ made, res = .Ok made → made.flow = packet.flow ∧ edgeOf made = some f.frontier.val := by
    unfold scalar.qp.reply
    unwind
    all_goals intro made eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact ⟨rfl, rfl⟩)
  exact all _ run _ rfl

/-! ## HPCC -/

private theorem hpcc_restart {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now stop : U64}
    {back : Bool} : Holds (scalar.hpcc.restart_pacer g q now stop back) fun res => hpcc res.2.2 = hpcc q := by
  unfold scalar.hpcc.restart_pacer
  unwind
  all_goals rfl

private theorem hpcc_reschedule {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {sent : Bool}
    {now stop : U64} {flow : event.FlowId} :
    Holds (scalar.hpcc.pace_reschedule g q sent now flow stop) fun res => hpcc res.2.2 = hpcc q := by
  unfold scalar.hpcc.pace_reschedule
  unwind
  all_goals rfl

private theorem hpcc_resume {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {moved : Bool}
    {now stop : U64} : Holds (scalar.hpcc.feedback_resume g q moved now stop) fun res => hpcc res.2.2 = hpcc q := by
  unfold scalar.hpcc.feedback_resume
  unwind
  all_goals first
    | rfl
    | exact hpcc_restart

private theorem hpcc_control {q : hpcc.HpccGenerator} {history : alloc.vec.Vec hpcc.HpccHistoryEntry}
    {links : Slice (event.LinkId × U64)} {hops : Slice hpcc.HpccIntHop} {packet : image.PacketDescriptor}
    {ack before : U64} :
    Holds (scalar.hpcc.feedback_control q history links hops packet ack before) fun res => hpcc res.2.1 = hpcc q := by
  unfold scalar.hpcc.feedback_control
  unwind
  all_goals first
    | rfl
    | (have applied := ‹hpcc.HpccGenerator.apply_control_state _ _ = ok _›
       cases Completion.same applied
       rfl)

private theorem hpcc_emit {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator}
    {next sourced count now : U64} {node : event.NodeId} {flow : event.FlowId} (whole : (hpcc q).Whole) :
    Holds (scalar.hpcc.pace_emit g q next sourced node count now flow) fun res =>
      Keeps (hpcc q) (hpcc res.2.2.1) := by
  unfold scalar.hpcc.pace_emit
  unwind
  all_goals first
    | exact whole.keeps
    | exact whole.sent (hpcc_payload ‹hpcc.packet_payload_bytes _ _ _ = ok _›) ‹q.next_psn + _ = ok _›

private theorem hpcc_advance {bytes ack now : U64} {q : hpcc.HpccGenerator} {flow : event.FlowId} {nack : Bool}
    (whole : (hpcc q).Whole) (edge : (hpcc q).edge ack.val) :
    Holds (scalar.hpcc.feedback_advance bytes q flow ack nack now) fun res => Keeps (hpcc q) (hpcc res.2) := by
  unfold scalar.hpcc.feedback_advance
  unwind
  all_goals first
    | exact whole.keeps
    | exact whole.acked edge ‹lift (core.cmp.impls.OrdU64.max q.snd_una _) = ok _›
        ‹lift (core.cmp.impls.OrdU64.max q.next_psn _) = ok _› ‹(if nack then ok _ else ok _) = ok _›

/-- **Pacing keeps the edges.** -/
theorem hpcc_pace {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {next sourced count stop : U64}
    {node : event.NodeId} {flow : event.FlowId} {parent : event.Event} (whole : (hpcc q).Whole) :
    Holds (scalar.hpcc.pace g q next sourced node count parent flow stop) fun res =>
      Keeps (hpcc q) (hpcc res.2.2.1) := by
  unfold scalar.hpcc.pace
  unwind
  all_goals first
    | exact whole.keeps
    | exact hpcc_emit whole _ ‹scalar.hpcc.pace_emit _ _ _ _ _ _ _ _ = ok _›
    | (rw [hpcc_reschedule _ ‹scalar.hpcc.pace_reschedule _ _ _ _ _ _ = ok _›]
       exact hpcc_emit whole _ ‹scalar.hpcc.pace_emit _ _ _ _ _ _ _ _ = ok _›)

/-- **A timeout keeps the edges.** -/
theorem hpcc_timeout {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {flow : event.FlowId}
    {now stop : U64} (whole : (hpcc q).Whole) :
    Holds (scalar.hpcc.timeout g q flow now stop) fun res => Keeps (hpcc q) (hpcc res.2.2) := by
  unfold scalar.hpcc.timeout
  unwind
  all_goals first
    | exact whole.back
    | (rw [hpcc_restart _ ‹scalar.hpcc.restart_pacer _ _ _ _ _ = ok _›]; exact whole.back)

/-- **An ACK or NACK at an edge keeps the edges.** -/
theorem hpcc_feedback {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator}
    {history : alloc.vec.Vec hpcc.HpccHistoryEntry} {links : Slice (event.LinkId × U64)}
    {hops : Slice hpcc.HpccIntHop} {packet : image.PacketDescriptor} {header : image.RoceAckHeader}
    {nack : Bool} {now stop : U64} (whole : (hpcc q).Whole) (edge : (hpcc q).edge header.acknowledgment.val) :
    Holds (scalar.hpcc.feedback g q history links hops packet header nack now stop) fun res =>
      Keeps (hpcc q) (hpcc res.2.2.1) := by
  unfold scalar.hpcc.feedback
  split
  · exact Holds.pure whole.keeps
  refine step (hpcc_advance whole edge) fun one keeps => Holds.pair (Holds.bind fun _ _ => ?_)
  split; swap
  · exact Holds.back fun _ => Holds.pure keeps
  refine Holds.pair (Holds.pair (step hpcc_control fun two same => Holds.pair (Holds.pair (Holds.bind fun _ _ => ?_))))
  rw [← same] at keeps
  split; swap
  · exact Holds.back fun _ => Holds.pure keeps
  refine step hpcc_resume fun three same => ?_
  rw [← same] at keeps
  unwind
  all_goals exact keeps

/-- **HPCC data that ends at an edge keeps the edge of the receiver**, and the reply
    acknowledges what the receiver expects then. -/
theorem hpcc_receive {node : event.NodeId} {count now received next sourced : U64} {r : image.RoceReceiverState}
    {packet : image.PacketDescriptor} {header : hpcc.HpccDataHeader} {idle pending : Bool} {mtu total : Nat}
    (whole : Edge mtu total r.expected_psn.val) (kind : packet.kind = .HpccData header)
    (ends : ∀ n, edgeOf packet = some n → Edge mtu total n) :
    Holds (scalar.hpcc.receive_data node count r packet header now received next sourced idle pending)
      fun res => Awaits mtu total r res.2.1 ∧ ∀ s made, res.1 = .Ok s → s.feedback = some made →
        made.flow = packet.flow ∧ edgeOf made = some res.2.1.expected_psn.val := by
  unfold scalar.hpcc.receive_data
  unwind
  all_goals first
    | exact ⟨⟨rfl, rfl, whole⟩, fun _ _ eq => by simp at eq⟩
    | (have size := Completion.same ‹lift (core.convert.num.FromU64U32.from header.payload_bytes) = ok _›
       refine ⟨receive (psn := header.psn) (bytes := _) whole (ends _ ?_) _ ‹roce.receive _ _ _ _ = ok _›,
         fun s made eq has => ?_⟩
       · rw [← size]; simp [edgeOf, kind]
       · first
           | (simp at eq; done)
           | (cases eq; simp at has; done)
           | (cases eq; cases has; exact ⟨rfl, rfl⟩))

/-- **An HPCC reply acknowledges what the receiver expects**, for any packet. -/
theorem hpcc_reply {node : event.NodeId} {count now received next sourced received' next' sourced' : U64}
    {r r' : image.RoceReceiverState} {packet made : image.PacketDescriptor} {header : hpcc.HpccDataHeader}
    {idle pending pending' : Bool} {s : scalar.hpcc.ReceiverStep} (kind : packet.kind = .HpccData header)
    (run : scalar.hpcc.receive_data node count r packet header now received next sourced idle pending =
      ok (.Ok s, r', received', next', sourced', pending')) (has : s.feedback = some made) :
    edgeOf made = some r'.expected_psn.val :=
  -- With packets of one byte every place is an edge.
  ((hpcc_receive (mtu := 1) (total := 0) (.inr (Nat.mod_one _)) kind fun _ _ => .inr (Nat.mod_one _)) _ run |>.2 s made rfl has).2

/-! ## Swift

A Swift sender refuses an acknowledgment that is not at an edge, so its feedback
needs no fact about the packet. -/

private theorem swift_aligned {mtu total pos : U64} (run : swift.aligned mtu total pos = ok true) :
    Edge mtu.val total.val pos.val := by
  have all : Holds (swift.aligned mtu total pos) fun res => res = true → Edge mtu.val total.val pos.val := by
    unfold swift.aligned
    unwind
    all_goals intro yes
    all_goals first
      | exact absurd yes (by decide)
      | exact Or.inl (congrArg _ ‹pos = total›)
      | (obtain ⟨rest, eq, value⟩ := Protocols.success (U64.rem_spec pos (y := mtu) (by scalar_tac))
         right
         have zero := congrArg UScalar.val (of_decide_eq_true yes)
         exact (value.symm.trans (congrArg UScalar.val (Completion.same
           (eq.symm.trans ‹pos % mtu = ok _›)))).trans zero)
  exact all _ run rfl

private theorem swift_schedule {q : image.SwiftGenerator} {tick now stop : U64} {st : image.GeneratorStatus} :
    Holds (swift.maybe_schedule_pace q tick st now stop) fun res => swift res.2.1 = swift q := by
  unfold swift.maybe_schedule_pace
  unwind
  all_goals rfl

private theorem swift_windows {q : image.SwiftGenerator} {table : swift.SwiftScaleTable}
    {kind : swift.SwiftFeedbackKind} {sample : swift.SwiftFeedbackSample} {now acked : U64} :
    Holds (swift.apply_feedback_windows q table kind sample now acked) fun res => swift res.2 = swift q := by
  unfold swift.apply_feedback_windows
  unwind
  all_goals rfl

private theorem swift_frontier {q : image.SwiftGenerator} {bytes ack now : U64}
    {kind : swift.SwiftFeedbackKind} {sample : swift.SwiftFeedbackSample} (whole : (swift q).Whole)
    (edge : (swift q).edge ack.val) :
    Holds (swift.apply_feedback_frontier q bytes kind ack sample now) fun res => Keeps (swift q) (swift res.2) := by
  unfold swift.apply_feedback_frontier
  refine Holds.bind fun _ _ => Holds.pair (Holds.pair (Holds.bind fun _ _ => ?_))
  refine step (Q := fun una => (swift q).edge una.val) (by unwind; exacts [edge, whole.una]) fun una here => ?_
  refine Holds.bind fun _ _ => Holds.bind fun _ _ => ?_
  refine step (Q := fun both => (swift q).edge both.1.val ∧ (swift q).edge both.2.val ∧
      (q.snd_una.val ≤ q.next_psn.val → both.2.val ≤ both.1.val)) ?_ fun _ edges => Holds.pair ?_
  · unwind
    all_goals first
      | exact ⟨whole.next, whole.una, id⟩
      | (have picked := ‹(if _ then ok una else _) = ok _›
         split at picked
         · cases Completion.same picked; exact ⟨here, here, fun _ => Nat.le_refl _⟩
         · split at picked <;> cases Completion.same picked
           · exact ⟨here, here, fun _ => Nat.le_refl _⟩
           · exact ⟨whole.next, here, fun _ =>
               Nat.le_of_not_lt fun less => ‹¬q.next_psn < una› ((UScalar.lt_equiv _ _).mpr less)⟩)
  unwind
  all_goals exact ⟨rfl, edges.2.2, rfl, rfl, edges.2.1, edges.1⟩

private theorem swift_header {q : image.SwiftGenerator} {bytes now : U64} {header : image.SwiftAckHeader} :
    Holds (swift.validate_feedback_header q bytes header now) fun res =>
      ∀ sample, res = .Ok sample → (swift q).edge header.acknowledgment.val := by
  unfold swift.validate_feedback_header
  unwind
  all_goals intro _ has
  all_goals first
    | (cases has; done)
    | (rename_i answer aligned yes _ _ _
       subst yes
       exact swift_aligned aligned)

/-- **Every ACK or NACK that a Swift sender accepts keeps the edges.** -/
theorem swift_feedback {node : event.NodeId} {parent : event.Event} {packet : image.PacketDescriptor}
    {kind : swift.SwiftFeedbackKind} {header : image.SwiftAckHeader} {stop : U64} {full : Bool}
    {table : swift.SwiftScaleTable} {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    (whole : (swift q).Whole) :
    Holds (scalar.swift.feedback node parent packet kind header stop full table g q) fun res =>
      Keeps (swift q) (swift res.2.2) := by
  have all : Holds (swift.on_feedback q g.bytes_emitted g.next_emission.departure_time_ns g.next_emission.status
      table kind header stop parent.key.time_ns) fun res => Keeps (swift q) (swift res.2.1) := by
    unfold swift.on_feedback
    refine step swift_header fun checked edge => Holds.bind fun flow eq => ?_
    split; swap
    · exact Holds.back fun _ => Holds.pure whole.keeps
    have edge := edge _ (went eq)
    split
    · exact Holds.pure whole.keeps
    split
    · exact Holds.pure whole.keeps
    refine step (swift_frontier whole edge) fun one keeps => Holds.pair (Holds.bind fun _ _ => ?_)
    split; swap
    · exact Holds.back fun _ => Holds.pure keeps
    split
    · exact Holds.pure keeps
    refine step swift_windows fun two same => Holds.pair (Holds.bind fun _ _ => ?_)
    rw [← same] at keeps
    split; swap
    · exact Holds.back fun _ => Holds.pure keeps
    refine step swift_schedule fun three same => ?_
    rw [← same] at keeps
    unwind
    all_goals exact keeps
  unfold scalar.swift.feedback
  refine Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.bind fun _ _ => ?_
  split; swap
  · exact Holds.back fun _ => Holds.pure whole.keeps
  refine step all fun one keeps => ?_
  unwind
  all_goals exact keeps

/-- **A timeout keeps the edges.** -/
theorem swift_timeout {node : event.NodeId} {parent : event.Event} {flow : event.FlowId} {stop : U64}
    {full : Bool} {g : image.FlowGeneratorState} {q : image.SwiftGenerator} (whole : (swift q).Whole) :
    Holds (scalar.swift.timeout node parent flow stop full g q) fun res => Keeps (swift q) (swift res.2.2) := by
  have all : Holds (swift.on_timeout q g.bytes_emitted g.next_emission.departure_time_ns g.next_emission.status
      stop parent.key.time_ns) fun res => Keeps (swift q) (swift res.2.1) := by
    unfold swift.on_timeout
    unwind
    all_goals first
      | exact whole.keeps
      | (rw [swift_schedule _ ‹swift.maybe_schedule_pace _ _ _ _ _ = ok _›]; exact whole.back)
  unfold scalar.swift.timeout
  refine step all fun one keeps => ?_
  unwind
  all_goals exact keeps

private theorem swift_emit {q : image.SwiftGenerator} {bytes count tick stop now : U64}
    {st : image.GeneratorStatus} (whole : (swift q).Whole) :
    Holds (swift.emit_paced_packet q bytes count tick st stop now) fun res => Keeps (swift q) (swift res.2.1) := by
  unfold swift.emit_paced_packet
  refine Holds.bind fun size sized => Holds.bind fun next moved => ?_
  have keeps := whole.sent (swift_size sized) moved
  unwind
  all_goals first
    | exact whole.keeps
    | (rw [swift_schedule _ ‹swift.maybe_schedule_pace _ _ _ _ _ = ok _›]; exact keeps)

attribute [local irreducible] swift.emit_paced_packet in
/-- **Pacing keeps the edges.** -/
theorem swift_pace {node : event.NodeId} {nodes stop seq sourced : U64} {parent : event.Event}
    {flow : event.FlowId} {full blocked : Bool} {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    (whole : (swift q).Whole) :
    Holds (scalar.swift.pace node nodes parent flow stop full blocked g q seq sourced) fun res =>
      Keeps (swift q) (swift res.2.2.1) := by
  have all : Holds (swift.on_pace q g.bytes_emitted g.packets_emitted g.next_emission.departure_time_ns
      g.next_emission.status stop parent.key.time_ns blocked) fun res => Keeps (swift q) (swift res.2.1) := by
    unfold swift.on_pace
    unwind
    all_goals first
      | exact whole.keeps
      | exact swift_emit (q := { q with pacer_armed := _ }) whole
  unfold scalar.swift.pace
  refine step all fun one keeps => ?_
  unwind
  all_goals exact keeps

/-! ## From `Counted` and back

`roce_tally`, `hpcc_tally` and `swift_whole` read what a sender has. `Keeps` renews it,
and `roce_counted`, `hpcc_counted` and `swift_counted` give `Counted` back. -/

/-- What `Counted` says of a sender whose two numbers are `m`. -/
structure Tally (done : Prop) (sent : Nat) (m : Marks) : Prop where
  counts : HostArm.Counts done sent m.una.val m.total.val
  whole : m.Whole
  order : m.una.val ≤ m.next.val

theorem Tally.keeps {done done' : Prop} {sent sent' : Nat} {m m' : Marks} (old : Tally done sent m)
    (keeps : Keeps m m') (counts : HostArm.Counts done' sent' m'.una.val m'.total.val) : Tally done' sent' m' :=
  ⟨counts, keeps.whole, keeps.order old.order⟩

/-- **A sender that is done has nothing to send.** -/
theorem Tally.busy {done : Prop} {sent : Nat} {m : Marks} (tally : Tally done sent m)
    (more : m.next.val < m.total.val) : ¬done := fun idle =>
  absurd (tally.counts.all idle) (Nat.not_le.mpr (tally.order.trans_lt more))

section Counted

variable {selective : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}

theorem roce_tally {r : image.RoceGenerator} (counted : HostArm.Counted selective g) (kind : g.kind = .Roce r)
    {back} (plain : scalar.selective.find_sender_mut selective g.flow = ok (none, back)) :
    Tally (Idle g) g.bytes_emitted.val (roce r) := by
  unfold HostArm.Counted at counted
  rw [kind] at counted
  obtain ⟨counts, una, next, order⟩ := counted.1 back plain
  exact ⟨counts, ⟨una, next⟩, order⟩

theorem roce_counted {r : image.RoceGenerator} (tally : Tally (Idle g) g.bytes_emitted.val (roce r))
    (kind : g.kind = .Roce r) {back} (plain : scalar.selective.find_sender_mut selective g.flow = ok (none, back)) :
    HostArm.Counted selective g := by
  unfold HostArm.Counted
  rw [kind]
  refine ⟨fun _ _ => ⟨tally.counts, tally.whole.una, tally.whole.next, tally.order⟩, fun s _ found => ?_⟩
  rw [plain] at found
  cases Completion.same found

theorem hpcc_tally {q : hpcc.HpccGenerator} (counted : HostArm.Counted selective g) (kind : g.kind = .Hpcc q) :
    Tally (Idle g) g.bytes_emitted.val (hpcc q) := by
  unfold HostArm.Counted at counted
  rw [kind] at counted
  obtain ⟨counts, una, next, order⟩ := counted
  exact ⟨counts, ⟨una, next⟩, order⟩

theorem hpcc_counted {q : hpcc.HpccGenerator} (tally : Tally (Idle g) g.bytes_emitted.val (hpcc q))
    (kind : g.kind = .Hpcc q) : HostArm.Counted selective g := by
  unfold HostArm.Counted
  rw [kind]
  exact ⟨tally.counts, tally.whole.una, tally.whole.next, tally.order⟩

theorem swift_whole {q : image.SwiftGenerator} (counted : HostArm.Counted selective g) (kind : g.kind = .Swift q) :
    HostArm.Counts (Idle g) g.bytes_emitted.val q.snd_una.val q.total_bytes.val ∧ (swift q).Whole := by
  unfold HostArm.Counted at counted
  rw [kind] at counted
  exact ⟨counted.1, ⟨counted.2.1, counted.2.2⟩⟩

theorem swift_counted {q : image.SwiftGenerator}
    (counts : HostArm.Counts (Idle g) g.bytes_emitted.val q.snd_una.val q.total_bytes.val)
    (whole : (swift q).Whole) (kind : g.kind = .Swift q) : HostArm.Counted selective g := by
  unfold HostArm.Counted
  rw [kind]
  exact ⟨counts, whole.una, whole.next⟩

end Counted

/-! ## New data packets

The validator asks for channels with the least packet of a sender (`least_packet_bytes`).
A packet that starts at an edge has at least this size. -/

/-- The least data packet of a sender. TCP may send one byte. -/
def _root_.DispatchProof.HostArm.Transport.least : Transport → Nat
  | .constant size _ => size.val
  | .rate size total | .dcqcn size total => Sizes.least total.val size.val
  | .tcp .. => 1
  | .roce _ mtu total | .swift _ mtu total .. => Sizes.least total.val mtu.val
  | .hpcc _ mtu wire total => Sizes.least total.val mtu.val + wire.val

/-- `grid` read from the fixed part. -/
def _root_.DispatchProof.HostArm.Transport.grid : Transport → Option (Nat × Nat)
  | .roce _ mtu total | .hpcc _ mtu _ total | .swift _ mtu total .. => some (mtu.val, total.val)
  | _ => none

theorem grid_fixed (g : image.FlowGeneratorState) : HostArm.grid g = (fixedOf g).2.grid := by
  unfold HostArm.grid fixedOf
  cases g.kind <;> rfl

/-- `n` bytes from the start are whole packets of the transport. For TCP they are only at
    most all bytes. -/
def _root_.DispatchProof.HostArm.Transport.Ends (fixed : Transport) (n : Nat) : Prop :=
  (∀ mtu total, fixed.grid = some (mtu, total) → Edge mtu total n) ∧
    ∀ dctcp mss total, fixed = .tcp dctcp mss total → n ≤ total.val

/-- **What a new data packet of a sender has.** -/
structure Made (fixed : Transport) (made : image.PacketDescriptor) : Prop where
  kind : kindOf made.kind = .data
  size : fixed.least ≤ made.size_bytes.val
  ends : ∀ n, edgeOf made = some n → fixed.Ends n
  /-- A constant source makes packets of one size. -/
  whole : ∀ size lead, fixed = .constant size lead → made.size_bytes = size
  /-- Only a Swift sender makes packets of Swift. -/
  dated : SwitchArm.dated made.kind = true → ∃ timer mtu total least most scale, fixed = .swift timer mtu total least most scale

theorem constant_new {node : event.NodeId} {nodes stop seq seq' at' : U64} {parent : event.Event}
    {packet made : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    (run : scalar.source.constant node nodes stop parent packet g seq = ok (.Ok (some (made, at')), g', seq')) :
    Made (fixedOf g).2 made := by
  obtain ⟨_, c, is, size, kind⟩ := Sizes.constant run
  refine ⟨by rw [kind]; rfl, ?_, by simp [edgeOf, kind], fun all lead fixed => ?_, by simp [SwitchArm.dated, kind]⟩
  · simp [fixedOf, is, Transport.least, size]
  · simp only [fixedOf, is] at fixed
    cases fixed
    exact size

/-- The packet after the stored one, if that one is full or the last. -/
private theorem next_new {r : image.RateGenerator} {sent size : Nat} {made : image.PacketDescriptor}
    {fixed : Transport} (edge : Edge r.packet_size_bytes.val r.total_bytes.val sent)
    (stored : size = min r.packet_size_bytes.val (r.total_bytes.val - sent)) (next : Sizes.Next r (sent + size) made)
    (least : fixed.least = Sizes.least r.total_bytes.val r.packet_size_bytes.val)
    (other : ∀ size lead, fixed ≠ .constant size lead) : Made fixed made :=
  ⟨by rw [next.2.2]; rfl, least ▸ (edge.next stored).least next.1 next.2.1, by simp [edgeOf, next.2.2],
    fun _ _ is => absurd is (other _ _), by simp [SwitchArm.dated, next.2.2]⟩

/-- `counted` has the size that the tick checks of the packet that it sends. -/
theorem rate_new {node : event.NodeId} {nodes stop seq seq' sourced sourced' : U64} {parent : event.Event}
    {packet made : image.PacketDescriptor} {g g' : image.FlowGeneratorState} {out : scalar.source.Tick}
    (run : scalar.source.rate node nodes stop parent packet g seq sourced =
      ok (.Ok out, g', seq', sourced')) (fresh : out.fresh = some made)
    (counted : ∀ r, g.kind = .Rate r → Edge r.packet_size_bytes.val r.total_bytes.val g.bytes_emitted.val ∧
      packet.size_bytes.val = min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val)) :
    Made (fixedOf g).2 made := by
  obtain ⟨_, r, is, next⟩ := Sizes.rate run fresh
  exact next_new (counted r is).1 (counted r is).2 next (by simp [fixedOf, is, Transport.least]) (by simp [fixedOf, is])

theorem dcqcn_new {node : event.NodeId} {nodes stop seq seq' sourced sourced' : U64} {full : Bool}
    {parent : event.Event} {packet made : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    {out : scalar.dcqcn.Tick} {record record' : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.dcqcn.tick node nodes stop full parent packet g seq sourced record =
      ok (.Ok out, g', seq', sourced', record')) (fresh : out.fresh = some made)
    (counted : ∀ d, g.kind = .Dcqcn d →
      Edge d.rate.packet_size_bytes.val d.rate.total_bytes.val g.bytes_emitted.val ∧
        packet.size_bytes.val = min d.rate.packet_size_bytes.val (d.rate.total_bytes.val - g.bytes_emitted.val)) :
    Made (fixedOf g).2 made := by
  obtain ⟨_, d, is, next⟩ := Sizes.dcqcn run fresh
  exact next_new (counted d is).1 (counted d is).2 next (by simp [fixedOf, is, Transport.least]) (by simp [fixedOf, is])

theorem roce_new {T : Type} {cls : core.ops.function.FnOnce T Unit (core.result.Result U8 scalar.ExecutionError)}
    {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator} {next sourced next' sourced' count stop now : U64}
    {node : event.NodeId} {flow flow' : event.FlowId} {parent : event.Event} {priority : T} {tick : scalar.qp.Tick}
    {e : roce.RoceEmission} {made : image.PacketDescriptor}
    (run : scalar.qp.pace cls g r next sourced node count parent flow stop priority =
      ok (.Ok tick, g', r', next', sourced')) (sent : tick.emission = some e)
    (built : scalar.qp.data flow' now e = ok made) (whole : (roce r).Whole) : Made (roce r).fixed made := by
  obtain ⟨start, inside, size⟩ := Sizes.roce_pace run sent
  cases Completion.same built
  have edge : (roce r).edge e.psn.val := start ▸ whole.next
  refine ⟨rfl, edge.least inside size, fun n ends => ⟨fun mtu total grid => ?_, fun _ _ _ is => nomatch is⟩, fun _ _ is => (nomatch is), nofun⟩
  cases ends; cases grid
  exact edge.next size

/-- A packet of selective retransmission starts at a multiple of the MTU. -/
theorem selective_new {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {s s' : roce_selective.RoceSelectiveSenderState} {next sourced next' sourced' count now now' : U64}
    {node : event.NodeId} {flow flow' : event.FlowId} {e : roce.RoceEmission} {timer : Option U64}
    {made : image.PacketDescriptor}
    (run : scalar.selective.send g r s next sourced node count now flow =
      ok (.Ok (some e, timer), g', r', s', next', sourced')) (built : scalar.qp.data flow' now' e = ok made)
    (inside : e.psn.val < r.pacer.total_bytes.val) : Made (roce r).fixed made := by
  obtain ⟨_, ord, _, start, size⟩ := Sizes.selective_send run
  have at' : e.psn.val = ord.val * r.pacer.mtu_bytes.val := by
    have product := UScalar.mul_equiv ord r.pacer.mtu_bytes
    rw [show UScalar.mul ord r.pacer.mtu_bytes = ok e.psn from start] at product
    simp only [Result.match.ok] at product
    exact product.2.1
  have edge : Edge r.pacer.mtu_bytes.val r.pacer.total_bytes.val e.psn.val := .inr (at' ▸ Nat.mul_mod_left _ _)
  have size : e.bytes.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - e.psn.val) :=
    at' ▸ Sizes.ordinal_size size
  cases Completion.same built
  refine ⟨rfl, edge.least inside size, fun n ends => ⟨fun mtu total grid => ?_, fun _ _ _ is => nomatch is⟩, fun _ _ is => (nomatch is), nofun⟩
  cases ends; cases grid
  exact edge.next size

theorem hpcc_new {g g' : image.FlowGeneratorState} {q q' : hpcc.HpccGenerator}
    {next sourced next' sourced' count stop now : U64} {node : event.NodeId} {flow flow' : event.FlowId}
    {parent : event.Event} {tick : scalar.hpcc.TickOutcome} {sent : roce.RoceEmission × U64}
    {made : image.PacketDescriptor}
    (run : scalar.hpcc.pace g q next sourced node count parent flow stop =
      ok (.Ok tick, g', q', next', sourced')) (some' : tick.emission = some sent)
    (built : scalar.hpcc.data_packet flow' now sent.1 sent.2 = ok (.Ok made)) (whole : (hpcc q).Whole) :
    Made (hpcc q).fixed made := by
  obtain ⟨start, inside, wire, size⟩ := Sizes.hpcc_pace run some'
  have all : Holds (scalar.hpcc.data_packet flow' now sent.1 sent.2) fun res => ∀ made, res = .Ok made →
      kindOf made.kind = .data ∧ made.size_bytes = sent.2 ∧ SwitchArm.dated made.kind = false ∧
        edgeOf made = some (sent.1.psn.val + sent.1.bytes.val) := by
    unfold scalar.hpcc.data_packet
    unwind
    all_goals intro made eq
    all_goals first
      | (simp at eq; done)
      | (have cast' := Completion.same ‹lift (UScalar.cast .U32 sent.1.bytes) = ok _›
         have small := ‹¬sent.1.bytes > _›
         have limit := Completion.same ‹lift (core.convert.num.FromU64U32.from core.num.U32.MAX) = ok _›
         cases eq
         refine ⟨rfl, rfl, rfl, ?_⟩
         have fits : sent.1.bytes.val ≤ U32.max := by
           rw [gt_iff_lt, UScalar.lt_equiv, ← limit] at small
           rw [show U32.max = 4294967295 by simp [U32.max, U32.numBits]]
           simpa [core.num.U32.MAX, U32.rMax] using small
         simp only [edgeOf, ← cast']
         rw [show (UScalar.cast .U32 sent.1.bytes).val = sent.1.bytes.val by
           rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)])
  obtain ⟨kind, bytes, other, ends'⟩ := all _ built _ rfl
  have edge : (hpcc q).edge q.next_psn.val := whole.next
  refine ⟨kind, ?_, fun n ends => ⟨fun mtu total grid => ?_, fun _ _ _ is => nomatch is⟩, fun _ _ is => (nomatch is), fun is => nomatch other.symm.trans is⟩
  · rw [bytes, wire]
    exact Nat.add_le_add_right (edge.least inside size) _
  · rw [ends'] at ends
    cases ends; cases grid
    rw [start]
    exact edge.next size

theorem swift_new {node : event.NodeId} {nodes stop seq seq' sourced sourced' : U64} {parent : event.Event}
    {flow : event.FlowId} {full blocked : Bool} {g g' : image.FlowGeneratorState}
    {q q' : image.SwiftGenerator} {out : scalar.swift.PaceOut} {made : image.PacketDescriptor}
    (run : scalar.swift.pace node nodes parent flow stop full blocked g q seq sourced =
      ok (.Ok out, g', q', seq', sourced')) (fresh : out.data = some made) (whole : (swift q).Whole) :
    Made (swift q).fixed made := by
  obtain ⟨inside, size, header, kind⟩ := Sizes.swift_data run fresh
  exact ⟨by rw [kind]; rfl, whole.next.least inside size, by simp [edgeOf, kind], fun _ _ is => (nomatch is), fun _ => ⟨_, _, _, _, _, _, rfl⟩⟩

/-- A segment carries at least one byte (`Sizes.Full`), and ends within its flow. -/
theorem tcp_new {dctcp : Bool} {mss total : U64} {made : image.PacketDescriptor} {header : image.TcpDataHeader}
    (kind : made.kind = .TcpData header) (full : 1 ≤ made.size_bytes.val)
    (within : header.sequence.val + made.size_bytes.val ≤ total.val) : Made (.tcp dctcp mss total) made := by
  refine ⟨by rw [kind]; rfl, full, fun n ends => ⟨fun _ _ grid => (nomatch grid), fun _ _ _ is => ?_⟩, fun _ _ is => (nomatch is), by simp [SwitchArm.dated, kind]⟩
  simp only [edgeOf, kind, Option.some.injEq] at ends
  cases is
  exact ends ▸ within

/-! ## The condition on a new packet -/

/-- A flow has one sender. The validator refuses a second one. -/
def Single (net : image.SimulationImage) : Prop :=
  ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∀ s' ∈ net.host_states.val, ∀ g' ∈ s'.generators.val,
    g.flow = g'.flow → g = g'

/-- The flows of a host's receivers with the sizes of their replies. -/
def replies (receivers : Receivers) (selective : Option roce_selective.HostSelectiveRoceState) :
    List (event.FlowId × U64) :=
  receivers.fixed.1.flatten ++ ((recorded selective).map (·.2)).getD []

/-- The host has no selective record for a sender of the flow. -/
def Unrecorded (selective : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) : Prop :=
  ∀ r, recorded selective = some r → flow ∉ r.1

/-- The feedback of the flow is cumulative: no host has a selective record for its sender. -/
def Cumulative (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  ∀ s ∈ net.host_states.val, Unrecorded s.roce_selective flow

/-- The flow is that of a stage of a collective. -/
def Noticed (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  ∃ h ∈ net.host_states.val, ∃ (k : Nat) (g : image.FlowGeneratorState) (r : image.CollectiveStage) (w : image.CollectiveStageIdentity),
    h.generators.val[k]? = some g ∧ h.stages.val[k]? = some (some r) ∧ r.role = .Collective w ∧ g.flow = flow

/-- The flow has a Swift sender, or a packet of the image that is one of Swift. The validator refuses such a packet without a Swift sender (`Accept.Swiftly`). -/
def Swifted (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  (∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val, g.flow = flow ∧ ∃ q, g.kind = .Swift q) ∨
    ∃ q ∈ net.initial_packets.val, q.flow = flow ∧ SwitchArm.dated q.kind = true

/-- **What the maker of a new packet owes**, for the validator's channel check. Data
    comes from a sender that was not done when the run began, and has at least the
    size of its least packet. A packet of a constant source has the size of the source.
    The timer of a compute stage is a source of 0 bytes. A reply has the size of its receiver, and answers data
    of such a sender or data of the image. A reply with an edge is one of Go-back-N or
    HPCC, and its flow has no selective records. A stage message is for a stage of a
    collective. No handler makes a timer token. -/
def Fits (net : image.SimulationImage) (t : SwitchArm.Facts) : Prop :=
  (∀ n, t.edge = some n → Edged net t.flow n) ∧ (t.dated = true → Swifted net t.flow) ∧
  let sends (P : image.FlowGeneratorState → Prop) := ∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val,
    g.flow = t.flow ∧ ¬Idle g ∧ P g
  match t.kind with
  | .data => sends fun g => (fixedOf g).2.least ≤ t.size.val ∧ ∀ size lead, (fixedOf g).2 = .constant size lead → 0 < size.val → t.size = size
  | .feedback => (sends (fun _ => True) ∨ ∃ q ∈ net.initial_packets.val, q.flow = t.flow ∧ kindOf q.kind = .data) ∧
      (∃ s ∈ net.host_states.val, (t.flow, t.size) ∈ replies (receiversOf s) s.roce_selective) ∧
      ∀ n, t.edge = some n → Cumulative net t.flow
  | .stageNotify => Noticed net t.flow
  | .rocePacingTimer => False
  | _ => True

/-- A new stage message is for a stage of a collective. -/
theorem Fits.noticed {net : image.SimulationImage} {t : SwitchArm.Facts} (fits : Fits net t)
    (kind : t.kind = .stageNotify) : Noticed net t.flow := by
  have own := fits.2.2
  simp only [kind] at own
  exact own

/-- The sender of the image at the place of a sender. -/
theorem source {net : image.SimulationImage} {x : Completion.Rust} (still : Still net x) {slot i : Nat}
    {l : List image.FlowGeneratorState} {g : image.FlowGeneratorState} (host : (senders x)[slot]? = some l)
    (here : l[i]? = some g) : ∃ s ∈ net.host_states.val, ∃ g₀ ∈ s.generators.val,
      fixedOf g₀ = fixedOf g ∧ (Idle g₀ → Idle g) := by
  have same := congrArg (·[slot]?) still.fixed
  simp only [List.getElem?_map, host, Option.map_some] at same
  obtain ⟨s, at', eq⟩ := Option.map_eq_some_iff.mp same.symm
  have same := congrArg (·[i]?) eq
  simp only [List.getElem?_map, here, Option.map_some] at same
  obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp same
  refine ⟨s, List.mem_of_getElem? at', g₀, List.mem_of_getElem? at₀, eq, fun idle => ?_⟩
  obtain ⟨l', g', host', here', _, idle'⟩ := still.resting
    (by rw [List.getElem?_map, at']; rfl) at₀ idle
  rw [host] at host'; cases host'
  rw [here] at here'; cases here'
  exact idle'

/-- **An acknowledgment of the flow is at an edge of its sender.** -/
theorem own {net : image.SimulationImage} {x : Completion.Rust} (still : Still net x) {slot i : Nat}
    {l : List image.FlowGeneratorState} {g : image.FlowGeneratorState} (host : (senders x)[slot]? = some l)
    (here : l[i]? = some g) {n mtu total : Nat} (edged : Edged net g.flow n)
    (grid : HostArm.grid g = some (mtu, total)) : Edge mtu total n := by
  obtain ⟨s, inS, g₀, inG, eq, _⟩ := source still host here
  refine (edged s inS g₀ inG (congrArg Prod.fst eq)).1 mtu total ?_
  rw [grid_fixed, eq, ← grid_fixed, grid]

/-- **A segment ends within the flow of its sender.** -/
theorem within {net : image.SimulationImage} {x : Completion.Rust} (still : Still net x) {slot i : Nat}
    {l : List image.FlowGeneratorState} {g : image.FlowGeneratorState} (host : (senders x)[slot]? = some l)
    (here : l[i]? = some g) {n : Nat} (edged : Edged net g.flow n) {t : image.TcpGenerator}
    (kind : g.kind = .Tcp t) : n ≤ t.total_bytes.val := by
  obtain ⟨s, inS, g₀, inG, eq, _⟩ := source still host here
  have bound := (edged s inS g₀ inG (congrArg Prod.fst eq)).2
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
  rename_i t₀
  obtain ⟨_, _, total⟩ := Transport.tcp.inj eq
  exact total ▸ bound t₀ old

/-- **Every place within a TCP flow is an edge of it**, because the flow has one sender. -/
theorem reaches {net : image.SimulationImage} {x : Completion.Rust} (still : Still net x) (single : Single net)
    {slot i : Nat} {l : List image.FlowGeneratorState} {g : image.FlowGeneratorState}
    (host : (senders x)[slot]? = some l) (here : l[i]? = some g) {t : image.TcpGenerator} (kind : g.kind = .Tcp t)
    {n : Nat} (inside : n ≤ t.total_bytes.val) : Edged net g.flow n := by
  obtain ⟨s, inS, g₀, inG, eq, _⟩ := source still host here
  intro s' inS' g' inG' same
  cases single s inS g₀ inG s' inS' g' inG' ((congrArg Prod.fst eq).trans same.symm)
  have eq := congrArg Prod.snd eq
  refine ⟨fun mtu total grid => ?_, fun t' kind' => ?_⟩
  · rw [grid_fixed, eq] at grid
    simp only [fixedOf, kind] at grid
    cases grid
  · simp only [fixedOf, kind, kind'] at eq
    obtain ⟨_, _, total⟩ := Transport.tcp.inj eq
    exact total ▸ inside

/-- **A new data packet fits**, if its sender is not done. -/
theorem fits_data {net : image.SimulationImage} {x : Completion.Rust} (still : Still net x) (single : Single net)
    {slot i : Nat} {l : List image.FlowGeneratorState} {g : image.FlowGeneratorState}
    (host : (senders x)[slot]? = some l) (here : l[i]? = some g) (busy : ¬Idle g)
    {made : image.PacketDescriptor} (flow : made.flow = g.flow) (new : Made (fixedOf g).2 made) :
    Fits net (factsOf made) := by
  obtain ⟨s, inS, g₀, inG, eq, rest⟩ := source still host here
  have own : g₀.flow = made.flow := (congrArg Prod.fst eq).trans flow.symm
  refine ⟨?_, fun swift => ?_, ?_⟩
  · intro n ends s' inS' g' inG' same
    cases single s inS g₀ inG s' inS' g' inG' (own.trans same.symm)
    have ends := new.ends n ends
    rw [← eq] at ends
    exact ⟨fun mtu total grid => ends.1 mtu total (by rw [← grid_fixed, grid]),
      fun t kind => ends.2 _ t.mss_bytes _ (by simp only [fixedOf, kind]; rfl)⟩
  · obtain ⟨_, _, _, _, _, _, fixed⟩ := new.dated swift
    rw [← eq] at fixed
    refine .inl ⟨s, inS, g₀, inG, own, ?_⟩
    unfold fixedOf at fixed
    cases kind : g₀.kind <;> simp only [kind, reduceCtorEq] at fixed
    exact ⟨_, rfl⟩
  · simp only [factsOf, new.kind]
    exact ⟨s, inS, g₀, inG, own, fun idle => busy (rest idle), by rw [eq]; exact ⟨new.size, fun _ _ is _ => new.whole _ _ is⟩⟩

/-- A receiver of a state has the flow and the reply size that it had in the image. -/
theorem receiver {net : image.SimulationImage} {x : Completion.Rust} (still : Still net x) {slot : Nat} {o : Others}
    (host : (others x)[slot]? = some o) {row : event.FlowId × U64} (mem : row ∈ replies o.receivers o.selective) :
    ∃ s ∈ net.host_states.val, row ∈ replies (receiversOf s) s.roce_selective := by
  have one := congrArg (·[slot]?) still.replies
  have two := congrArg (·[slot]?) still.records
  simp only [List.getElem?_map, host, Option.map_some] at one two
  obtain ⟨s, at', eq⟩ := Option.map_eq_some_iff.mp one.symm
  rw [at'] at two
  refine ⟨s, List.mem_of_getElem? at', ?_⟩
  unfold replies at mem ⊢
  have two : recorded o.selective = recorded s.roce_selective := Option.some.inj two
  rwa [eq, ← two]

/-- A new packet ends at an edge of its flow. -/
theorem bounded {net : image.SimulationImage} : ∀ t, Fits net t → ∀ n, t.edge = some n → Edged net t.flow n :=
  fun _ fits => fits.1

/-- **A stored packet ends at an edge of its flow**, from `InRun.fits`. -/
theorem edged {net : image.SimulationImage} {t : SwitchArm.Facts} (fits : SwitchArm.Given net t ∨ Fits net t)
    {n : Nat} (ends : t.edge = some n) : Edged net t.flow n :=
  fits.elim (·.2 n ends) (·.1 n ends)

/-- No data packet of a TCP flow is empty. -/
def Nonempty (net : image.SimulationImage) (fits : SwitchArm.Facts → Prop) : Prop :=
  ∀ t, SwitchArm.Given net t ∨ fits t → t.kind = .data → ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val,
    g.flow = t.flow → (∃ u, g.kind = .Tcp u) → 1 ≤ t.size.val

/-- **No data packet of a TCP flow is empty.** The validator checks the packets of the image. -/
theorem nonempty {net : image.SimulationImage} (single : Single net)
    (given : ∀ q ∈ net.initial_packets.val, kindOf q.kind = .data → 1 ≤ q.size_bytes.val) : Nonempty net (Fits net) := by
  rintro t (⟨⟨q, mem, rfl⟩, _⟩ | fits) kind s inS g inG flow ⟨u, tcp⟩
  · exact given q mem kind
  · have := fits.2.2
    simp only [kind] at this
    obtain ⟨s₀, inS₀, g₀, inG₀, own, _, least, _⟩ := this
    cases single s₀ inS₀ g₀ inG₀ s inS g inG (own.trans flow.symm)
    simpa only [fixedOf, tcp, Transport.least] using least

/-- **A reply fits**, if the data that it answers fits or is a packet of the image. -/
theorem fits_reply {net : image.SimulationImage} {x : Completion.Rust} (still : Still net x) {slot : Nat} {o : Others}
    (host : (others x)[slot]? = some o) {data made : image.PacketDescriptor}
    (cause : SwitchArm.Given net (factsOf data) ∨ Fits net (factsOf data))
    (kind : kindOf data.kind = .data) (reply : kindOf made.kind = .feedback) (flow : made.flow = data.flow)
    (swift : SwitchArm.dated made.kind = true → SwitchArm.dated data.kind = true)
    (size : (made.flow, made.size_bytes) ∈ replies o.receivers o.selective)
    (ends : ∀ n, edgeOf made = some n → Edged net made.flow n)
    (plain : ∀ n, edgeOf made = some n → Cumulative net made.flow) : Fits net (factsOf made) := by
  refine ⟨ends, fun is => ?_, ?_⟩
  · change Swifted net made.flow
    rcases cause with ⟨⟨q, mem, same⟩, _⟩ | fits
    · exact .inr ⟨q, mem, (congrArg SwitchArm.Facts.flow same).trans flow.symm, (congrArg SwitchArm.Facts.dated same).trans (swift is)⟩
    · exact flow ▸ fits.2.1 (swift is)
  simp only [factsOf, reply]
  refine ⟨?_, receiver still host size, plain⟩
  rcases cause with ⟨⟨q, mem, same⟩, _⟩ | fits
  · right
    exact ⟨q, mem, (congrArg SwitchArm.Facts.flow same).trans flow.symm,
      (congrArg SwitchArm.Facts.kind same).trans kind⟩
  · left
    have := fits.2.2
    simp only [factsOf, kind] at this
    obtain ⟨s, inS, g, inG, own, busy, _⟩ := this
    exact ⟨s, inS, g, inG, own.trans flow.symm, busy, trivial⟩

/-! ## Feedback with a cumulative acknowledgment -/

/-- **What the image has for the two kinds of RoCE feedback.** The validator checks both parts:
    a selective pair has no Go-back-N feedback in the image, and no Go-back-N receiver. -/
structure Separate (net : image.SimulationImage) : Prop where
  sent : ∀ q ∈ net.initial_packets.val, kindOf q.kind = .feedback → ∀ n, edgeOf q = some n → Cumulative net q.flow
  apart : ∀ s ∈ net.host_states.val, ∀ row ∈ (receiversOf s).roce.map fun r => (r.flow, r.ack_size_bytes), Cumulative net row.1

/-- The flow of a Go-back-N or HPCC receiver has no selective records. For `fits_reply`. -/
theorem Separate.receiver {net : image.SimulationImage} (separate : Separate net) {x : Completion.Rust} (still : Still net x)
    {slot : Nat} {o : Others} (host : (others x)[slot]? = some o) {r : image.RoceReceiverState} (mem : r ∈ o.receivers.roce) :
    Cumulative net r.flow := by
  have same := congrArg (·[slot]?) still.replies
  simp only [List.getElem?_map, host, Option.map_some] at same
  obtain ⟨s, at', eq⟩ := Option.map_eq_some_iff.mp same.symm
  unfold Receivers.fixed at eq
  simp only [Prod.mk.injEq, List.cons.injEq, and_true] at eq
  exact separate.apart s (List.mem_of_getElem? at') (r.flow, r.ack_size_bytes) (eq.1.2.2.1 ▸ List.mem_map_of_mem mem)

/-- **Feedback with an edge is of a flow without selective records**, for a packet of the image and
    for a new one. -/
theorem cumulative_feedback {net : image.SimulationImage} (separate : Separate net) (t : SwitchArm.Facts)
    (fits : SwitchArm.Given net t ∨ Fits net t) (kind : t.kind = .feedback) (n : Nat) (ends : t.edge = some n) :
    Cumulative net t.flow := by
  rcases fits with ⟨⟨q, mem, rfl⟩, _⟩ | fits
  · exact separate.sent q mem kind n ends
  · have := fits.2.2
    simp only [kind] at this
    exact this.2.2 n ends

/-- **Feedback with an edge reaches no selective pair**, in any reached state. -/
theorem Cumulative.unrecorded {net : image.SimulationImage} {flow : event.FlowId} (plain : Cumulative net flow)
    {x : Completion.Rust} (still : Still net x) {slot : Nat} {o : Others} (host : (others x)[slot]? = some o) :
    Unrecorded o.selective flow := by
  have same := congrArg (·[slot]?) still.records
  simp only [List.getElem?_map, host, Option.map_some] at same
  obtain ⟨s, at', eq⟩ := Option.map_eq_some_iff.mp same.symm
  intro r is
  exact plain s (List.mem_of_getElem? at') r (eq.trans is)

end DispatchProof.Edges
