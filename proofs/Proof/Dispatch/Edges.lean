import Proof.Dispatch.Original
import Proof.Dispatch.PortInventory
import Proof.Dispatch.AttemptSize
import Proof.Sack.Spec
import Proof.Dispatch.Sizes
import Proof.Hpcc.Arith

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
open SwitchArm (edgeOf factsOf falconPacket original_data original_eq_of_not_data)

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

/-- Finding the next turn changes no sequence number. -/
theorem roce_settle {g : image.FlowGeneratorState} {r : image.RoceGenerator} {end_ stop : U64} :
    Holds (scalar.qp.settle g r end_ stop) fun res => roce res.2.2 = roce r := by
  unfold scalar.qp.settle
  refine Holds.bind fun _ _ => step (Q := fun res => roce res.2.2 = roce r) ?_ fun _ same => ?_
  · unfold scalar.qp.decide
    unwind
    rfl
  unwind
  all_goals exact same

private theorem roce_emit {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {next sourced count now : U64} {node : event.NodeId} {flow : event.FlowId} (whole : (roce r).Whole) :
    Holds (scalar.qp.emit g r next sourced node count now flow) fun res => Keeps (roce r) (roce res.2.2.1) := by
  unfold scalar.qp.emit
  refine Holds.bind fun size eq => ?_
  have value := packet_size eq
  unwind
  all_goals first
    | exact whole.keeps
    | exact whole.sent value ‹r.next_psn + _ = ok _›

private theorem roce_acknowledge {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {packet : image.PacketDescriptor} {ack now : U64} {nack : Bool} (whole : (roce r).Whole)
    (edge : (roce r).edge ack.val) :
    Holds (scalar.qp.acknowledge g r packet ack nack now) fun res => Keeps (roce r) (roce res.2.2) := by
  unfold scalar.qp.acknowledge
  walk
  all_goals first
    | exact whole.keeps
    | exact whole.acked edge ‹lift (core.cmp.impls.OrdU64.max r.snd_una _) = ok _›
        ‹lift (core.cmp.impls.OrdU64.max r.next_psn _) = ok _› ‹(if nack then ok _ else ok _) = ok _›

/-- **A frame keeps the edges.** -/
theorem roce_frame {c : scalar.host.pair.Context} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
    {next sourced : U64} {link : image.LinkDescriptor} {rows : scalar.host.RoceRows} (whole : (roce r).Whole) :
    Holds (scalar.host.pair.go_back_n_frame c g r next sourced link rows) fun res => Keeps (roce r) (roce res.2.2.1) := by
  unfold scalar.host.pair.go_back_n_frame
  refine Holds.bind fun _ _ => step (roce_emit whole) fun _ keeps => ?_
  unwind
  all_goals first
    | exact keeps
    | (have same := roce_settle _ ‹scalar.qp.settle _ _ _ _ = ok _›
       exact same ▸ keeps)

/-- **A timeout keeps the edges.** -/
theorem roce_timeout {g : image.FlowGeneratorState} {r : image.RoceGenerator} {flow : event.FlowId}
    {now stop : U64} (whole : (roce r).Whole) :
    Holds (scalar.qp.timeout g r flow now stop) fun res => Keeps (roce r) (roce res.2.2) := by
  unfold scalar.qp.timeout
  unwind
  all_goals first
    | exact whole.back
    | (rw [roce_settle _ ‹scalar.qp.settle _ _ _ _ = ok _›]; exact whole.back)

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
  refine Holds.pair (step (Q := fun v => roce v.1 = roce z.1) (by unwind <;> rfl) fun v same => ?_)
  rw [← same] at keeps
  refine Holds.pair (step roce_settle fun w same => ?_)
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

/-- Finding the next turn changes no sequence number. -/
theorem hpcc_settle {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {now end_ stop : U64} :
    Holds (scalar.hpcc.settle g q now end_ stop) fun res => hpcc res.2.2 = hpcc q := by
  unfold scalar.hpcc.settle
  unwind
  all_goals rfl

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

/-- **A frame keeps the edges.** -/
theorem hpcc_emit {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator}
    {next sourced count now : U64} {node : event.NodeId} {flow : event.FlowId} (whole : (hpcc q).Whole) :
    Holds (scalar.hpcc.emit g q next sourced node count now flow) fun res =>
      Keeps (hpcc q) (hpcc res.2.2.1) := by
  unfold scalar.hpcc.emit
  refine Holds.bind fun size eq => ?_
  have value := hpcc_payload eq
  unwind
  all_goals first
    | exact whole.keeps
    | exact whole.sent value ‹q.next_psn + _ = ok _›

private theorem hpcc_advance {bytes ack now : U64} {q : hpcc.HpccGenerator} {flow : event.FlowId} {nack : Bool}
    (whole : (hpcc q).Whole) (edge : (hpcc q).edge ack.val) :
    Holds (scalar.hpcc.feedback_advance bytes q flow ack nack now) fun res => Keeps (hpcc q) (hpcc res.2) := by
  unfold scalar.hpcc.feedback_advance
  unwind
  all_goals first
    | exact whole.keeps
    | exact whole.acked edge ‹lift (core.cmp.impls.OrdU64.max q.snd_una _) = ok _›
        ‹lift (core.cmp.impls.OrdU64.max q.next_psn _) = ok _› ‹(if nack then ok _ else ok _) = ok _›

/-- **A timeout keeps the edges.** -/
theorem hpcc_timeout {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {flow : event.FlowId}
    {now stop : U64} (whole : (hpcc q).Whole) :
    Holds (scalar.hpcc.timeout g q flow now stop) fun res => Keeps (hpcc q) (hpcc res.2.2) := by
  unfold scalar.hpcc.timeout
  unwind
  all_goals first
    | exact whole.back
    | (rw [hpcc_settle _ ‹scalar.hpcc.settle _ _ _ _ _ = ok _›]; exact whole.back)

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
  refine Holds.pair (step hpcc_control fun two same => Holds.pair (Holds.pair (Holds.bind fun _ _ => ?_)))
  rw [← same] at keeps
  split; swap
  · exact Holds.back fun _ => Holds.pure keeps
  refine step hpcc_settle fun three same => ?_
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

/-- Finding the next turn changes no sequence number. -/
theorem swift_settle {g : image.FlowGeneratorState} {q : image.SwiftGenerator} {end_ stop : U64} :
    Holds (scalar.swift.settle g q end_ stop) fun res => swift res.2.2 = swift q := by
  unfold scalar.swift.settle
  unwind
  all_goals rfl

private theorem swift_windows {q : image.SwiftGenerator} {table : swift.SwiftScaleTable}
    {kind : swift.SwiftFeedbackKind} {sample : swift.SwiftFeedbackSample} {now acked : U64} :
    Holds (swift.apply_feedback_windows q table kind sample now acked) fun res => swift res.2 = swift q := by
  unfold swift.apply_feedback_windows
  unwind
  all_goals rfl

private theorem swift_frontier {q : image.SwiftGenerator} {ack now : U64}
    {kind : swift.SwiftFeedbackKind} {sample : swift.SwiftFeedbackSample} (whole : (swift q).Whole)
    (edge : (swift q).edge ack.val) :
    Holds (swift.apply_feedback_frontier q kind ack sample now) fun res => Keeps (swift q) (swift res.2) := by
  unfold swift.apply_feedback_frontier
  refine Holds.bind fun _ _ => Holds.pair (Holds.pair (Holds.bind fun _ _ => ?_))
  refine step (Q := fun una => (swift q).edge una.val) (by unwind; exacts [edge, whole.una]) fun una here => ?_
  refine Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.bind fun _ _ => ?_
  refine step (Q := fun both => (swift q).edge both.1.val ∧ (swift q).edge both.2.val ∧
      (q.snd_una.val ≤ q.next_psn.val → both.2.val ≤ both.1.val)) ?_ fun _ edges => ?_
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
  have all : Holds (swift.on_feedback q g.bytes_emitted table kind header parent.key.time_ns) fun res =>
      Keeps (swift q) (swift res.2) := by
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
    unwind
    all_goals exact keeps
  unfold scalar.swift.feedback
  refine Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.bind fun _ _ => ?_
  split; swap
  · exact Holds.back fun _ => Holds.pure whole.keeps
  refine step all fun one keeps => ?_
  unwind
  all_goals first
    | exact keeps
    | (have same := swift_settle _ ‹scalar.swift.settle _ _ _ _ = ok _›
       exact same ▸ keeps)

/-- **A timeout keeps the edges.** -/
theorem swift_timeout {node : event.NodeId} {parent : event.Event} {flow : event.FlowId} {stop : U64}
    {g : image.FlowGeneratorState} {q : image.SwiftGenerator} (whole : (swift q).Whole) :
    Holds (scalar.swift.timeout node parent flow stop g q) fun res => Keeps (swift q) (swift res.2.2) := by
  have all : Holds (swift.on_timeout q parent.key.time_ns) fun res => Keeps (swift q) (swift res.2) := by
    unfold swift.on_timeout
    unwind
    all_goals first
      | exact whole.keeps
      | exact whole.back
  unfold scalar.swift.timeout
  refine step all fun one keeps => ?_
  unwind
  all_goals exact keeps

private theorem swift_emit {q : image.SwiftGenerator} {bytes count now : U64} (whole : (swift q).Whole) :
    Holds (swift.emit q bytes count now) fun res => Keeps (swift q) (swift res.2.1) := by
  unfold swift.emit
  refine Holds.bind fun _ _ => ?_
  split
  · exact Holds.pure whole.keeps
  refine Holds.bind fun size sized => Holds.bind fun _ _ => Holds.bind fun next moved => ?_
  have keeps := whole.sent (swift_size sized) moved
  unwind
  all_goals first
    | exact whole.keeps
    | exact keeps

attribute [local irreducible] swift.emit in
/-- **A frame keeps the edges.** -/
theorem swift_frame {g : image.FlowGeneratorState} {q : image.SwiftGenerator} {next sourced count : U64}
    {node : event.NodeId} {parent : event.Event} {flow : event.FlowId} (whole : (swift q).Whole) :
    Holds (scalar.swift.frame g q next sourced node count parent flow) fun res => Keeps (swift q) (swift res.2.2.1) := by
  unfold scalar.swift.frame
  refine step (swift_emit whole) fun one keeps => ?_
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
  obtain ⟨counts, una, next, order, _⟩ := counted.1 back plain
  exact ⟨counts, ⟨una, next⟩, order⟩

theorem roce_counted {r : image.RoceGenerator} (tally : Tally (Idle g) g.bytes_emitted.val (roce r))
    (kind : g.kind = .Roce r) {back} (plain : scalar.selective.find_sender_mut selective g.flow = ok (none, back))
    (ready : scalar.card.waits g = ok true → r.next_psn.val < r.pacer.total_bytes.val) : HostArm.Counted selective g := by
  unfold HostArm.Counted
  rw [kind]
  refine ⟨fun _ _ => ⟨tally.counts, tally.whole.una, tally.whole.next, tally.order, ready⟩, fun s _ found => ?_⟩
  rw [plain] at found
  cases Completion.same found

theorem hpcc_tally {q : hpcc.HpccGenerator} (counted : HostArm.Counted selective g) (kind : g.kind = .Hpcc q) :
    Tally (Idle g) g.bytes_emitted.val (hpcc q) := by
  unfold HostArm.Counted at counted
  rw [kind] at counted
  obtain ⟨counts, una, next, order, _⟩ := counted
  exact ⟨counts, ⟨una, next⟩, order⟩

theorem hpcc_counted {q : hpcc.HpccGenerator} (tally : Tally (Idle g) g.bytes_emitted.val (hpcc q))
    (kind : g.kind = .Hpcc q) (ready : scalar.card.waits g = ok true → q.next_psn.val < q.pacer.total_bytes.val) :
    HostArm.Counted selective g := by
  unfold HostArm.Counted
  rw [kind]
  exact ⟨tally.counts, tally.whole.una, tally.whole.next, tally.order, ready⟩

theorem swift_whole {q : image.SwiftGenerator} (counted : HostArm.Counted selective g) (kind : g.kind = .Swift q) :
    HostArm.Counts (Idle g) g.bytes_emitted.val q.snd_una.val q.total_bytes.val ∧ (swift q).Whole := by
  unfold HostArm.Counted at counted
  rw [kind] at counted
  exact ⟨counted.1, ⟨counted.2.1, counted.2.2.1⟩⟩

theorem swift_counted {q : image.SwiftGenerator}
    (counts : HostArm.Counts (Idle g) g.bytes_emitted.val q.snd_una.val q.total_bytes.val)
    (whole : (swift q).Whole) (kind : g.kind = .Swift q)
    (ready : scalar.card.waits g = ok true → q.next_psn.val < q.total_bytes.val) : HostArm.Counted selective g := by
  unfold HostArm.Counted
  rw [kind]
  exact ⟨counts, whole.una, whole.next, ready⟩

end Counted

/-! ## New data packets

The validator asks for channels with the least packet of a sender (`least_packet_bytes`).
A packet that starts at an edge has at least this size. -/

/-- The least data packet of a sender. TCP may send one byte. -/
def _root_.DispatchProof.HostArm.Transport.least : Transport → Nat
  | .constant size _ => size.val
  | .tcp .. => 1
  | .roce _ mtu total | .swift _ mtu total .. | .falcon _ mtu total => Sizes.least total.val mtu.val
  | .hpcc _ mtu wire total => Sizes.least total.val mtu.val + wire.val

/-- `grid` read from the fixed part. -/
def _root_.DispatchProof.HostArm.Transport.grid : Transport → Option (Nat × Nat)
  | .roce _ mtu total | .hpcc _ mtu _ total | .swift _ mtu total .. | .falcon _ mtu total => some (mtu.val, total.val)
  | _ => none

theorem grid_fixed (g : image.FlowGeneratorState) : HostArm.grid g = (fixedOf g).2.grid := by
  unfold HostArm.grid fixedOf
  cases g.kind <;> rfl

/-- `n` bytes from the start are whole packets of the transport. For TCP they are only at
    most all bytes. -/
def _root_.DispatchProof.HostArm.Transport.Ends (fixed : Transport) (n : Nat) : Prop :=
  (∀ mtu total, fixed.grid = some (mtu, total) → Edge mtu total n) ∧
    ∀ dctcp mss total, fixed = .tcp dctcp mss total → n ≤ total.val

/-- A data packet of a RoCE sender that ends `n` bytes from the start is one attempt: the bytes from its start, one MTU
    or the rest of the flow. So a switch that cuts the packet need not keep its size. -/
def _root_.DispatchProof.HostArm.Transport.Attempt (fixed : Transport) (size n : Nat) : Prop :=
  ∀ token mtu total, fixed = .roce token mtu total →
    ∃ start, start < total.val ∧ n = start + size ∧ size = min mtu.val (total.val - start)

/-- **What a new data packet of a sender has.** -/
structure Made (fixed : Transport) (made : image.PacketDescriptor) : Prop where
  kind : kindOf made.kind = .data
  size : fixed.least ≤ made.size_bytes.val
  ends : ∀ n, edgeOf made = some n → fixed.Ends n
  /-- A constant source makes packets of one size. -/
  whole : ∀ size lead, fixed = .constant size lead → made.size_bytes = size
  /-- Only a Swift sender makes packets of Swift. -/
  dated : SwitchArm.dated made.kind = true → ∃ timer mtu total least most scale, fixed = .swift timer mtu total least most scale
  attempt : ∀ n, edgeOf made = some n → fixed.Attempt made.size_bytes.val n
  falcon : falconPacket made.kind = fixed.isFalcon

theorem constant_new {node : event.NodeId} {nodes stop seq seq' at' : U64} {parent : event.Event}
    {packet made : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    (run : scalar.source.constant node nodes stop parent packet g seq = ok (.Ok (some (made, at')), g', seq')) :
    Made (fixedOf g).2 made := by
  obtain ⟨_, c, is, size, kind⟩ := Sizes.constant run
  refine ⟨by rw [kind]; rfl, ?_, by simp [edgeOf, kind], fun all lead fixed => ?_, by simp [SwitchArm.dated, kind],
    by simp [edgeOf, kind], by simp [fixedOf, kind, is, Transport.isFalcon, falconPacket]⟩
  · simp [fixedOf, is, Transport.least, size]
  · simp only [fixedOf, is] at fixed
    cases fixed
    exact size

theorem roce_new {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {next sourced next' sourced' : U64} {link : image.LinkDescriptor} {rows rows' : scalar.host.RoceRows}
    {f : scalar.host.pair.Frame}
    (run : scalar.host.pair.go_back_n_frame c g r next sourced link rows = ok (.Ok f, g', r', next', sourced', rows'))
    (whole : (roce r).Whole) (inside : r.next_psn.val < r.pacer.total_bytes.val) : Made (roce r).fixed f.data := by
  obtain ⟨e, built, start, size⟩ := Sizes.roce_frame run
  have built := Completion.same built
  have edge : (roce r).edge e.psn.val := start ▸ whole.next
  rw [← built]
  refine ⟨rfl, edge.least (start ▸ inside) size, fun n ends => ⟨fun mtu total grid => ?_, fun _ _ _ is => nomatch is⟩, fun _ _ is => (nomatch is), nofun,
    fun n ends token mtu total is => by cases ends; cases is; exact ⟨e.psn.val, start ▸ inside, rfl, size⟩, rfl⟩
  cases ends; cases grid
  exact edge.next size

/-- A packet of selective retransmission starts at a multiple of the MTU. -/
theorem selective_new {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {r r' : image.RoceGenerator}
    {s s' : roce_selective.RoceSelectiveSenderState} {next sourced next' sourced' : U64} {link : image.LinkDescriptor}
    {rows rows' : scalar.host.RoceRows} {f : scalar.host.pair.Frame}
    {ctrl ctrl' : Option nscc.NsccSender}
    (run : scalar.host.pair.selective_frame c g r s ctrl next sourced link rows =
      ok (.Ok f, g', r', s', ctrl', next', sourced', rows'))
    (inside : ∀ ord, roce_selective.next_ordinal r s = ok (some ord) →
      ord.val * r.pacer.mtu_bytes.val < r.pacer.total_bytes.val) : Made (roce r).fixed f.data := by
  obtain ⟨e, ord, built, chosen, start, size⟩ := Sizes.selective_frame run
  have at' : e.psn.val = ord.val * r.pacer.mtu_bytes.val := by
    have product := UScalar.mul_equiv ord r.pacer.mtu_bytes
    rw [show UScalar.mul ord r.pacer.mtu_bytes = ok e.psn from start] at product
    simp only [Result.match.ok] at product
    exact product.2.1
  have edge : Edge r.pacer.mtu_bytes.val r.pacer.total_bytes.val e.psn.val := .inr (at' ▸ Nat.mul_mod_left _ _)
  have size : e.bytes.val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - e.psn.val) :=
    at' ▸ Sizes.ordinal_size size
  have built := Completion.same built
  rw [← built]
  refine ⟨rfl, edge.least (at' ▸ inside ord chosen) size, fun n ends => ⟨fun mtu total grid => ?_, fun _ _ _ is => nomatch is⟩, fun _ _ is => (nomatch is), nofun,
    fun n ends token mtu total is => by cases ends; cases is; exact ⟨e.psn.val, at' ▸ inside ord chosen, rfl, size⟩, rfl⟩
  cases ends; cases grid
  exact edge.next size

theorem hpcc_new {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {next sourced count now now' : U64}
    {node : event.NodeId} {flow flow' : event.FlowId} {sent : roce.RoceEmission × U64} {timer : Option U64} {res}
    {made : image.PacketDescriptor}
    (run : scalar.hpcc.emit g q next sourced node count now' flow = ok (.Ok (sent, timer), res))
    (built : scalar.hpcc.data_packet flow' now sent.1 sent.2 = ok (.Ok made)) (whole : (hpcc q).Whole)
    (inside : q.next_psn.val < q.pacer.total_bytes.val) : Made (hpcc q).fixed made := by
  obtain ⟨start, wire, size⟩ := Sizes.hpcc_emit _ run _ _ rfl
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
  refine ⟨kind, ?_, fun n ends => ⟨fun mtu total grid => ?_, fun _ _ _ is => nomatch is⟩, fun _ _ is => (nomatch is), fun is => (nomatch other.symm.trans is),
    (fun _ _ _ _ _ is => nomatch is), ?_⟩
  · rw [bytes, wire]
    exact Nat.add_le_add_right (edge.least inside size) _
  · rw [ends'] at ends
    cases ends; cases grid
    rw [start]
    exact edge.next size
  · change falconPacket made.kind = false
    unfold edgeOf at ends'
    split at ends' <;> simp_all [falconPacket]

theorem swift_new {g g' : image.FlowGeneratorState} {q q' : image.SwiftGenerator}
    {next sourced next' sourced' count : U64} {node : event.NodeId} {parent : event.Event} {flow : event.FlowId}
    {made : image.PacketDescriptor} {timer : Option U64}
    (run : scalar.swift.frame g q next sourced node count parent flow = ok (.Ok (made, timer), g', q', next', sourced'))
    (whole : (swift q).Whole) (inside : q.next_psn.val < q.total_bytes.val) : Made (swift q).fixed made := by
  obtain ⟨size, header, kind⟩ := Sizes.swift_frame run
  exact ⟨by rw [kind]; rfl, whole.next.least inside size, by simp [edgeOf, kind], fun _ _ is => (nomatch is), fun _ => ⟨_, _, _, _, _, _, rfl⟩, (fun _ _ _ _ _ is => nomatch is), by rw [kind]; rfl⟩

/-- A segment carries at least one byte (`Sizes.Full`), and ends within its flow. -/
theorem tcp_new {dctcp : Bool} {mss total : U64} {made : image.PacketDescriptor} {header : image.TcpDataHeader}
    (kind : made.kind = .TcpData header) (full : 1 ≤ made.size_bytes.val)
    (within : header.sequence.val + made.size_bytes.val ≤ total.val) : Made (.tcp dctcp mss total) made := by
  refine ⟨by rw [kind]; rfl, full, fun n ends => ⟨fun _ _ grid => (nomatch grid), fun _ _ _ is => ?_⟩, fun _ _ is => (nomatch is), by simp [SwitchArm.dated, kind],
    (fun _ _ _ _ _ is => nomatch is), by rw [kind]; rfl⟩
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

/-- The receiver table used when a host makes an NSCC acknowledgment. -/
def selectiveRow (s : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) (base : U64) : Prop :=
  (flow, base) ∈ ((recorded s).map (·.2)).getD []

def SelectiveReply (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  ∃ s ∈ net.host_states.val, ∃ base, selectiveRow s.roce_selective flow base

/-- The flow is that of a stage of a collective. -/
def Noticed (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  ∃ h ∈ net.host_states.val, ∃ (k : Nat) (g : image.FlowGeneratorState) (r : image.CollectiveStage) (w : image.CollectiveStageIdentity),
    h.generators.val[k]? = some g ∧ h.stages.val[k]? = some (some r) ∧ r.role = .Collective w ∧ g.flow = flow

/-- The flow has a Swift sender, or a packet of the image that is one of Swift. The validator refuses such a packet without a Swift sender. -/
def Swifted (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  (∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val, g.flow = flow ∧ ∃ q, g.kind = .Swift q) ∨
    ∃ q ∈ net.initial_packets.val, q.flow = flow ∧ SwitchArm.dated q.kind = true

/-- A reply keeps the base size, with room only for the blocks of
a TCP selective acknowledgement. Zero blocks add no bytes. -/
def ReplySize (base size : U64) : Prop :=
  ∃ blocks ≤ SackSpec.maxBlocks, size.val = base.val + SackSpec.optionBytes blocks

theorem ReplySize.base (size : U64) : ReplySize size size := ⟨0, Nat.zero_le _, rfl⟩

theorem ReplySize.le {base size : U64} (sizeOf : ReplySize base size) : base.val ≤ size.val := by
  obtain ⟨_, _, eq⟩ := sizeOf
  rw [eq]
  exact Nat.le_add_right ..

/-- A receiver can still owe an ACK for data received before the cut.
    No data need still be resident when the deadline arrives. -/
def AckOwed (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  ∃ s ∈ net.host_states.val, ∃ r, (flow, r) ∈ (receiversOf s).falcon ∧
    ∃ d ∈ r.ack_due_ns, d.val ≤ net.stop_time_ns.val

def Answerable (net : image.SimulationImage) (g : image.FlowGeneratorState) : Prop :=
  ¬Idle g ∨ (fixedOf g).2.isFalcon = true ∧ AckOwed net g.flow

/-- **What the maker of a new packet owes**, for the validator's channel check. Data
    comes from a sender that was not done when the run began, and has at least the
    size of its least packet. A packet of a constant source has the size of the source.
    The timer of a compute stage is a source of 0 bytes. A reply has its receiver's base size plus any SACK options, and answers data
    of such a sender, data of the image, or data still owed an ACK. A reply with an edge is one of Go-back-N or
    HPCC, and its flow has no selective records. An NSCC ACK has a selective receiver. A stage message is for a stage of a
    collective. No handler makes a timer token. -/
def FitsBy (net : image.SimulationImage) (cumulative : event.FlowId → Prop) (t : SwitchArm.Facts) : Prop :=
  (∀ n, t.edge = some n → Edged net t.flow n) ∧ (t.dated = true → Swifted net t.flow) ∧
  let sends (P : image.FlowGeneratorState → Prop) := ∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val,
    g.flow = t.flow ∧ ¬Idle g ∧ P g
  match t.kind with
  | .data => sends fun g => (fixedOf g).2.least ≤ t.size.val ∧ (∀ size lead, (fixedOf g).2 = .constant size lead → 0 < size.val → t.size = size) ∧
      (∀ n, t.edge = some n → (fixedOf g).2.Attempt t.size.val n) ∧ (fixedOf g).2.isFalcon = t.falcon
  | .feedback => ((∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val,
      g.flow = t.flow ∧ Answerable net g ∧ (fixedOf g).2.isFalcon = t.falcon) ∨
      ∃ q ∈ net.initial_packets.val, q.flow = t.flow ∧ forward q.kind = true ∧ falconPacket q.kind = t.falcon) ∧
      (∃ s ∈ net.host_states.val, ∃ base : U64, (t.flow, base) ∈ replies (receiversOf s) s.roce_selective ∧ ReplySize base t.size) ∧
      (∀ n, t.edge = some n → cumulative t.flow) ∧ (t.nscc = true → SelectiveReply net t.flow)
  | .stageNotify => Noticed net t.flow
  | .rocePacingTimer | .roceTrimmed => False
  | .pfc _ => True

/-- A cumulative reply comes from a Go-back-N or HPCC receiver. Keeping
    its row matters in an adaptive image because these replies would
    take the fixed reverse route. -/
def Answered (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  Cumulative net flow ∧ (Routing.adaptive net = true →
    ∃ s ∈ net.host_states.val, ∃ r ∈ (receiversOf s).roce, r.flow = flow)

def Fits (net : image.SimulationImage) : SwitchArm.Facts → Prop := FitsBy net (Answered net)

theorem Fits.ordinary {net : image.SimulationImage} (off : Routing.adaptive net = false) :
    Fits net = FitsBy net (Cumulative net) := by
  have eq : Answered net = Cumulative net := by funext flow; simp [Answered, off]
  rw [Fits, eq]

/-- A shortened copy is never a new attempt. -/
theorem Fits.original {net : image.SimulationImage} {t : SwitchArm.Facts} (fits : Fits net t) :
    t.kind ≠ .roceTrimmed := by
  intro header
  have own := fits.2.2
  simp [header] at own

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
    exact ⟨s, inS, g₀, inG, own, fun idle => busy (rest idle), by rw [eq]; exact ⟨new.size, fun _ _ is _ => new.whole _ _ is, new.attempt, new.falcon.symm⟩⟩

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
    (given : ∀ q ∈ net.initial_packets.val, forward q.kind = true → ∀ s ∈ net.host_states.val,
      ∀ g ∈ s.generators.val, g.flow = q.flow → (∃ u, g.kind = .Tcp u) →
      1 ≤ ((factsOf q).original net).size.val) : Nonempty net (Fits net) := by
  rintro t (⟨⟨q, mem, rfl⟩, _⟩ | fits) kind s inS g inG flow ⟨u, tcp⟩
  · rw [SwitchArm.Facts.original_flow] at flow
    exact given q mem ((original_data net q).mp kind) s inS g inG flow ⟨u, tcp⟩
  · have := fits.2.2
    simp only [kind] at this
    obtain ⟨s₀, inS₀, g₀, inG₀, own, _, least, _⟩ := this
    cases single s₀ inS₀ g₀ inG₀ s inS g inG (own.trans flow.symm)
    simpa only [fixedOf, tcp, Transport.least] using least

/-- The size of an attempt follows from the sender, because the flow has one. -/
theorem attempt_bytes {net : image.SimulationImage} (single : Single net) {s : image.HostState} {g : image.FlowGeneratorState}
    (inS : s ∈ net.host_states.val) (inG : g ∈ s.generators.val) {token : event.PayloadId} {mtu total : U64}
    (roce : (fixedOf g).2 = .roce token mtu total) (paired : ¬Cumulative net g.flow) (psn : Nat) :
    (SwitchArm.originalBytes net g.flow psn).val = min mtu.val (total.val - psn) := by
  unfold SwitchArm.originalBytes
  rw [ite_eq_right (by rw [SwitchArm.paired_iff.mpr (Paired.of_not paired)]; simp)]
  have mem : fixedOf g ∈ net.host_states.val.flatMap fun h => h.generators.val.map fixedOf :=
    List.mem_flatMap.mpr ⟨s, inS, List.mem_map_of_mem inG⟩
  have named : ∀ row, (net.host_states.val.flatMap fun h => h.generators.val.map fixedOf).find? (fun row => row.1 = g.flow) = some row →
      row.2 = .roce token mtu total := by
    intro row found
    have flow : row.1 = g.flow := by simpa using List.find?_some found
    obtain ⟨s', inS', there⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
    obtain ⟨g', inG', rfl⟩ := List.mem_map.mp there
    obtain rfl := single s' inS' g' inG' s inS g inG flow
    exact roce
  dsimp only
  split
  · rename_i found
    cases named _ found
    rfl
  · rename_i other
    cases found : (net.host_states.val.flatMap fun h => h.generators.val.map fixedOf).find? (fun row => row.1 = g.flow) with
    | none => exact absurd (List.find?_eq_none.mp found _ mem) (by simp [fixedOf])
    | some row =>
      obtain ⟨flow, sender⟩ := row
      obtain rfl : sender = _ := named _ found
      exact absurd found (other _ _ _ _)

/-- **`Attempts` holds**, if each selective pair has a RoCE sender with an MTU of at most 32 bits. The validator checks
    this, and that each data packet of the image is a whole attempt of its sender. -/
theorem attempts {net : image.SimulationImage} (single : Single net)
    (pairs : ∀ flow, ¬Cumulative net flow → ∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val, g.flow = flow ∧
      ∃ token mtu total, (fixedOf g).2 = .roce token mtu total ∧ 0 < mtu.val ∧ mtu.val < 2 ^ 32)
    (given : ∀ q ∈ net.initial_packets.val, forward q.kind = true → ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val,
      g.flow = q.flow → ∀ n, ((factsOf q).original net).edge = some n →
        (fixedOf g).2.Attempt ((factsOf q).original net).size.val n) : Attempts net (Fits net) := by
  intro d h kind selective told
  obtain ⟨s, inS, g, inG, flow, token, mtu, total, roce, positive, small⟩ := pairs _ selective
  have ends : (factsOf d).edge = some (h.psn.val + d.size_bytes.val) := by simp [factsOf, edgeOf, kind]
  have data : (factsOf d).kind = .data := by simp [factsOf, kindOf, kind]
  obtain ⟨start, inside, eq, size⟩ : ∃ start, start < total.val ∧ h.psn.val + d.size_bytes.val = start + d.size_bytes.val ∧
      d.size_bytes.val = min mtu.val (total.val - start) := by
    rcases told with ⟨⟨q, mem, is⟩, _⟩ | fits
    · have own : g.flow = q.flow := flow.trans ((congrArg SwitchArm.Facts.flow is).symm.trans (SwitchArm.Facts.original_flow net _))
      have := given q mem ((original_data net q).mp (is ▸ data)) s inS g inG own _ (is ▸ ends)
      rw [is] at this
      exact this _ _ _ roce
    · have sends := fits.2.2
      simp only [data] at sends
      obtain ⟨s', inS', g', inG', own, _, _, _, attempt, _⟩ := sends
      obtain rfl := single s' inS' g' inG' s inS g inG (own.trans flow.symm)
      exact attempt _ ends _ _ _ roce
  obtain rfl := Nat.add_right_cancel eq
  refine ⟨UScalar.eq_of_val_eq ?_, ?_, ?_⟩
  · rw [← flow, attempt_bytes single inS inG roce (flow ▸ selective), size]
  · omega
  · omega

/-- A receiver may add option bytes to its base reply. The lower bound
also applies to a reply caused by an imported header. -/
theorem fits_forward_reply {net : image.SimulationImage} {cumulative : event.FlowId → Prop} {x : Completion.Rust} (still : Still net x)
    {slot : Nat} {o : Others} (host : (others x)[slot]? = some o)
    {data : SwitchArm.Facts} {made : image.PacketDescriptor} {base : U64}
    (cause : SwitchArm.Given net data ∨ FitsBy net cumulative data)
    (kind : data.kind = .data) (reply : kindOf made.kind = .feedback) (flow : made.flow = data.flow)
    (swift : SwitchArm.dated made.kind = true → data.dated = true)
    (tag : falconPacket made.kind = data.falcon)
    (size : (made.flow, base) ∈ replies o.receivers o.selective) (enough : ReplySize base made.size_bytes)
    (ack : nsccAck true made.kind = true → selectiveRow o.selective made.flow base)
    (ends : ∀ n, edgeOf made = some n → Edged net made.flow n)
    (plain : ∀ n, edgeOf made = some n → cumulative made.flow) : FitsBy net cumulative (factsOf made) := by
  refine ⟨ends, fun is => ?_, ?_⟩
  · change Swifted net made.flow
    rcases cause with ⟨⟨q, mem, rfl⟩, _⟩ | fits
    · rw [SwitchArm.Facts.original_flow] at flow
      exact .inr ⟨q, mem, flow.symm, by simpa [factsOf] using swift is⟩
    · exact flow ▸ fits.2.1 (swift is)
  simp only [factsOf, reply]
  obtain ⟨s, mem, row⟩ := receiver still host size
  refine ⟨?_, ⟨s, mem, base, row, enough⟩, plain, fun is => ?_⟩
  case refine_2 =>
    have rows := congrArg (·[slot]?) still.records
    simp only [List.getElem?_map, host, Option.map_some] at rows
    obtain ⟨initial, at', fixed⟩ := Option.map_eq_some_iff.mp rows.symm
    refine ⟨_, List.mem_of_getElem? at', base, ?_⟩
    unfold selectiveRow
    rw [fixed]
    exact ack is
  rcases cause with ⟨⟨q, own, rfl⟩, _⟩ | fits
  · rw [SwitchArm.Facts.original_flow] at flow
    exact .inr ⟨q, own, flow.symm, (original_data net q).mp kind, by
      rw [tag]; unfold SwitchArm.Facts.original; split <;> rfl⟩
  · have := fits.2.2
    simp only [kind] at this
    obtain ⟨h, inH, g, inG, own, busy, _, _, _, sender⟩ := this
    exact .inl ⟨h, inH, g, inG, own.trans flow.symm, .inl busy, sender.trans tag.symm⟩

/-- **A reply fits**, if the data that it answers fits or is a packet of the image. -/
theorem fits_reply {net : image.SimulationImage} {cumulative : event.FlowId → Prop} {x : Completion.Rust} (still : Still net x) {slot : Nat} {o : Others}
    (host : (others x)[slot]? = some o) {data made : image.PacketDescriptor}
    (cause : SwitchArm.Given net (factsOf data) ∨ FitsBy net cumulative (factsOf data))
    (kind : kindOf data.kind = .data) (reply : kindOf made.kind = .feedback) (flow : made.flow = data.flow)
    (swift : SwitchArm.dated made.kind = true → SwitchArm.dated data.kind = true)
    (tag : falconPacket made.kind = falconPacket data.kind)
    (size : (made.flow, made.size_bytes) ∈ replies o.receivers o.selective)
    (ack : nsccAck true made.kind = true → selectiveRow o.selective made.flow made.size_bytes)
    (ends : ∀ n, edgeOf made = some n → Edged net made.flow n)
    (plain : ∀ n, edgeOf made = some n → cumulative made.flow) : FitsBy net cumulative (factsOf made) :=
  fits_forward_reply still host cause kind reply flow swift tag size (.base _) ack ends plain

/-! ## Feedback with a cumulative acknowledgment -/

/-- **What the image has for the two kinds of RoCE feedback.** The validator checks both parts:
    a selective pair has no Go-back-N feedback in the image, and no Go-back-N receiver. -/
structure Separate (net : image.SimulationImage) : Prop where
  sent : ∀ q ∈ net.initial_packets.val, kindOf q.kind = .feedback → ∀ n, edgeOf q = some n → Cumulative net q.flow
  apart : ∀ s ∈ net.host_states.val, ∀ row ∈ (receiversOf s).roce.map fun r => (r.flow, r.ack_size_bytes), Cumulative net row.1

/-- The flow of a Go-back-N or HPCC receiver has no selective records. For `fits_reply`. -/
theorem Separate.answered {net : image.SimulationImage} (separate : Separate net) {x : Completion.Rust} (still : Still net x)
    {slot : Nat} {o : Others} (host : (others x)[slot]? = some o) {r : image.RoceReceiverState} (mem : r ∈ o.receivers.roce) :
    Answered net r.flow := by
  have same := congrArg (·[slot]?) still.replies
  simp only [List.getElem?_map, host, Option.map_some] at same
  obtain ⟨s, at', eq⟩ := Option.map_eq_some_iff.mp same.symm
  unfold Receivers.fixed at eq
  simp only [Prod.mk.injEq, List.cons.injEq, and_true] at eq
  have row : (r.flow, r.ack_size_bytes) ∈ (receiversOf s).roce.map fun v => (v.flow, v.ack_size_bytes) :=
    eq.1.2.1 ▸ List.mem_map_of_mem mem
  refine ⟨separate.apart s (List.mem_of_getElem? at') _ row, fun _ => ?_⟩
  obtain ⟨v, mv, pair⟩ := List.mem_map.mp row
  exact ⟨s, List.mem_of_getElem? at', v, mv, (Prod.mk.inj pair).1⟩

theorem Separate.receiver {net : image.SimulationImage} (separate : Separate net) {x : Completion.Rust} (still : Still net x)
    {slot : Nat} {o : Others} (host : (others x)[slot]? = some o) {r : image.RoceReceiverState} (mem : r ∈ o.receivers.roce) :
    Cumulative net r.flow :=
  (separate.answered still host mem).1

/-- **Feedback with an edge is of a flow without selective records**, for a packet of the image and
    for a new one. -/
theorem cumulative_feedback {net : image.SimulationImage} (separate : Separate net) (t : SwitchArm.Facts)
    (fits : SwitchArm.Given net t ∨ Fits net t) (kind : t.kind = .feedback) (n : Nat) (ends : t.edge = some n) :
    Cumulative net t.flow := by
  rcases fits with ⟨⟨q, mem, rfl⟩, _⟩ | fits
  · have same := original_eq_of_not_data (by rw [kind]; decide :
        ((factsOf q).original net).kind ≠ .data)
    rw [same] at kind ends ⊢
    exact separate.sent q mem kind n ends
  · have := fits.2.2
    simp only [kind] at this
    exact (this.2.2.1 n ends).1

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
