import Proof.Dispatch.OnSpec.HistoryRelay
import Proof.Dispatch.OnSpec.BbrSegments
import Proof.Dispatch.OnSpec.TcpReceiver

/-! # The packets of one flow with BBR

BBR keeps one record for each packet, so it needs that each acknowledgment names boundaries of packets (`Whole.Ack`). The receiver supplies
this if each segment that arrives is a whole packet. `Travels` says both of the packets on their way, and `Hearing` is the state of the
receiver. No switch changes them (`relays`). A packet of the flow exists only after the start (`awake`). -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime
open Completion SwitchArm HostArm

/-- A flow with BBR: its place in the network, and the parameters with which it starts. -/
structure Flow where
  source : DaysExecutor.NodeDescriptor
  place : Nat
  flow : event.FlowId
  token : event.PayloadId
  mss : Nat
  total : Nat
  seed : Nat
  key : Nat
  rtt : Option Nat

variable {p : Flow} {d : image.PacketDescriptor} {row row' : Option image.SackReply} {awake awake' : Prop}

/-- Both edges of a block are boundaries of packets. -/
def Blocks (p : Flow) (list : List SackSpec.Range) : Prop := ∀ b ∈ list, BbrProof.Edge p.mss p.total b.1 ∧ BbrProof.Edge p.mss p.total b.2

/-- What a packet of the flow says, by its kind. `row` holds the blocks of an acknowledgment. -/
def Says (p : Flow) (size : Nat) (row : Option image.SackReply) : image.PacketKind → Prop
  | .TcpData h => Piece p.mss p.total h.sequence.val (h.sequence.val + size)
  | .TcpAck h => BbrProof.Edge p.mss p.total h.acknowledgment.val
  | .TcpSackAck h => BbrProof.Edge p.mss p.total h.acknowledgment.val ∧
      ∃ v, row = some v ∧ SackTable.tagged v = false ∧ Blocks p ((v.ranges.val.take h.block_count.val).map SackProof.pair)
  | _ => True

/-- The kinds about which `Says` says something. -/
def Tells : image.PacketKind → Prop
  | .TcpData _ | .TcpAck _ | .TcpSackAck _ => True
  | _ => False

theorem Tells.carrying {k : image.PacketKind} (w : Tells k) : Carrying (kindOf k) := by
  cases k <;> first | contradiction | exact .inl rfl | exact .inr (.inl rfl)

/-- **A packet of the flow on its way**, or in a queue. -/
def Travels (p : Flow) (awake : Prop) (d : image.PacketDescriptor) (row : Option image.SackReply) : Prop :=
  d.flow = p.flow → Tells d.kind → awake ∧ Says p d.size_bytes.val row d.kind

theorem Travels.later (old : Travels p awake d row) (more : awake → awake') : Travels p awake' d row :=
  fun flow tells => ⟨more (old flow tells).1, (old flow tells).2⟩

theorem Travels.quiet (off : ¬Tells d.kind) : Travels p awake d row := fun _ tells => (off tells).elim

theorem Travels.foreign (off : d.flow ≠ p.flow) : Travels p awake d row := fun own => (off own).elim

/-- **No switch changes what a packet says.** -/
theorem relays : History.Relays (Travels p awake) where
  plain old := old
  cut {d row} net link size old := by
    unfold SwitchArrive.reshaped
    split
    · intro _ tells; exact tells.elim
    · exact old
  control off := .quiet fun tells => off tells.carrying
  sent {y i d row} old := by
    unfold SwitchArm.transmitted StoreProof.sent at old
    split at old
    · rename_i _ hdr _ kind
      split at old
      · exact old
      · intro _ tells; rw [kind] at tells; exact tells.elim
    · exact old
  handed {d row target} old sent flow tells := by
    obtain ⟨on, words⟩ := old flow tells
    refine ⟨on, ?_⟩
    cases kind : d.kind <;> rw [kind] at words tells <;> try exact words
    case TcpSackAck h =>
      obtain ⟨edge, v, rfl, off, blocks⟩ := words
      obtain ⟨_, eq, next⟩ := sent (by rw [kind]; rfl)
      cases eq
      rw [off] at next
      exact ⟨edge, v, next, off, blocks⟩

/-! ## The receiver -/

/-- **The receiver of the flow** has a frontier and blocks at boundaries of packets, in each host that has a row for the flow. -/
def Hearing (p : Flow) (table : image.TcpReceivers) : Prop :=
  ∀ r ∈ (tcpRows table).val, r.flow = p.flow → sacked table p.flow false = true ∧
    ∀ rows, table = .WithSack rows → ∀ held, (p.flow, held) ∈ rows.receivers.entries →
      BbrProof.Received p.mss p.total ⟨r.next_expected_sequence.val, SackProof.Ring.view held.recent⟩

/-- The senders of a host play no part. -/
theorem Hearing.congr {t t' : image.TcpReceivers} (same : receiverSide t' = receiverSide t) (old : Hearing p t) : Hearing p t' := by
  cases t with
  | Plain rows => cases t' with
    | Plain rows' => obtain rfl := image.TcpReceivers.Plain.inj same; exact old
    | WithSack => cases same
  | WithSack rows => cases t' with
    | Plain => cases same
    | WithSack rows' =>
      have same := image.TcpReceivers.WithSack.inj same
      simp only [image.SackHost.mk.injEq, true_and, and_true] at same
      obtain ⟨rows_eq, receivers_eq⟩ := same
      intro r mem own
      obtain ⟨on, each⟩ := old r (by change r ∈ rows.rows.val; rw [← rows_eq]; exact mem) own
      refine ⟨(sacked_alike (by rw [receivers_eq]) _).trans on, fun q is held inside => ?_⟩
      cases is
      exact each rows rfl held (receivers_eq ▸ inside)

variable {net : image.SimulationImage} {node : event.NodeId} {flow : event.FlowId} {start size : U64} {table t : image.TcpReceivers}
  {position : Usize} {r r' : image.TcpReceiverState} {advance : U64} {found : Option sack.SackBlocks}

/-- **A segment of another flow** leaves the receiver alone. -/
theorem Hearing.apart (old : Hearing p table) (named : r.flow = flow) (at' : (tcpRows table).val[position.val]? = some r)
    (M : Merges node flow start size table position r t r' advance found) (all : Ranged net table)
    (within : ∀ n, Transfer net flow n → start.val + size.val ≤ n) (off : flow ≠ p.flow) : Hearing p t := by
  cases M with
  | @plain r' advance row receives =>
    have kept : r'.flow = r.flow := (received_fixed receives).1
    have rows : ∀ q ∈ ((tcpRows table).set position r').val, q.flow = p.flow → q ∈ (tcpRows table).val := by
      intro q mem own
      rw [Slice.set_val_eq] at mem
      rcases List.mem_or_eq_of_mem_set mem with was | rfl
      · exact was
      · exact absurd (named.symm.trans (kept.symm.trans own)) off
    cases table with
    | Plain rows' => intro q mem own; cases (old q (rows q mem own) own).1
    | WithSack rows' =>
      intro q mem own
      obtain ⟨on, each⟩ := old q (rows q mem own) own
      exact ⟨(sacked_alike rfl _).trans on, fun q' is held inside => by cases is; exact each rows' rfl held inside⟩
  | @sack rows' held held' back stop frontier advance blocks row is mine ends merges moves tells =>
    obtain ⟨_, _, _, _, merged, _⟩ := Merges.merged (.sack row is mine ends merges moves tells) named at' all within row
    intro q mem own
    have on := merged.sacked p.flow
    obtain ⟨rows, before, held, later, held', rfl, split, _, _, kept, eq⟩ := merged
    rw [eq] at mem on ⊢
    have mem : q ∈ (rows.rows.set position _).val := mem
    rw [Slice.set_val_eq] at mem
    rcases List.mem_or_eq_of_mem_set mem with was | rfl
    · obtain ⟨was', each⟩ := old q was own
      refine ⟨on.trans was', fun q' is x inside => ?_⟩
      cases is
      refine each rows rfl x ?_
      rw [split]
      simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at inside ⊢
      exact inside.imp_right (Or.imp_left fun h => absurd h.1.symm off)
    · rw [kept] at own; exact absurd (named.symm.trans own) off

/-- **A whole packet of the flow arrives**, and the answer names boundaries of packets. -/
theorem Hearing.segment (old : Hearing p table) (named : r.flow = flow) (at' : (tcpRows table).val[position.val]? = some r)
    (M : Merges node flow start size table position r t r' advance found) (all : Ranged net table)
    (within : ∀ n, Transfer net flow n → start.val + size.val ≤ n) (own : flow = p.flow)
    (piece : Piece p.mss p.total start.val (start.val + size.val)) {dctcp : Bool} {packet reply : image.PacketDescriptor} {sent : U64}
    {id : event.PayloadId} {blocks : Option image.SackReply} (some' : packet.size_bytes = size)
    (A : Attached (acknowledgment dctcp packet sent r' id) found reply blocks) :
    Hearing p t ∧ Says p reply.size_bytes.val blocks reply.kind := by
  subst own
  obtain ⟨on, each⟩ := old r (List.mem_of_getElem? at') named
  obtain ⟨n, s, b, transfer, merged, _, rfl, told, count⟩ := M.merged named at' all within on
  have ranged := merged.ranged named at' transfer all
  have still := merged.sacked p.flow
  obtain ⟨rows, before, held, later, held', rfl, split, holds, holds', kept, rfl⟩ := merged
  have was : BbrProof.Received p.mss p.total s := by
    have := each rows rfl held (by rw [split]; simp)
    rwa [holds.edge, holds.view] at this
  have now : BbrProof.Received p.mss p.total (s.receive start.val (start.val + size.val)) := by
    obtain ⟨_, k, eq, stop⟩ := piece
    rw [stop, eq]
    exact was.receive k
  refine ⟨?_, ?_⟩
  · obtain ⟨lone, keys, _⟩ := ranged _ rfl
    intro q mem own
    refine ⟨still.trans on, fun q' is x inside => ?_⟩
    cases is
    have new : r' ∈ (rows.rows.set position r').val := by
      rw [Slice.set_val_eq]
      exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1)
    obtain rfl := List.inj_on_of_nodup_map lone mem new (own.trans (by rw [kept]; exact named.symm))
    have here : (p.flow, held') ∈ before ++ (p.flow, held') :: later := by simp
    have same := List.inj_on_of_nodup_map keys inside here rfl
    cases same
    rw [holds'.edge, holds'.view]
    exact now
  · have edge : r'.next_expected_sequence.val = (s.receive start.val (start.val + size.val)).frontier := holds'.edge
    have front : BbrProof.Edge p.mss p.total r'.next_expected_sequence.val := edge ▸ now.frontier
    cases A with
    | plain => exact front
    | blocks _ kind =>
      cases kind
      refine ⟨front, _, rfl, ?_, ?_⟩
      · have : size.val ≠ 0 := by have := piece.1; omega
        simp only [SackTable.tagged, decide_eq_false_iff_not]
        intro zero
        rw [some'] at zero
        exact this (by rw [zero]; rfl)
      · intro x mem
        have small : (UScalar.cast .U8 b.count).val = b.count.val := by
          have : b.count.val ≤ 4 := by rw [count]; exact List.length_take_le _ _
          simp only [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (lt_of_le_of_lt this (by decide))
        change x ∈ (b.ranges.val.take (UScalar.cast .U8 b.count).val).map _ at mem
        rw [small] at mem
        have mem : x ∈ SackProof.blocksOf b := mem
        rw [told] at mem
        exact now.held x (List.mem_of_mem_take mem)

end DispatchProof.OnSpec.Bbr
