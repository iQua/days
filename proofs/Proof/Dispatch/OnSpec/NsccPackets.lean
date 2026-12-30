import Proof.Dispatch.OnSpec.HistoryPacket
import Proof.Dispatch.OnSpec.NsccSteps

/-! # The words of an NSCC packet at each cut

A data frame, a shortened header and the NACK for that header name the
same copy. A waiting ACK records its arrival time. Once the link takes it,
every subsequent hop sees the departure stamp. Only the flow and header
matter to these facts, so a mark at a switch is harmless. -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- Fixed parameters of one queue pair. -/
structure Pair where
  source : NodeDescriptor
  place : Nat
  flow : event.FlowId
  conf : SelectiveSpec.Config
  control : NsccSpec.Config

variable {p : Pair} {H H' : Nscc.Sent} {s t : MachineState Rows}
  {d d' : image.PacketDescriptor} {k : image.PacketKind}

/-- A host queue has a cut at which its ACK is still waiting. A switch
    queue and the wire have no such cut. -/
def Receipt (p : Pair) (H : Nscc.Sent) (where_ : Option (MachineState Rows)) (h : nscc.RoceNsccAckHeader) : Prop :=
  ∃ (trip : Trip) (mtu total : U64), mtu.val = p.conf.sender.mtuBytes ∧ total.val = p.conf.sender.totalBytes ∧
    trip.Of p.conf H ∧ match where_ with
    | some s => AckWaits mtu total trip h ∧ Since s trip.arrived
    | none => ∃ left reply, AckLeft mtu total trip left h reply

/-- A plain selective ACK cannot stand in for a stamped one. -/
def Words (p : Pair) (H : Nscc.Sent) (where_ : Option (MachineState Rows)) : image.PacketKind → Prop
  | .RoceData h => Names p.conf H h.psn.val h.sent_time_ns.val h.retransmission
  | .RoceTrimmed h => Names p.conf H h.psn.val h.sent_time_ns.val h.retransmission
  | .RoceSelectiveNack h => Names p.conf H h.acknowledgment.val h.echoed_sent_time_ns.val h.retransmission ∧ h.reason ≠ .Missing
  | .RoceNsccAck h => Receipt p H where_ h
  | .RoceSelectiveAck _ => False
  | _ => True

def Travels (p : Pair) (H : Nscc.Sent) (d : image.PacketDescriptor) : Prop :=
  d.flow = p.flow → Words p H none d.kind

def Waits (p : Pair) (s : MachineState Rows) (H : Nscc.Sent) (d : image.PacketDescriptor) : Prop :=
  d.flow = p.flow → Words p H (some s) d.kind

def Queued (p : Pair) (s : MachineState Rows) (H : Nscc.Sent) (queue : List Seen) : Prop :=
  ∀ time d, some (time, d) ∈ queue → Waits p s H d

/-- The five packet kinds that need an origin. -/
def Watched : image.PacketKind → Prop
  | .RoceData _ | .RoceTrimmed _ | .RoceSelectiveNack _ | .RoceNsccAck _ | .RoceSelectiveAck _ => True
  | _ => False

theorem Watched.carrying (w : Watched k) : Carrying (kindOf k) := by
  cases k <;> first | contradiction | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem irrelevant {where_} (off : ¬Watched k) : Words p H where_ k := by
  cases k <;> first | trivial | exact absurd True.intro off

theorem Travels.later (good : Travels p H d) (more : H <:+ H') : Travels p H' d := by
  intro own
  have old := good own
  cases eq : d.kind <;> rw [eq] at old <;>
    try first | trivial | exact Names.later old more | exact ⟨Names.later old.1 more, old.2⟩
  obtain ⟨trip, mtu, total, m, n, of', wire⟩ := old
  exact ⟨trip, mtu, total, m, n, of'.later more, wire⟩

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {f : Frame Rows}

theorem Waits.later (good : Waits p s H d) (step : Crossing r s f t) (more : H <:+ H') : Waits p t H' d := by
  intro own
  have old := good own
  cases eq : d.kind <;> rw [eq] at old <;>
    try first | trivial | exact Names.later old more | exact ⟨Names.later old.1 more, old.2⟩
  obtain ⟨trip, mtu, total, m, n, of', wait, past⟩ := old
  exact ⟨trip, mtu, total, m, n, of'.later more, wait, past.moves step⟩

theorem Queued.later {q : List Seen} (good : Queued p s H q) (step : Crossing r s f t) (more : H <:+ H') :
    Queued p t H' q :=
  fun time d mem => (good time d mem).later step more

/-- The service stamp is made exactly once. -/
theorem Waits.leaves {now : U64} (good : Waits p s H d) (step : Crossing r s f t)
    (clock : f.parent.key.timeNs = now.val) (early : r.net.stop_time_ns.val ≤ NsccProof.maxTimeNs) :
    Travels p H (nsccWrite true now d) := by
  intro own
  have old := good own
  change Words p H none (nsccKind true now d.kind)
  cases eq : d.kind <;> rw [eq] at old <;> try exact old
  obtain ⟨trip, mtu, total, m, n, of', wait, past⟩ := old
  obtain ⟨hdr, reply, sent, words⟩ := wait.departure (now := now) ((past _ step.live).trans_eq clock)
    (clock ▸ step.early.trans early)
  simp only [nsccKind, ↓reduceIte, sent]
  exact ⟨trip, mtu, total, m, n, of', now.val, reply, words⟩

theorem Travels.cut {h : image.RoceDataHeader} {last : Bool} {cut : image.RoceTrimmedHeader}
    (good : Travels p H d) (old : d.kind = .RoceData h) (flow : d'.flow = d.flow)
    (new : d'.kind = .RoceTrimmed cut) (made : trim.trimmed_header h last = ok cut) : Travels p H d' := by
  intro own
  have names := good (flow.symm.trans own)
  obtain ⟨psn, sent, again⟩ := trimmed_keeps made
  simp only [old, new, Words, psn, sent, again] at names ⊢
  exact names

/-- Even when an upstream completion remembers the long copy, the packet
    on the downstream link names the very same emission. -/
theorem Travels.transmitted {y : Rust} {i : Nat}
    (good : Travels p H (unmarked (SwitchArm.transmitted y i d))) : Travels p H d := by
  unfold SwitchArm.transmitted StoreProof.sent at good
  split at good
  · rename_i _ hdr _ kind
    split at good
    · exact good
    · intro own
      rw [kind]
      exact good own
  · exact good

theorem served {e : DaysExecutor.Event} {time : Option Nat} (step : Crossing r s f t)
    (child : e ∈ f.result.children) (remote : e.kind = .remoteArrival)
    (carried : Carries r e d) (busy : f.result.nextState.committedService = [e.payload])
    (packet : f.result.nextState.privateState.serving = [some (time, d')]) (good : Travels p H d') : Travels p H d := by
  obtain ⟨_, rfl⟩ := step.served child remote carried busy packet
  exact good.transmitted

end DispatchProof.OnSpec.Nscc
