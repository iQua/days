import Proof.Dispatch.OnSpec.NsccPackets

/-! # Specification state at a cut of one NSCC flow

The sender is either waiting for its stage, or has a history, a counter
budget, a clock and one particular specification state. The same state is
the output of one row and the input of the next. The receiver can see an
arbitrary subset of the copies in the history. -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState RoceSelectiveReceiverState)
open SelectiveProof (conf)
open NsccProof (configOf)

inductive Book where
  | sleeping
  | active (sent : Nscc.Sent) (budget at_ : Nat) (sender : NsccSpec.Sender)

def Book.copies : Book → Nscc.Sent
  | .sleeping => []
  | .active sent _ _ _ => sent

/-- The last-hop bit distinguishes the two trim reasons. -/
def reason (header : image.RoceSelectiveNackHeader) : NsccSpec.TrimReason :=
  match header.reason with
  | .TrimmedLastHop => .trimmedLastHop
  | _ => .trimmed

/-- The sender rule at the time of the dispatch. Only `frame` adds a copy.
    Receiver actions do not change the sender book. The ACK rule takes
    exactly the trip and departure time decoded from the wire. -/
inductive Rule (p : Pair) (stop now : Nat) : Book → Book → Prop
  | still {h} : Rule p stop now h h
  | start : Rule p stop now .sleeping (.active [] 0 now (NsccSpec.initSender p.control now false))
  | tick {H budget at_ q} : Rule p stop now (.active H budget at_ q)
      (.active H budget (max at_ now) (NsccSpec.tick p.conf p.control now stop q))
  | frame {H budget at_ q q' ord end_ packet timer}
      (turn : Serves q at_ now stop)
      (names : Names p.conf ((ord, now) :: H) packet.psn now packet.retransmission)
      (built : NsccSpec.frame p.conf p.control now end_ stop q = some (q', packet, timer)) :
      Rule p stop now (.active H budget at_ q) (.active ((ord, now) :: H) (budget + packet.bytes) end_ q')
  | ack {H budget at_ q budget' q' timers trip left mtu total hdr reply}
      (mtu' : mtu.val = p.conf.sender.mtuBytes) (total' : total.val = p.conf.sender.totalBytes)
      (origin : Trip.Of p.conf H trip) (words : AckLeft mtu total trip left hdr reply)
      (step : NsccSpec.ack p.conf p.control now stop (trip.packet left) q = some (q', timers)) :
      Rule p stop now (.active H budget at_ q) (.active H budget' (max at_ now) q')
  | nack {H budget at_ q budget' q' timers} {r : image.RoceGenerator} {hdr : image.RoceSelectiveNackHeader}
      (mtu : r.pacer.mtu_bytes.val = p.conf.sender.mtuBytes)
      (names : Names p.conf H hdr.acknowledgment.val hdr.echoed_sent_time_ns.val hdr.retransmission)
      (trimmed : hdr.reason ≠ .Missing)
      (step : (NsccSpec.nack p.conf p.control now stop (reason hdr) hdr.retransmission (SelectiveProof.nackOf r hdr) q).map
        NsccProof.onClock = some (q', timers)) :
      Rule p stop now (.active H budget at_ q) (.active H budget' (max at_ now) q')
  | timeout {H budget at_ q budget' q' generation timers}
      (step : NsccProof.onClock (NsccSpec.timeout p.conf p.control now stop generation q) = (q', timers)) :
      Rule p stop now (.active H budget at_ q) (.active H budget' (max at_ now) q')

variable {p : Pair} {stop now : Nat} {h h' : Book} {node : NodeDescriptor}

theorem Rule.extendsHistory (a : Rule p stop now h h') : h.copies <:+ h'.copies := by
  cases a <;> first | exact List.suffix_refl _ | exact ⟨[_], rfl⟩

/-- The only sender rule that can be followed by a stage start of this
    same flow at the same event is an unchanged sleeping sender. -/
theorem Rule.to_sleep (a : Rule p stop now h .sleeping) : h = .sleeping := by cases a; rfl

/-- The sender changes only at the LP that owns it. -/
structure Change (p : Pair) (stop now : Nat) (node : NodeDescriptor) (h h' : Book) : Prop where
  rule : Rule p stop now h h'
  owner : node ≠ p.source → h' = h

theorem Change.still : Change p stop now node h h := ⟨.still, fun _ => rfl⟩

/-- The exact obligation of an unreleased sender. The validator supplies
    this for any table containing its unchanged recovery and control rows. -/
structure CanStart (p : Pair) (stop : Nat) (g : image.FlowGeneratorState) (r : image.RoceGenerator)
    (s : RoceSelectiveSenderState) (n : nscc.NsccSender) : Prop where
  fresh : SelectiveProof.Fresh g r s
  begins : ∀ {sel sel' host now child g'}, recordFor sel g.flow = some s → controlFor sel g.flow = some n →
    scalar.stage.start_roce g sel host now = ok (child, g', sel') →
    ∃ r' n', g'.kind = .Roce r' ∧ controlFor sel' g.flow = some n' ∧
      conf r' s = p.conf ∧ configOf n'.config = p.control ∧
      Known g' r' s n' stop [] 0 now.val (NsccSpec.initSender p.control now.val false)

variable {m m' : MachineState Rows} {g : image.FlowGeneratorState} {r : image.RoceGenerator}
  {s : RoceSelectiveSenderState} {n : nscc.NsccSender} {sel sel' : Option HostSelectiveRoceState}
  {gens : List image.FlowGeneratorState} {stages : Records}

/-- At an active sender both the specification state and the time bound
    travel from the previous cut. -/
inductive Phase (p : Pair) (stop : Nat) (m : MachineState Rows) (asleep : Prop)
    (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : RoceSelectiveSenderState) (n : nscc.NsccSender) : Book → Prop
  | sleeping (off : asleep) (ready : CanStart p stop g r s n) : Phase p stop m asleep g r s n .sleeping
  | active {H budget at_ q} (on : ¬asleep) (known : Known g r s n stop H budget at_ q) (clock : Occupied m p.source.id at_) :
      Phase p stop m asleep g r s n (.active H budget at_ q)

/-- The concrete sender and the two records of its flow at their fixed position. -/
def Sender (p : Pair) (stop : Nat) (m : MachineState Rows) (h : Book) (sel : Option HostSelectiveRoceState)
    (gens : List image.FlowGeneratorState) (stages : Records) : Prop :=
  ∃ g r s n, gens[p.place]? = some g ∧ g.flow = p.flow ∧ g.kind = .Roce r ∧
    recordFor sel g.flow = some s ∧ controlFor sel g.flow = some n ∧
    conf r s = p.conf ∧ configOf n.config = p.control ∧ Phase p stop m (OnSpec.Dormant stages p.place) g r s n h

/-- The row read by the receiver search always has a counter. -/
def Peer (p : Pair) (H : Nscc.Sent) (sel : Option HostSelectiveRoceState) : Prop :=
  ∀ table, sel = some table → ∀ i row, Selects table p.flow i row →
    ∃ count, receivedFor sel p.flow = some count ∧ Hears p.conf H row count

/-- The part of the history stored at a host. -/
structure AtHost (p : Pair) (stop : Nat) (m : MachineState Rows) (h : Book) (node : NodeDescriptor)
    (st : RoleState Rows .host) : Prop where
  sender : node = p.source →
    Sender p stop m h st.privateState.rest.state.roce_selective st.privateState.rest.state.generators.val st.privateState.rest.state.stages.val
  receiver : Peer p h.copies st.privateState.rest.state.roce_selective
  queue : Queued p m h.copies st.privateState.waiting

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows}

theorem Phase.moves {off : Prop} (a : Phase p stop m off g r s n h) (step : Crossing run m f m') :
    Phase p stop m' off g r s n h := by
  cases a with
  | sleeping gate ready => exact .sleeping gate ready
  | active gate known clock => exact .active gate known (clock.moves step)

theorem Sender.moves (a : Sender p stop m h sel gens stages) (step : Crossing run m f m') :
    Sender p stop m' h sel gens stages := by
  obtain ⟨g, r, s, n, at', own, kind, recd, ctrl, c, k, phase⟩ := a
  exact ⟨g, r, s, n, at', own, kind, recd, ctrl, c, k, phase.moves step⟩

theorem Peer.later {H H' : Nscc.Sent} (old : Peer p H sel) (more : H <:+ H') : Peer p H' sel := by
  intro table is i row selected
  obtain ⟨count, get, hears⟩ := old table is i row selected
  exact ⟨count, get, hears.later more⟩

/-- The instance shares the induction, clock and packet transfer with any
    other protocol that has a history. -/
def history (run : Setting HeapT M A Y) (p : Pair) : History (r := run) Book where
  atHost := AtHost p run.net.stop_time_ns.val
  onWire h := Travels p h.copies
  record h f h' := Change p run.net.stop_time_ns.val f.parent.key.timeNs f.node h h'
  beside {m m' f h h' n st} step change ne old := by
    have more := change.rule.extendsHistory
    refine ⟨fun is => ?_, old.receiver.later more, old.queue.later step more⟩
    rw [change.owner (by rw [← is]; exact Ne.symm ne)]
    exact (old.sender is).moves step
  later change _ old := old.later change.rule.extendsHistory

end DispatchProof.OnSpec.Nscc
