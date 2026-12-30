import Proof.Dispatch.OnSpec.NsccOutputs

/-! # A tick, timeout or reply of the selected pair

The kind, recovery row and keyed controller exclude every other transport
case. The controller written back by the call is the controller of the next
cut. The time remembered by the sender may still be the end of a frame. -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h : Book} {sel : Option HostSelectiveRoceState}
    {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : RoceSelectiveSenderState} {n : nscc.NsccSender}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {H : Nscc.Sent} {budget at_ : Nat} {q : NsccSpec.Sender}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}

/-- From the recovery time, the controller time and the actual table
    update, one row and its new state. -/
def Updated (p : Pair) (stop now : Nat) (u : MachineState Rows) (h : Book) (gens : List image.FlowGeneratorState)
    (stages : Records) (new : Renewal) : Prop :=
  ∃ h', Rule p stop now h h' ∧ Sender p stop u h' new.selective (gens.set p.place new.generator) stages

theorem Ticked.updated {stop now}
    (row : Ticked p stop now u gens stages new H budget at_ q) :
    Updated p stop now u (.active H budget at_ q) gens stages new := ⟨_, .tick, row.1⟩

theorem Expired.updated {stop now generation}
    (row : Expired p stop now u gens stages new H at_ generation q) :
    Updated p stop now u (.active H budget at_ q) gens stages new := by
  obtain ⟨_, _, installed, spec, _⟩ := row
  exact ⟨_, .timeout spec, installed⟩

theorem Replied.updated {stop now packet o}
    (row : Replied p stop now u gens stages packet o H at_ r q)
    (mtu : r.pacer.mtu_bytes.val = p.conf.sender.mtuBytes) (total : r.pacer.total_bytes.val = p.conf.sender.totalBytes) :
    Updated p stop now u (.active H budget at_ q) gens stages o.toRenewal := by
  obtain ⟨_, _, installed, feedback, _⟩ := row
  refine ⟨_, ?_, installed⟩
  cases feedback with
  | ack arrival spec => exact .ack mtu total arrival.trip arrival.words spec
  | nack _ trimmed arrival spec => exact .nack mtu arrival.names trimmed spec

theorem Current.tick (old : Current p run.net.stop_time_ns.val m sel g r s n H budget at_ q)
    (step : Crossing run m f u) (time : f.parent.key.timeNs = a.key.time_ns.val)
    (at' : gens[p.place]? = some g) (awake : ¬OnSpec.Dormant stages p.place)
    {cls : U8} (does : PairTicks (tickContext run.net g.flow a cls) sel g new) (left : Left g.flow sel new) :
    Ticked p run.net.stop_time_ns.val a.key.time_ns.val u gens stages new H budget at_ q := by
  cases does with
  | goBackN _ no => cases old.record.symm.trans no
  | selective _ _ _ _ _ plain => cases old.control.symm.trans plain
  | hpcc kind | swift kind => cases old.kind.symm.trans kind
  | nscc kind recd ctrl _ call write =>
    cases old.kind.symm.trans kind; cases old.record.symm.trans recd; cases old.control.symm.trans ctrl
    obtain ⟨_, known, due, moved⟩ := tick_step old.known call
    have clock := old.clock.now step
    rw [time] at clock
    unfold Ticked
    rw [← old.recovery, ← old.config]
    exact ⟨old.after at' awake left write rfl moved known clock, due⟩

theorem Current.expires (old : Current p run.net.stop_time_ns.val m sel g r s n H budget at_ q)
    (step : Crossing run m f u) (time : f.parent.key.timeNs = a.key.time_ns.val)
    (at' : gens[p.place]? = some g) (awake : ¬OnSpec.Dormant stages p.place)
    (does : PairExpires run.net.stop_time_ns sel g a new) (left : Left g.flow sel new) :
    Expired p run.net.stop_time_ns.val a.key.time_ns.val u gens stages new H at_ s.timer_generation.val q := by
  cases does with
  | goBackN _ no => cases old.record.symm.trans no
  | selective _ _ _ _ _ _ plain => cases old.control.symm.trans plain
  | hpcc kind | swift kind => cases old.kind.symm.trans kind
  | nscc kind recd ctrl call write tick timer =>
    cases old.kind.symm.trans kind; cases old.record.symm.trans recd; cases old.control.symm.trans ctrl
    obtain ⟨_, _, _, _, eq, cfg, known, rule, due, moved, _⟩ := timeout_step old.known call
    cases Option.some.inj eq
    have clock := old.clock.now step
    rw [time] at clock
    rw [old.recovery, old.config] at rule
    refine ⟨_, _, old.after at' awake left write cfg moved known clock, ?_, ?_⟩
    · rw [timer]; exact rule
    · rw [tick]; exact due

theorem Current.answers (old : Current p run.net.stop_time_ns.val m sel g r s n H budget at_ q)
    (step : Crossing run m f u) (time : f.parent.key.timeNs = a.key.time_ns.val)
    (at' : gens[p.place]? = some g) (awake : ¬OnSpec.Dormant stages p.place)
    {packet : image.PacketDescriptor} {hops : Option Hops} {link : Option image.HostPfcState} {o : Reaction}
    (own : g.flow = packet.flow) (travel : Travels p H packet)
    (does : PairAnswers run.net packet hops sel link g a o) (left : Left g.flow sel o.toRenewal) :
    Replied p run.net.stop_time_ns.val a.key.time_ns.val u gens stages packet o H at_ r q := by
  cases does with
  | goBackN _ _ no => cases old.record.symm.trans no
  | ack _ _ _ _ _ _ _ _ _ _ _ _ _ plain | nack _ _ _ _ _ _ _ _ _ _ _ _ _ plain => cases old.control.symm.trans plain
  | hpcc _ _ _ _ kind | swift _ kind => cases old.kind.symm.trans kind
  | @nscc said _ _ _ _ _ _ _ _ spoken _ kind recd ctrl call write _ tick timer superseded _ _ =>
    cases old.kind.symm.trans kind; cases old.record.symm.trans recd; cases old.control.symm.trans ctrl
    have clock := old.clock.now step
    have early := step.early
    rw [time] at clock early
    have words := travel (own.symm.trans old.flow)
    rw [spoken] at words
    cases said with
    | ack => exact False.elim words
    | nack hdr =>
      obtain ⟨names, trimmed⟩ : Names p.conf H hdr.acknowledgment.val hdr.echoed_sent_time_ns.val hdr.retransmission ∧
          hdr.reason ≠ .Missing := words
      obtain ⟨_, _, _, _, _, eq, cfg, known, rule, due, moved, _⟩ :=
        nack_step (reason hdr) old.known (hdr := hdr) ⟨old.recovery.symm ▸ names, early⟩ call
      cases Option.some.inj eq
      rw [old.recovery, old.config] at rule
      refine ⟨_, _, old.after at' awake left write cfg moved known clock, .nack spoken trimmed ⟨names, early⟩ ?_, ?_⟩
      · rw [timer, superseded]; exact rule
      · rw [tick]; exact due
    | nsccAck hdr =>
      obtain ⟨trip, mtu, total, m', t', copy, leftAt, reply, stamped⟩ := (show Receipt p H none hdr from words)
      rw [← old.recovery] at m' t' copy
      obtain rfl : mtu = r.pacer.mtu_bytes := UScalar.eq_of_val_eq m'
      obtain rfl : total = r.pacer.total_bytes := UScalar.eq_of_val_eq t'
      obtain ⟨_, _, _, _, _, eq, cfg, known, rule, due, moved, _⟩ :=
        ack_step old.known (hdr := hdr) (t := trip) (left := leftAt) (reply := reply) ⟨spoken, stamped, copy, early⟩ call
      cases Option.some.inj eq
      rw [old.recovery, old.config] at rule
      rw [old.recovery] at copy
      refine ⟨_, _, old.after at' awake left write cfg moved known clock, .ack ⟨spoken, stamped, copy, early⟩ ?_, ?_⟩
      · rw [timer, superseded]; exact rule
      · rw [tick]; exact due

end DispatchProof.OnSpec.Nscc
