import Proof.Dispatch.OnSpec.NsccChanges

/-! # The frame of the selected NSCC pair -/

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


theorem Issued.sends {stop now link o}
    (row : Issued p stop now u gens stages link o H budget at_ q) :
    ∃ h', Rule p stop now.val (.active H budget at_ q) h' ∧
      Sender p stop u h' o.new.selective (gens.set p.place o.new.generator) stages ∧ Travels p h'.copies o.packet := by
  obtain ⟨turn, ord, packet, end_, q', installed, built, data, names, _, _⟩ := row
  refine ⟨_, .frame (packet := RoceProof.emission packet) turn names built, installed, ?_⟩
  rw [data]
  exact fun _ => names

theorem Current.frame (old : Current p run.net.stop_time_ns.val m sel g r s n H budget at_ q)
    (step : Crossing run m f u) {c : scalar.host.pair.Context} {link : image.LinkDescriptor} {next sourced : U64} {o : Shipment}
    (time : f.parent.key.timeNs = c.parent.key.time_ns.val) (stop : c.stop_time_ns = run.net.stop_time_ns)
    (flow : c.flow = g.flow) (source : f.node = p.source) (idle : f.input.committedService = [])
    (at' : gens[p.place]? = some g) (awake : ¬OnSpec.Dormant stages p.place)
    (does : PairFrames c link sel next sourced g o) (left : Left g.flow sel o.new)
    (busy : Occupied u p.source.id (c.parent.key.time_ns.val + serializationTimeNs o.packet.size_bytes.val link.rate_bps.val)) :
    Issued p run.net.stop_time_ns.val c.parent.key.time_ns u gens stages link o H budget at_ q := by
  cases does with
  | goBackN _ no => cases old.record.symm.trans no
  | selective _ _ _ _ plain => cases old.control.symm.trans plain
  | hpcc kind | swift kind | falcon kind => cases old.kind.symm.trans kind
  | nscc kind recd ctrl waits call write =>
    cases old.kind.symm.trans kind; cases old.record.symm.trans recd; cases old.control.symm.trans ctrl
    have free := (show Occupied m f.node.id at_ by rw [source]; exact old.clock).free step idle
    have early := step.early
    rw [time] at free early
    have turn : Serves q at_ c.parent.key.time_ns.val c.stop_time_ns.val :=
      ⟨nscc_waiting old.known.holds waits, free, by rw [stop]; exact early⟩
    obtain ⟨end_, packet, n', q', ord, eq, cfg, known, names, _, ends, built, data, _, due, moved⟩ :=
      frame_step (by rw [stop]; exact old.known) turn call
    cases Option.some.inj eq
    change o.packet = _ at data
    rw [data] at busy
    change Occupied u p.source.id (c.parent.key.time_ns.val + serializationTimeNs packet.bytes.val link.rate_bps.val) at busy
    rw [← ends] at busy
    rw [old.recovery, old.config, stop] at built
    rw [old.recovery] at names
    rw [stop] at known turn
    rw [flow, old.flow] at data
    exact ⟨turn, ord, packet, end_.val, q', old.after at' awake left write cfg moved known busy, built, data, names, ends, due⟩

end DispatchProof.OnSpec.Nscc
