import Proof.Pfc.ValidatedCollect
import Proof.Pfc.ValidatedRegister

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control
open private PfcControl.InFlight.difference from Proof.Pfc.InFlightRefinement

def cutLane (first time delay : U64) (owner : NodeId) (controlled : LinkDescriptor)
    (asserted : Bool) (rows : List Pending) : InFlight.Lane :=
  ⟨TimeProof.link controlled, delay.val, time.val, first.val,
    free first.val (if asserted then owner.val else controlled.source.val) rows⟩

/-- The entry point's successful result supplies the M9 order guarantee
for *each* active pending class of *each* declared ingress. No prefiltered
arrival list, port time, window array or ordering verdict is an input. -/
theorem check_order {T M L A : Type} {ops : Timeline T} (db : Tables ops)
    {next : Monitors M} {it : M} {find : Last L} {last : L} {lookup : Arrival A} {ctx : A}
    {events : Slice Event} {channels : Slice RemoteChannel} {work : Slice ControlWork}
    {links : Slice LinkDescriptor} {src dst : T} {entries : List (NodeId × PfcIngressState)}
    (r : Routes) (owner : NodeId) (m : PfcIngressState) (p : Usize) (h : p.val < 8)
    (channel : RemoteChannel) (cw : ControlWork) (controlled : LinkDescriptor)
    (time : U64) (top : Event) (tail : List Event)
    (lane : channels.val[m.control_channel_index.val]? = some channel)
    (atLane : work.val[m.control_channel_index.val]? = some cw)
    (link : links.val[m.controlled_link.val]? = some controlled) (rate : 0 < controlled.rate_bps.val)
    (enabled : cw.active.val[p.val]'(by simpa using h) = true)
    (pending : find.call last (m.control_channel_index, UScalar.cast .U8 p) = ok (some time))
    (enum : Enumerates next it entries) (member : (owner, m) ∈ entries)
    (unique : ∀ n i, (n, i) ∈ entries → n = owner →
      i.controlled_link = m.controlled_link → i = m)
    (ordered : Chronological events.val) (first : events.val = top :: tail)
    (idle : ∀ n, db.busy src n = none)
    (reads : ∀ e ∈ events.val, r.reads lookup ctx e)
    (run : check next find lookup ops events (channels, work) links it last ctx src = ok (none, dst)) :
    let monitor := Threshold.monitor m p h
    let rows := events.val.map r.row
    InFlight.Ordered
      (cutLane top.key.time_ns time channel.min_delay_ns owner controlled monitor.asserted rows)
      monitor (wire owner.val m.controlled_link.val p.val rows) := by
  intro monitor rows
  by_cases short : time.val ≤ top.key.time_ns.val + channel.min_delay_ns.val
  · intro t possible
    have lower := (of_decide_eq_true (Bool.and_eq_true_iff.mp possible).1)
    change top.key.time_ns.val ≤ t at lower
    change time.val ≤ t + channel.min_delay_ns.val
    omega
  have long : top.key.time_ns.val < time.val - channel.min_delay_ns.val := by omega
  obtain ⟨w, openWindow⟩ :
      ∃ w, start m p h top.key.time_ns time channel.min_delay_ns = ok (some w) := by
    simp only [start, Window.new, lift, bind_ok, UScalar.le_equiv, PfcControl.InFlight.difference,
      ite_eq_right (not_le.mpr long)]
    split <;> exact ⟨_, rfl⟩
  let k : Key := (owner, m.controlled_link, UScalar.cast .U8 p)
  have head := at_index (xs := events) (i := 0#usize) (a := top) (by rw [first]; rfl)
  simp only [check, head, bind_ok] at run
  obtain ⟨prepared, prepare, run⟩ := bound run
  obtain ⟨empty, scheduled⟩ := registered db owner m p h channel cw time w
    lane atLane enabled pending openWindow enum unique (.inl member) prepare
  obtain ⟨skip, any, run⟩ := bound run
  split at run
  · rename_i none
    rw [none] at any
    rw [db.empty _ any] at scheduled
    contradiction
  obtain ⟨seen, scan, decide⟩ := bound run
  have initial (n : NodeId) : available db top.key.time_ns prepared n = top.key.time_ns := by
    rw [available, empty, idle]; rfl
  have lower : ∀ n e, e ∈ events.val.drop (0#usize).val →
      (available db top.key.time_ns prepared n).val ≤ e.key.time_ns.val := by
    intro n e mem
    rw [initial]
    rw [first] at mem ordered
    rcases List.mem_cons.mp mem with rfl | later
    · exact le_rfl
    · exact (List.pairwise_cons.mp ordered).1 e later
  obtain ⟨busy, v, cell, visits⟩ := collected db r k top.key.time_ns events reads ordered
    0#usize scheduled lower scan
  simp only [show (0#usize).val = 0 by rfl, List.drop_zero, initial] at busy visits
  have pass := evaluated db top.key.time_ns links k controlled v link cell decide
  have checked : InFlight.checkClass top.key.time_ns time channel.min_delay_ns m p h controlled
      (available db top.key.time_ns seen owner)
      (available db top.key.time_ns seen controlled.source) (samples r k events.val) = ok true := by
    unfold start at openWindow
    simp only [InFlight.checkClass, InFlight.checked, openWindow, bind_ok, visits]
    exact pass
  have ord := (InFlight.checkClass_iff _ _ _ _ _ h _ _ _ _ rate).mp checked
  rw [samples_wire] at ord
  simp only [InFlight.laneView, k, narrow p h, busy] at ord
  simpa only [cutLane, monitor, rows, apply_ite (fun n => free top.key.time_ns.val n
    (events.val.map r.row))] using ord

end PfcControl.Validated
