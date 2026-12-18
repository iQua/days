import Proof.QueuePark.Insert

namespace QueueParkProof

open Aeneas Aeneas.Std Result
open RustQueuePark.image
open Aeneas.Std.core.iter.traits.iterator (IteratorSliceIter)

abbrev Stream := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter FlowGeneratorState)

def run (im : SimulationImage) (s : HostState) (p : HostPfcState) (it : Stream)
    (rows : Rows) : Result Rows :=
  RustQueuePark.validate.expected_pause_parked_loop it im s.egress_link s.queue
    s.in_service s.tx_ready_pending s.generators s.stages s.tcp_receivers s.dcqcn_receivers
    s.roce_receivers s.pfc s.next_origin_seq s.next_payload_seq s.sourced_packets
    s.departed_packets s.received_packets p rows

abbrev next := core.iter.adapters.enumerate.IteratorEnumerate.next (IteratorSliceIter FlowGeneratorState)

private theorem deref (p : HostPfcState) :
    RustQueuePark.core.option.Option.as_deref
      (core.ops.deref.DerefBoxInst CreditEgressState) p.credit = ok p.credit := by
  cases p.credit <;> simp [RustQueuePark.core.option.Option.as_deref, core.ops.deref.DerefBoxInst,
    alloc.boxed.Box.deref]

private theorem copied (p : HostPfcState) :
    RustQueuePark.core.option.OptionShared0T.copied
      CreditEgressState.Insts.CoreMarkerCopy p.credit = ok p.credit := by
  cases p.credit <;> rfl

private theorem inactive (st : Option CollectiveStage) :
    core.option.Option.is_some_and
      RustQueuePark.validate.expected_pause_parked.closure.Insts.CoreOpsFunctionFnOnceTupleCollectiveStageBool
      st () = ok (st.any (fun s => !s.activated)) := by
  cases st <;> simp [core.option.Option.is_some_and,
    RustQueuePark.validate.expected_pause_parked.closure.Insts.CoreOpsFunctionFnOnceTupleCollectiveStageBool.call_once]

theorem loop_empty (im : SimulationImage) (s : HostState) (p : HostPfcState) (it it' : Stream)
    (rows : Rows) (stop : next it = ok (none, it')) : run im s p it rows = ok rows := by
  unfold next at stop
  rw [run, RustQueuePark.validate.expected_pause_parked_loop.eq_1, stop, bind_ok]
  rfl

theorem loop_step (im : SimulationImage) (s : HostState) (p : HostPfcState)
    (it it' : Stream) (rows : Rows) (pos : Usize) (g : FlowGeneratorState)
    (step : next it = ok (some (pos, g), it')) (prior : Earlier rows pos.val)
    (width : System.Platform.numBits = 64) :
    run im s p it rows = advance rows pos (run im s p it') (decision im s p g pos.val) := by
  unfold next at step
  rw [run, RustQueuePark.validate.expected_pause_parked_loop.eq_1, step, bind_ok]
  simp [decision]
  cases kind : g.kind <;> try rfl
  rename_i r
  simp only [stage_refines, inactive, bind_ok]
  split
  · rfl
  simp only [flow_refines im g.flow width, bind_ok]
  cases desc : lookupFlow im g.flow with
  | none => rfl
  | some f =>
    simp only [lift, bind_ok, deref, copied, status_refines]
    rw [parkClass]
    cases mode : p.credit
    case' none =>
      simp only [pfc_refines p r _ mode, core.convert.num.FromUsizeU8.from_val_eq]
    case' some c =>
      have check := shortage_refines r c p f.priority.val mode
      simp at check
      simp only [check]
    all_goals
      cases b : blocked p f.priority.val r <;>
        simp [checked, advance, Bind.bind, Except.bind, Pure.pure, Except.pure,
          unfinished]
    all_goals
      have write := register rows (core.convert.num.FromUsizeU8.from f.priority) pos
        (run im s p it') prior
      simp only [run, core.convert.num.FromUsizeU8.from_val_eq] at write
      rw [write]
      split_ifs <;> first | rfl | grind only

end QueueParkProof
