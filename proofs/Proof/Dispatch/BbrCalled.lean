import Proof.Dispatch.Attempts
import Proof.Dispatch.HostArm
import Proof.Dispatch.OnSpec.BbrSteps

/-! # The shipped calls for a sender with BBR

`bbr_endpoint` asks the rows of the host, `bbr_step` takes one step there, and `install_bbr` hands over the packet, the timer, the wake and
the event of the next departure. Each is read from one successful call, for every form of the host store. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- `source_position` finds the sender in the index of its host. It may store the hosts again, with the same rows. -/
theorem placed_at {x w : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {o : Option Usize} {h : image.HostState}
    {i : stage_index.HostStageSlot} (whole : x.local_node = none) (hostAt : (states x.hosts)[node.state_slot.val]? = some h)
    (slot : (indices x.hosts)[node.state_slot.val]? = some i)
    (run : scalar.TransitionState.source_position x node flow = ok (.Ok o, w)) :
    (∃ hs, w = { x with hosts := hs } ∧ states hs = states x.hosts ∧ layout hs = layout x.hosts) ∧
      stage_index.HostStageIndex.first_generator i.index flow = ok (o, i.index) := by
  unfold scalar.TransitionState.source_position at run
  obtain ⟨r, place, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at place
  obtain rfl := same place
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨o', entry⟩, read, run⟩ := bound run
  cases o' with
  | none => simp at run
  | some p =>
  obtain ⟨h0, i0⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  have stateE := E.state
  have indexE := E.index
  rw [at'] at stateE indexE
  obtain rfl := Option.some.inj (stateE.symm.trans hostAt)
  obtain rfl := Option.some.inj (indexE.symm.trans slot)
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨o1, index'⟩, first, run⟩ := bound run
  obtain rfl := first_same first
  cases same run
  refine ⟨⟨_, rfl, ?_, E.kept h0⟩, first⟩
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp E.state
  exact (E.stored h0 i0).trans ((congrArg _ value.symm).trans (List.set_getElem_self inside))

/-- **`bbr_step` on the shipped code**: the step of the host, at the position that the index gives. The state then keeps the timer that the
    step withdrew. -/
theorem bbr_stepped {x v : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {now : U64} {input : scalar.host.bbr.Input}
    {step : scalar.host.bbr.Step} {h : image.HostState} {i : stage_index.HostStageSlot} (whole : x.local_node = none)
    (hostAt : (states x.hosts)[node.state_slot.val]? = some h) (slot : (indices x.hosts)[node.state_slot.val]? = some i)
    (run : OnSpec.Bbr.Stepped x node flow now input step v) :
    ∃ position h1 nodes, nodes.val = x.image.nodes.val.length ∧
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) ∧
      scalar.host.bbr.step { node := node.id, nodes := nodes, flow := flow, now := now } h position input = ok (.Ok step, h1) ∧
      ∃ hs cs, v = { x with hosts := hs, superseded_timers := cs } ∧ layout hs = layout x.hosts ∧
        states hs = (states x.hosts).set node.state_slot.val h1 ∧ cs.val = x.superseded_timers.val ++ step.superseded.toList := by
  obtain ⟨x1, position, h0, back, h1, nodes, size, place, borrow, took, last⟩ := run
  obtain ⟨⟨hs, rfl, sameS, sameI⟩, finds⟩ := placed_at whole hostAt slot place
  obtain ⟨at0, put⟩ := state_lent (x := { x with hosts := hs }) whole borrow
  obtain rfl : h0 = h := Option.some.inj (at0.symm.trans (by change (states hs)[_]? = _; rw [sameS]; exact hostAt))
  obtain ⟨hs', eq, lay, own⟩ := put h1
  have own : states hs' = (states x.hosts).set node.state_slot.val h1 := own.trans (by change (states hs).set _ _ = _; rw [sameS])
  refine ⟨position, h1, nodes, size, finds, took, hs', ?_⟩
  cases old : step.superseded with
  | none =>
    rw [old] at last
    exact ⟨x.superseded_timers, by rw [last]; exact eq, lay.trans sameI, own, by simp⟩
  | some timer =>
    rw [old] at last
    obtain ⟨cs, more, rfl⟩ := last
    rw [eq] at more
    exact ⟨cs, by rw [eq], lay.trans sameI, own, more⟩

/-- The host exists, because the step ran on it. -/
theorem position_there {x x1 : Rust} {node : image.NodeDescriptor} {flow : event.FlowId} {p : Usize} (whole : x.local_node = none)
    (place : scalar.TransitionState.source_position x node flow = ok (.Ok (some p), x1)) :
    ∃ s i, (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i := by
  unfold scalar.TransitionState.source_position at place
  obtain ⟨r1, slot, place⟩ := bound place
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at place
  obtain ⟨⟨o, entry⟩, read, place⟩ := bound place
  cases o with
  | none =>
    simp only [uncurry] at place
    simp at place
  | some p =>
    have E := entered read
    have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
    exact ⟨_, _, at' ▸ E.state, at' ▸ E.index⟩

/-- `emit_from_host` writes one event with the number of its host, and the host counts it. -/
theorem emit_went {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {op : scalar.ChildEmission} {before out : Children} {s : image.HostState}
    (whole : x.local_node = none) (owner : node.id = a.target) (hostAt : (states x.hosts)[node.state_slot.val]? = some s)
    (run : scalar.host.TransitionState.emit_from_host x node a op before = ok (.Ok (), y, out)) :
    ∃ hs last row, y = { x with hosts := hs } ∧ layout hs = layout x.hosts ∧
      states hs = (states x.hosts).set node.state_slot.val { s with next_origin_seq := last } ∧
      Batch a s.next_origin_seq before [row] last out ∧ [row].map Recorded.wire = emits a s.next_origin_seq.val [op] ∧
      row.event.target = op.target ∧ row.marked = false ∧ row.event.kind = op.kind := by
  unfold scalar.host.TransitionState.emit_from_host at run
  obtain ⟨⟨r, back⟩, lend, run1⟩ := bound run
  cases r with
  | Err e => cases same run1
  | Ok s0 =>
  obtain ⟨host, put⟩ := state_lent whole lend
  obtain rfl := Option.some.inj (host.symm.trans hostAt)
  try simp only [uncurry] at run1
  obtain ⟨⟨r1, last, out1⟩, emit, run2⟩ := bound run1
  cases same run2
  obtain ⟨hs, eq, kept, own⟩ := put { s0 with next_origin_seq := last }
  obtain ⟨phase, named, one⟩ := emitted_one owner emit
  exact ⟨hs, last, ⟨_, none, false⟩, eq, kept, own, .cons one (.nil _ _),
    by simp [emits, Recorded.wire, EventProof.wire, EventProof.key, named, List.mapIdx_cons], rfl, rfl, rfl⟩

/-- **`install_bbr` on the shipped code**: the packet leaves as for each TCP sender, and then the event of the next departure. -/
theorem poured_on {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {step : scalar.host.bbr.Step} {blank out : Children}
    {h h1 : image.HostState} {hsm trace} {sent : TcpLedger.Table} (whole : x.local_node = none)
    (hostAt : (states x.hosts)[node.state_slot.val]? = some h) (inv : SourceTick.Inv x.packets) (owner : node.id = a.target)
    (state : states hsm = (states x.hosts).set node.state_slot.val h1) (slots : layout hsm = layout x.hosts)
    (quiet : h1.queue = h.queue ∧ h1.in_service = h.in_service ∧ h1.tx_ready_pending = h.tx_ready_pending ∧
      h1.next_origin_seq = h.next_origin_seq)
    (departs : ∀ c ∈ step.departure, c.target = node.id ∧ c.kind = .PacingTimer)
    (install : OnSpec.Bbr.Installed SPRAY
      { x with hosts := hsm, tcp_sent_segments := sent, mechanism_transitions := trace } node a step blank y out) :
    ∃ h' ready, Installed SPRAY x y node a h h1 h' step.plan sent ready (TcpSend.issues a step.plan.timer ready ++ step.departure.toList) blank out := by
  obtain ⟨z, mid, call, last⟩ := install
  obtain ⟨h2, ready, A⟩ := installed_on whole hostAt inv owner state slots quiet call
  cases tick : step.departure with
  | none =>
    rw [tick] at last
    obtain ⟨rfl, rfl⟩ := last
    exact ⟨h2, ready, by simpa using A⟩
  | some c =>
    rw [tick] at last
    have fits := (List.getElem?_eq_some_iff.mp hostAt).1
    have at2 : (states z.hosts)[node.state_slot.val]? = some h2 := by rw [A.hosts, List.getElem?_set_self fits]
    obtain ⟨hs, seq, row, rfl, lay, own, batch, wires, target, plain, same'⟩ := emit_went (A.other.1.trans whole) owner at2 last
    obtain ⟨q, pending, seq0, shape⟩ := A.port
    obtain ⟨rows, batch0, wires0, all⟩ := A.sends
    have count : h2.next_origin_seq.val = h.next_origin_seq.val + (TcpSend.issues a step.plan.timer ready).length := by
      have := (EventProof.batch_result batch0).2.1
      have length : rows.length = (TcpSend.issues a step.plan.timer ready).length := by simpa [emits] using congrArg List.length wires0
      omega
    refine ⟨{ h2 with next_origin_seq := seq }, ready, { A with
      port := ⟨q, pending, seq, by rw [shape]⟩
      hosts := own.trans (by rw [A.hosts, List.set_set])
      slots := lay.trans A.slots
      injects := A.injects.after rfl rfl
      books := A.books.frame rfl rfl
      sends := ⟨rows ++ [row], batch_append batch0 batch, by rw [List.map_append, wires0, wires, Option.toList_some, emits_append, count], fun r mem => ?_⟩ }⟩
    rcases List.mem_append.mp mem with old | new
    · exact all r old
    · obtain rfl := List.mem_singleton.mp new
      have ⟨home, kind⟩ := departs c (by simp [tick])
      exact ⟨target.trans (home.trans owner), plain, .inr (.inr (same'.trans kind))⟩

end DispatchProof.HostArm
