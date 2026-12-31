import Proof.Card.Call
import Proof.Dispatch.OnSpec.BbrHistory

/-!
# The calls of the host code and the history of a BBR sender

`bbr_step` finds the generator and the host, takes one step, and keeps the timer that the step withdraws. `install_bbr` hands over the
packet and the timer as for each TCP sender, and then the event of the next departure. `Input` tells which event it is.

* `stepped_ran` is about `bbr_step`: the step has the source and the position that `At` asks for.
* `installed_ran` is about `install_bbr`: the one departure event is set after the packet and the timer, and only if the step has one.
* `event_ran` is about `host_bbr` (a start, a timeout or a departure event), and `ack_ran` about `host_bbr_ack`.
* `departs` says what that event is.
-/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event
open BbrProof BbrProof.Host
open RustTime.scalar.host.bbr (Step Input)
open CardProof (ran)

variable {x y : scalar.TransitionState} {node : NodeDescriptor} {parent : Event} {flow : FlowId} {children children' : alloc.vec.Vec Event}
  {st : Step} {input : Input} {now : U64}

/-- One step of a sender in its host, from `x` to `y`. -/
def Stepped (x : scalar.TransitionState) (node : NodeDescriptor) (flow : FlowId) (now : U64) (input : Input) (st : Step)
    (y : scalar.TransitionState) : Prop :=
  ∃ x₁ pos host back host' nodes, nodes.val = x.image.nodes.val.length ∧
    scalar.TransitionState.source_position x node flow = ok (.Ok (some pos), x₁) ∧
    scalar.TransitionState.host_state_mut x₁ node = ok (.Ok host, back) ∧
    scalar.host.bbr.step ⟨node.id, nodes, flow, now⟩ host pos input = ok (.Ok st, host') ∧
    match st.superseded with
    | none => y = back (.Ok host')
    | some timer => ∃ v, v.val = (back (.Ok host')).superseded_timers.val ++ [timer] ∧ y = { back (.Ok host') with superseded_timers := v }

theorem stepped_ran (run : scalar.host.bbr.TransitionState.bbr_step x node flow now input = ok (.Ok st, y)) : Stepped x node flow now input st y := by
  unfold scalar.host.bbr.TransitionState.bbr_step at run
  dsimp only at run
  rw [show lift (UScalar.cast .U64 x.image.nodes.len) = ok (UScalar.cast .U64 x.image.nodes.len) from rfl, bind_ok] at run
  obtain ⟨⟨r, x₁⟩, place, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as found
  cases found with
  | none => cases CardProof.same run
  | some pos =>
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨r, back⟩, lend, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  cases r with
  | Err e => cases CardProof.same run
  | Ok host =>
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨r, host'⟩, step, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as s
  refine ⟨x₁, pos, host, back, host', UScalar.cast .U64 x.image.nodes.len, by simp, place, lend, ?_⟩
  cases old : s.superseded with
  | none =>
    rw [old] at run
    cases CardProof.same run
    refine ⟨step, ?_⟩
    rw [old]
  | some timer =>
    rw [old] at run
    dsimp only at run
    obtain ⟨v, push, run⟩ := ran run
    cases CardProof.same run
    refine ⟨step, ?_⟩
    rw [old]
    exact ⟨v, pushed push, rfl⟩

/-- What a step hands over, from `x` to `y`. -/
def Installed (spray : Bool) (x : scalar.TransitionState) (node : NodeDescriptor) (parent : Event) (st : Step)
    (children : alloc.vec.Vec Event) (y : scalar.TransitionState) (children' : alloc.vec.Vec Event) : Prop :=
  ∃ x₁ children₁, scalar.host.TransitionState.install_tcp_attempts spray x node parent st.plan children = ok (.Ok (), x₁, children₁) ∧
    match st.departure with
    | none => y = x₁ ∧ children' = children₁
    | some event => scalar.host.TransitionState.emit_from_host x₁ node parent event children₁ = ok (.Ok (), y, children')

theorem installed_ran {spray : Bool} (run : scalar.host.bbr.TransitionState.install_bbr spray x node parent st children = ok (.Ok (), y, children')) :
    Installed spray x node parent st children y children' := by
  unfold scalar.host.bbr.TransitionState.install_bbr at run
  obtain ⟨⟨r, x₁, children₁⟩, call, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as u
  refine ⟨x₁, children₁, call, ?_⟩
  cases c : st.departure with
  | none => rw [c] at run; cases CardProof.same run; exact ⟨rfl, rfl⟩
  | some event => rw [c] at run; exact run

/-- **A start, a timeout or a departure event** (`host_bbr`). -/
theorem event_ran {spray : Bool} (run : scalar.host.bbr.TransitionState.host_bbr spray x node parent flow input children = ok (.Ok (), y, children')) :
    ∃ st x₁, Stepped x node flow parent.key.time_ns input st x₁ ∧ Installed spray x₁ node parent st children y children' := by
  unfold scalar.host.bbr.TransitionState.host_bbr at run
  obtain ⟨⟨r, x₁⟩, call, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as st
  exact ⟨st, x₁, stepped_ran call, installed_ran run⟩

/-- **An ACK** (`host_bbr_ack`). If it ends the flow, the completion is reported between the step and the packets. -/
theorem ack_ran {spray : Bool} {packet : PacketDescriptor}
    (run : scalar.host.bbr.TransitionState.host_bbr_ack spray x node parent packet children = ok (.Ok (), y, children')) :
    ∃ st x₁ x₂ x₃ children₁ none_ causes, Stepped x node packet.flow parent.key.time_ns (.Feedback packet) st x₁ ∧
      scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok none_ ∧
      (match st.completed with
        | none => x₂ = x₁ ∧ causes = none_
        | some h => scalar.host.TransitionState.complete_pair x₁ node packet h.acknowledgment h.echoed_sent_time_ns h.acknowledged_bytes none_ =
            ok (.Ok (), x₂, causes)) ∧
      Installed spray x₂ node parent st children x₃ children₁ ∧
      scalar.host.TransitionState.activate_causes spray x₃ node parent causes children₁ = ok (.Ok (), y, children') := by
  unfold scalar.host.bbr.TransitionState.host_bbr_ack at run
  obtain ⟨⟨r, x₁⟩, call, run⟩ := ran run
  try simp only [uncurry_apply_pair] at run
  pass run as st
  obtain ⟨none_, empty, run⟩ := ran run
  cases c : st.completed with
  | none =>
    rw [c] at run
    dsimp only at run
    obtain ⟨⟨r, x₃, children₁⟩, install, run⟩ := ran run
    try simp only [uncurry_apply_pair] at run
    pass run as u
    exact ⟨st, x₁, x₁, x₃, children₁, none_, none_, stepped_ran call, empty, by rw [c]; exact ⟨rfl, rfl⟩, installed_ran install, run⟩
  | some h =>
    rw [c] at run
    dsimp only at run
    obtain ⟨⟨r, x₂, causes⟩, complete, run⟩ := ran run
    try simp only [uncurry_apply_pair] at run
    pass run as u
    obtain ⟨⟨r, x₃, children₁⟩, install, run⟩ := ran run
    try simp only [uncurry_apply_pair] at run
    pass run as u'
    exact ⟨st, x₁, x₂, x₃, children₁, none_, causes, stepped_ran call, empty, by rw [c]; exact complete, installed_ran install, run⟩

/-- **The event of the next departure**: the token of the sender comes back to the host at the time at which the packet may leave, and
the event is new. -/
theorem departs {src : Source} {host host' : HostState} {pos : Usize} {a o : Rows} {old : Option Timer} {live : Replies} {k n : ℕ}
    {completed : Option TcpAckHeader} {s : BbrSpec.Sender} {list : List SackSpec.Segment}
    (d : Done src host pos a old live k completed n s list st host' o) {event : scalar.ChildEmission} (sets : st.departure = some event) :
    event.target = src.node ∧ event.kind = .PacingTimer ∧ event.payload = a.row.token ∧ s.departure = some event.time_ns.val ∧
      event.time_ns.val ≠ a.row.armed_ns.val := by
  have e := d.event event sets
  have t := d.departure
  rw [sets] at t
  have t := Option.filter_eq_some_iff.mp t.symm
  exact ⟨congrArg (·.target) e, congrArg (·.kind) e, congrArg (·.payload) e, t.1, of_decide_eq_true t.2⟩

end DispatchProof.OnSpec.Bbr
