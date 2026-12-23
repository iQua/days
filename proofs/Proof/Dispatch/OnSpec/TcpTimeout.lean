import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.Occurs
import Proof.Dispatch.TcpTimeoutArm

/-! # The retransmission timeout of a TCP sender -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

open TcpProof.Host (fires) in
/-- **A TCP timeout.** The first sender whose timer is due doubles its timer, shrinks its window by its own controller,
    sends its oldest unacknowledged segment again, opens no new window, and arms the timer. No other sender changes. `Timeouts` is
    the step of the handler, which fixes the rest of `plan`: the place of the segment in the queue, the wake-up and the record of sent segments. -/
def TcpTimeout (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ (plan : Plan HostArm.Kept) (position : Usize) (g : image.FlowGeneratorState) (s : image.TcpGenerator)
    (c : tcp.TcpCongestionControl) (rto : U64) (u : TcpProof.Host.Sender) (timer : image.TcpTimerState)
    (nodes emitted n : U64) (ps : TcpProof.Host.Packets) (p : image.PacketDescriptor) (ready : Option event.PayloadId),
    (∀ j < position.val, ∀ g', input.privateState.rest.state.generators.val[j]? = some g' → fires a g' = false) ∧
    input.privateState.rest.state.generators.val[position.val]? = some g ∧ fires a g = true ∧ g.kind = .Tcp s ∧
    (∃ e, s.active_timer = some e ∧ rto.val = TcpSpec.backoff e.rto_ns.val) ∧
    TcpProof.controlOf c = (TcpProof.controlOf s.control).timeout s.bytes_in_flight.val s.next_sequence.val ∧
    nodes.val = input.privateState.rest.net.nodes.val.length ∧
    TcpProof.Host.BatchResult ⟨a.target, nodes, g.flow, a.key.time_ns⟩ (TcpProof.Host.expired s c rto)
      input.privateState.rest.state.next_payload_seq g.packets_emitted (some (s.highest_ack, n)) false u
      plan.rest.state.next_payload_seq emitted ps ∧
    ps.val = [p] ∧ plan.join.fresh = [p.id.val] ∧
    some (TcpProof.Host.clock timer) = TcpProof.Host.install ⟨a.target, nodes, g.flow, a.key.time_ns⟩ u false ∧
    plan.rest.state.generators.val = input.privateState.rest.state.generators.val.set position.val
      (TcpProof.Host.planned { g with kind := .Tcp (TcpProof.Host.expired s c rto) }
        (TcpProof.Host.armed u (some timer)) emitted false) ∧
    plan.ops = TcpSend.issues a (some timer) ready ∧
    TcpTimeout.Timeouts input a plan ∧ Follows input a mark seq plan res

variable {net : RustTime.image.SimulationImage} {a : Raw} {mark : Bool} {seq : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host}

/-- **Each TCP timer of a run is a timeout of the specification**, or no sender waits for it and nothing changes. -/
theorem tcp_timeout (now : Occurs net input.privateState.rest) (one : OneSender net)
    (does : TcpTimeout.Timeouts input a plan) (follows : Follows input a mark seq plan res) :
    TcpTimeout a mark seq input res ∨ (∀ g ∈ input.privateState.rest.state.generators.val, TcpProof.Host.fires a g = false) ∧
      Follows input a mark seq (still input input.privateState.rest) res := by
  rcases does.refines (fun g mem s kind => ((TcpCounts.counted_tcp kind).mp (now.counted g mem)).1.valid)
      (fun g mem due s kind => TcpTimeout.flying_of (now.counted g mem) kind due)
      (fun position q g i at' index first bound => now.lone one at' index first bound) with
    ⟨none', _⟩ | ⟨position, g, s, c, rto, u, timer, nodes, emitted, n, ps, p, ready, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13⟩
  · refine .inr ⟨none', ?_⟩
    cases does with
    | stale => exact follows
    | due resends =>
      obtain ⟨_, _, run, first⟩ := TcpProof.Host.expire _ a.target a fun g mem s kind => ((TcpCounts.counted_tcp kind).mp (now.counted g mem)).1.valid
      have eq := same (resends.expires.symm.trans run)
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      obtain ⟨_, g, _, _, sender, due, _⟩ := first
      have sender : input.privateState.rest.state.generators.val[_]? = some g := sender
      exact absurd due (by rw [none' g (List.mem_of_getElem? sender)]; simp)
  · exact .inl ⟨plan, position, g, s, c, rto, u, timer, nodes, emitted, n, ps, p, ready, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13, does, follows⟩

end DispatchProof.OnSpec
