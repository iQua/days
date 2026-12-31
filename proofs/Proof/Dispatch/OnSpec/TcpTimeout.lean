import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.Occurs
import Proof.Dispatch.TcpTimeoutArm

/-! # The retransmission timeout of a TCP sender -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **The senders of a host in the run agree with their scoreboards.** The host view erases packet options and keeps both. -/
theorem Occurs.agreed {net : image.SimulationImage} {k : HostArm.Kept} (now : Occurs net k) :
    Boarded k.state.generators.val (scores k.state.tcp_receivers) := by
  obtain ⟨x, slot, s, still, host, state, _⟩ := now
  rw [state]
  have := at_host still.boarded host
  rw [← scores_withoutOptions] at this
  exact this

theorem Occurs.boards {net : image.SimulationImage} {k : HostArm.Kept} (now : Occurs net k) : TcpTimeout.Boards k.state :=
  TcpTimeout.Boards.boarded now.agreed

open TcpProof.Host (fires) in
/-- A plain TCP timeout doubles the timer, shrinks the window and sends the oldest outstanding segment again. -/
def PlainTimeout (a : Raw) (input : RoleState Rows .host) (plan : Plan HostArm.Kept) : Prop :=
  ∃ (position : Usize) (g : image.FlowGeneratorState) (s : image.TcpGenerator)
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
    plan.ops = TcpSend.issues a (some timer) ready

/-- A SACK timeout runs `SackSpec.Sender.onTimeout` on the selected scoreboard. The single retry,
    the new timer and the whole host after writing the sender are those of the step. -/
def SackTimeout (a : Raw) (input : RoleState Rows .host) (plan : Plan HostArm.Kept) : Prop :=
  ∃ (flow : event.FlowId) (nodes : U64) (position : Usize) (rows : Sack.StepRows) (step : scalar.sack.Step)
    (next : image.HostState) (o : Sack.Output) (kept : Option image.TcpTimerState) (p : image.PacketDescriptor)
    (ready : Option event.PayloadId),
    let src : scalar.tcp.Source := ⟨a.target, nodes, flow, a.key.time_ns⟩
    Sack.expiryOf input.privateState.rest.state a = some flow ∧ nodes.val = input.privateState.rest.net.nodes.val.length ∧
    Sack.StepInputs src input.privateState.rest.state position .Expiry rows (some a.key.time_ns.val) ∧
    Sack.Written src input.privateState.rest.state position .Expiry rows (some a.key.time_ns.val) step next o kept ∧
    step.plan.packets.val = [p] ∧ plan.join.fresh = [p.id.val] ∧
    plan.rest = { input.privateState.rest with state := next } ∧ plan.ops = TcpSend.issues a step.plan.timer ready

/-- A timeout of a sender with BBR is the step `.Expiry` of its rows, which `BbrProof.Host.expiry_spec` relates to `BbrSpec.Sender.onTimeout`. -/
def BbrTimeout (a : Raw) (input : RoleState Rows .host) (plan : Plan HostArm.Kept) : Prop :=
  ∃ (flow : event.FlowId) (i : stage_index.HostStageSlot) (position : Usize) (nodes : U64) (step : scalar.host.bbr.Step) (next : image.HostState)
    (ready : Option event.PayloadId), TcpTimeout.Paces input.privateState.rest a.target a flow i position nodes step next ∧
    plan.rest = { input.privateState.rest with state := next } ∧ plan.ops = TcpSend.issues a step.plan.timer ready ++ step.departure.toList

/-- **A TCP timeout.** `Timeouts` fixes the queue, the wake-up and the ledger for the three kinds of sender. -/
def TcpTimeout (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ plan, (PlainTimeout a input plan ∨ SackTimeout a input plan ∨ BbrTimeout a input plan) ∧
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
      (fun _ _ _ _ at' index first bound => now.lone one at' index first bound) now.boards with ⟨none', _⟩ | step
  · refine .inr ⟨none', ?_⟩
    cases does with
    | stale => exact follows
    | repairs _ R | paced R =>
      obtain ⟨_, g, mem, _, _, _, due, _⟩ := TcpTimeout.found R.expires
      exact (Bool.false_ne_true ((none' g mem).symm.trans due)).elim
    | due _ resends =>
      obtain ⟨_, _, run, first⟩ := TcpProof.Host.expire _ a.target a fun g mem s kind => ((TcpCounts.counted_tcp kind).mp (now.counted g mem)).1.valid
      have eq := same (resends.expires.symm.trans run)
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      obtain ⟨_, g, _, _, sender, due, _⟩ := first
      have sender : input.privateState.rest.state.generators.val[_]? = some g := sender
      exact absurd due (by rw [none' g (List.mem_of_getElem? sender)]; simp)
  · exact .inl ⟨plan, step, does, follows⟩

/-- **What a timeout of a sender with BBR did**: the step of its rows. -/
theorem _root_.DispatchProof.TcpTimeout.Paces.went {k : HostArm.Kept} (now : Occurs net k) {flow : event.FlowId} {i : stage_index.HostStageSlot}
    {position : Usize} {nodes : U64} {step : scalar.host.bbr.Step} {next : image.HostState}
    (R : TcpTimeout.Paces k a.target a flow i position nodes step next) :
    ∃ (rows o : BbrProof.Host.Rows) (out : List sack.Segment),
      BbrCall.Went ⟨a.target, nodes, flow, a.key.time_ns⟩ k.state position rows none rows.table.live 0 none step next o out ∧
      k.state.generators.val[position.val]? = some rows.gen ∧ next.generators = k.state.generators.set position o.gen := by
  obtain ⟨g, t, at', kind⟩ := BbrCall.ran_sender R.steps
  have T := ((TcpCounts.counted_tcp kind).mp (now.counted g (List.mem_of_getElem? at'))).1
  obtain ⟨rows, o, out, rfl, rfl, _, W, _⟩ := BbrCall.expiry_went at' (now.named R.index R.finds at') kind T.valid
    (fun e is => (T.timer e is).1) (BbrCall.lone_boarded now.agreed (List.mem_of_getElem? at')) R.steps
  exact ⟨rows, o, out, W, at', by rw [W.left.frame]; rfl⟩

/-- A live timer of a sender without BBR always adds exactly one retry to the queue, including on the SACK path. A sender with BBR waits if its
    pacing rate does not allow a packet yet. -/
theorem TcpTimeout.queued (row : TcpTimeout a mark seq input res)
    (free : ∀ flow, ¬WithBbr (scores input.privateState.rest.state.tcp_receivers) flow) (even : input.serviceQueue.length = input.privateState.waiting.length) :
    res.nextState.serviceQueue.length = input.serviceQueue.length + 1 := by
  obtain ⟨plan, step, does, follows⟩ := row
  have fresh : plan.join.fresh ≠ [] := by
    rcases step with plain | sack | paced
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _⟩ := plain
      rw [is]; simp
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _⟩ := sack
      rw [is]; simp
    · obtain ⟨_, _, _, _, _, _, _, R, _⟩ := paced
      exact absurd R.on (free _)
  rw [follows.queue]
  cases does with
  | stale => exact absurd rfl fresh
  | due | repairs =>
    exact List.length_insertIdx_of_le_length (even ▸ HostArm.spot_le ..) _
  | paced R => exact absurd R.on (free _)

end DispatchProof.OnSpec
