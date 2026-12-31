import Proof.Dispatch.OnSpec.FalconOtherTcp

/-! # A source event on a host with Falcon

The event's own packet enters the queue. Every further packet comes
from a TCP send plan. The first attempt can use the ID of the event. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Attempts (Origin Writes)
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}


private theorem initial {node : event.NodeId} {d : image.PacketDescriptor} {header} {sourced sourced' : U64}
    {k : HostArm.Kept} (there : Occurs net k) (mem : g ∈ k.state.generators.val)
    (first : scalar.tcp.initial node now d header g sourced = ok (.Ok (), g', sourced')) :
    g'.flow = g.flow ∧ g'.next_emission.status ≠ .Scheduled ∧
    (∀ p, Attempts.Claim g' p → d.id = p) := by
  obtain ⟨waits, s, _, tcp, _⟩ := first_charged first
  have T := ((TcpCounts.counted_tcp tcp).mp (there.counted g mem)).1
  obtain ⟨_, _, _, _, _, rfl, _⟩ := TcpProof.Host.initial_sent tcp T.valid T.sent first
  refine ⟨rfl, by simp [TcpProof.Host.stored, TcpProof.Host.blocked], ?_⟩
  rintro p ⟨_, same, _, claim⟩
  cases same
  rcases claim with last | ⟨e, timer, _⟩
  · exact last.2
  · exact absurd waits ((issued there g mem s tcp).2.2 e timer).1

private theorem seeded {l : List Nat × List Seen} {d : image.PacketDescriptor}
    (flow : g'.flow = d.flow) (data : kindOf d.kind = .data)
    (seed : ∀ p, Attempts.Claim g' p → d.id = p)
    (next : Writes g' g'' (line now (enter now l d) ps).2) :
    Writes g g'' (line now l (d :: ps)).2 := by
  intro p claim
  rcases next p claim with ⟨same, was⟩ | joined
  · exact .inr (Attempts.joined_line (.head _) (seed p was) (flow.symm.trans same) data)
  · exact .inr joined

def incoming (input : RoleState Rows .host) (a : Raw) (mark : Bool) (brings : Raw → Seen) : List Seen :=
  match brings a with
  | none => input.privateState.waiting
  | some (_, d) => (enter a.key.time_ns (input.serviceQueue, input.privateState.waiting) { d with ecn_marked := mark }).2

theorem injects {brings : Raw → Seen} {marks : Mark} (there : Occurs net input.privateState.rest)
    (does : Injects brings marks carried .host input a plan) :
    Apart a.key.time_ns input.privateState.rest.state plan.rest.state (incoming input a (marks a) brings) plan.waiting := by
  obtain ⟨time, d, b, came, does, rfl⟩ := does
  unfold incoming
  rw [came]
  let l := (input.serviceQueue, input.privateState.waiting)
  let firstPacket := { d with ecn_marked := marks a }
  cases does with
  | preloaded => exact .same rfl rfl rfl (.refl _)
  | constant _ _ at' _ step _ stored =>
    obtain ⟨_, kind⟩ := constant_made step
    exact .set at' (fun _ is => nomatch is.symm.trans kind)
      (.no (fun _ is => nomatch is.symm.trans kind)) stored rfl rfl (.refl _)
  | @tcp header position g g1 g2 nodes cursor v1 v2 seeded' sent plan gens ready found kind _ _ at' first _ _ prepares _ stored =>
    have owns := there.named found.choose_spec.1 found.choose_spec.2 at'
    obtain ⟨flow, free, seed⟩ := initial there (List.mem_of_getElem? at') first
    have eq : g1.flow = firstPacket.flow := flow.trans owns
    have entry : kindOf firstPacket.kind = .data := by rw [show firstPacket.kind = _ from kind]; rfl
    refine Apart.set at' (tcp_other (tcp_prepared prepares).choose_spec)
      (seeded (ps := plan.packets.val) (l := l) eq entry seed ?_) stored rfl rfl ?_
    · exact Attempts.from_plan (first_tcp first).choose_spec eq.symm (fun is => absurd is free) prepares
    · exact Preserved.made (l := enter a.key.time_ns l firstPacket) (TcpMade.prepared prepares).1
  | @paced _ position g g1 nodes _ charged step host ready found kind _ at' first _ mine charges steps =>
    obtain ⟨_, free, seed⟩ := initial there (List.mem_of_getElem? at') first
    have entry : kindOf firstPacket.kind = .data := by rw [show firstPacket.kind = _ from kind]; rfl
    obtain ⟨_, r, o, out, _, rfl, _, _, one', _, _, W, _, _, gens⟩ :=
      paced_went at' first mine charges steps (there.counted _ (List.mem_of_getElem? at')) there.agreed
    refine Apart.set at' (tcp_other W.kind)
      (seeded (ps := step.plan.packets.val) (l := l) mine entry seed
        (Attempts.went_bbr W ((TcpCounts.counted_tcp W.rows.kind).mp one').1 fun _ => free))
      gens (by change host.stages = _; rw [W.left.frame]; rfl) (by change endsOf host.swift_receivers = _; rw [W.left.frame]; rfl)
      (Preserved.line (l := enter a.key.time_ns l firstPacket) (ps := step.plan.packets.val) fun d mem => ?_)
    obtain ⟨_, ⟨_, data⟩, _⟩ := W.each mem
    rw [data]; rfl
  | @sack _ position g g1 _ _ charged step host ready found kind _ _ at' first _ charges steps =>
    have owns := there.named found.choose_spec.1 found.choose_spec.2 at'
    obtain ⟨flow, _, seed⟩ := initial there (List.mem_of_getElem? at') first
    have eq : g1.flow = firstPacket.flow := flow.trans owns
    have entry : kindOf firstPacket.kind = .data := by rw [show firstPacket.kind = _ from kind]; rfl
    have here : charged.val[position.val]? = some g1 := by rw [charges, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
    obtain ⟨one', _⟩ := TcpCounts.initial (there.counted _ (List.mem_of_getElem? at')) first
    obtain ⟨_, k', _, _, _, zs, B⟩ := TcpTimeout.first_window (fun k s at2 kind => by
      obtain rfl := Option.some.inj (at2.symm.trans here)
      have := (TcpCounts.counted_tcp kind).mp one'
      exact ⟨this.1.within, this.1.valid.mss⟩) steps
    obtain rfl := Option.some.inj (B.sender.symm.trans here)
    obtain ⟨_, _, _, _, _, _, gens, rfl⟩ := B.frame
    have flight := ((TcpCounts.counted_tcp B.kind).mp one').1.flight
    refine Apart.set at' (tcp_other B.kind')
      (seeded (ps := step.plan.packets.val) (l := l) eq entry seed (Attempts.start_sack B eq.symm flight))
      ?_ rfl rfl (Preserved.line (l := enter a.key.time_ns l firstPacket) (ps := step.plan.packets.val) ?_)
    · dsimp only at gens
      rw [charges, List.set_set] at gens
      exact gens
    · intro d mem
      obtain ⟨_, ⟨_, data⟩, _⟩ := B.each mem
      rw [data]; rfl

end DispatchProof.OnSpec.Falcon
