import Proof.Dispatch.OnSpec.AttemptBbr
import Proof.Dispatch.OnSpec.AttemptSack
import Proof.Dispatch.OnSpec.StageQueue

/-! # The attempts of TCP senders released by a stage -/

namespace DispatchProof.OnSpec.Attempts

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm Assembly
open TcpIssued (Reserves Inherits)

variable {g g' g'' : image.FlowGeneratorState} {s t : image.TcpGenerator}
  {p : event.PayloadId} {f : event.FlowId} {gs hs js : List image.FlowGeneratorState}
  {q q' : List Seen} {ps : List image.PacketDescriptor}

open TcpProof.Host (lastId wire batch chosen clock armed install)

private theorem last_fresh (x : scalar.tcp.Source) (seq cursor old : Nat) (ns : List Nat)
    (made : List.Forall₂ wire ps (TcpHost.fresh x.node.val x.nodes.val x.flow.val x.now.val seq cursor ns)) :
    ns = [] ∨ ∃ d ∈ ps, d.id.val = lastId x cursor old ns.length := by
  induction ns generalizing seq cursor old ps with
  | nil => exact .inl rfl
  | cons n ns ih =>
    rw [TcpHost.fresh] at made
    cases made with
    | @cons d _ _ _ one more =>
      right
      rw [List.length_cons, TcpProof.Host.last_cons]
      rcases ih _ _ _ more with rfl | ⟨q, mem, eq⟩
      · refine ⟨d, .head _, ?_⟩
        have carried := one.1
        unfold TcpProof.Host.carries at carried
        split at carried
        · exact congrArg TcpHost.Data.id (Option.some.inj carried)
        · cases carried
      · exact ⟨q, .tail _ mem, eq⟩

private theorem window_inherits {x : scalar.tcp.Source} {u : image.TcpGenerator} {next count next' count' : U64}
    {out : TcpProof.Host.Packets} {timer : Option image.TcpTimerState}
    (result : TcpProof.Host.BatchResult x s next count none true u next' count' out)
    (times : timer.map clock = install x u false) :
    Inherits s (armed u timer) out.val := by
  have includes : u.bytes_in_flight.val ≠ 0 → TcpIssued.Reserves s u.last_attempt ∨ ∃ d ∈ out.val, d.id = u.last_attempt := by
    intro outstanding
    have last : u.last_attempt.val = lastId x next.val s.last_attempt.val (TcpProof.Host.chosen true s).length := by
      simpa [TcpProof.Host.attempts] using result.last
    rcases last_fresh (ps := out.val) x s.next_sequence.val next.val s.last_attempt.val (TcpProof.Host.chosen true s) result.data with empty | ⟨d, mem, eq⟩
    · have flight := result.flight
      rw [empty, List.sum_nil, Nat.add_zero] at flight
      rw [empty] at last
      exact .inl (.inl ⟨by omega, UScalar.eq_of_val_eq last.symm⟩)
    · exact .inr ⟨d, mem, UScalar.eq_of_val_eq (eq.trans last.symm)⟩
  cases timer with
  | none =>
    rintro p (⟨flight, rfl⟩ | ⟨e, active, rfl⟩)
    · exact includes flight
    · have retained : u.active_timer = s.active_timer := by rw [result.frame]; rfl
      exact .inl (.inr ⟨e, retained.symm.trans active, rfl⟩)
  | some timer =>
    have on := (TcpProof.Host.installs_iff x u false).mp (by rw [← times]; rfl)
    have flight := result.valid.flight
    have lt := on.2.2
    rw [TcpProof.Host.install_eq x u false on] at times
    have eq : timer.attempt = u.last_attempt :=
      UScalar.eq_of_val_eq (congrArg TcpHost.Timer.attempt (Option.some.inj times))
    rintro p (⟨outstanding, rfl⟩ | ⟨e, active, rfl⟩)
    · exact includes outstanding
    · cases active; rw [eq]; exact includes (by omega)

variable {net : image.SimulationImage} {node : event.NodeId} {now : U64}
  {sel : Option roce_selective.HostSelectiveRoceState} {b b' : Tables} {ms : List Begun}

private theorem release {stage : image.CollectiveStage} {next : U64} {port port' : TcpBurst.Port} {m : Begun}
    (blocked : g.next_emission.status = .Blocked) (launch : Launches net node now sel g stage next port m port') :
    Writes g m.sender port'.queue.2 := by
  have packets := launch.queued.1.2
  cases launch with
  | timer is =>
    apply Writes.no
    intro t kind
    change g.kind = .Tcp t at kind
    rw [kind] at is; simp [StageProof.classify] at is
  | pair _ stands =>
    apply Writes.no
    intro t kind
    rcases stands.pair with ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩ <;> cases kind.symm.trans is
  | falcon => exact .no fun _ h => nomatch h
  | window kind _ result clocks queue =>
    rw [queue]
    refine Writes.of_inherits kind rfl rfl (by simp [blocked]) (window_inherits result clocks) ?_
    intro d mem
    obtain ⟨_, _, data⟩ := TcpTimeout.planned_data result d mem
    exact joined_line mem rfl (packets d mem).1 (by rw [data]; rfl)
  | sack _ _ _ began queue _ _ _ _ flight =>
    rw [queue]
    exact start_sack began rfl flight
  | paced kind kind' flow on _ steps _ queue _ _ _ _ flight =>
    rw [queue]
    exact start_bbr kind flow (by rw [blocked]; simp) flight steps

theorem launched (steps : Launched net node now sel b ms b') :
    Origin b.senders b'.senders b'.port.queue.2 ∧ ∀ z ∈ b.port.queue.2, z ∈ b'.port.queue.2 := by
  induction steps with
  | done => exact ⟨.same _ _, fun _ mem => mem⟩
  | @more t t' m ms i g stage port pairs first at' _ launch _ rest ih =>
    have blocked : g.next_emission.status = .Blocked := by
      obtain ⟨_, _, same, _, is, _⟩ := first.1
      cases at'.symm.trans same
      exact is
    refine ⟨(Origin.set at' (release blocked launch)).trans ih.1 ih.2, ?_⟩
    intro z mem
    apply ih.2
    change z ∈ port.queue.2
    rw [launch.queued.1.1]
    exact line_keeps mem

theorem feeds {side flow step} (starts : Feeds net node now sel side flow step b ms b') :
    Origin b.senders b'.senders b'.port.queue.2 ∧ ∀ z ∈ b.port.queue.2, z ∈ b'.port.queue.2 := by
  obtain ⟨_, _, ⟨_, rfl, rfl⟩ | runs⟩ := starts
  · exact ⟨.same _ _, fun _ mem => mem⟩
  · have done := launched runs
    exact done

theorem starts {side flow step} {input : RoleState Rows .host} {plan : Plan HostArm.Kept}
    {i : stage_index.HostStageSlot} {c : Board}
    (first : Origin input.privateState.rest.state.generators.val plan.rest.state.generators.val plan.waiting)
    (go : Feeds net node now sel side flow step (tablesOf (boardAfter input plan i)) ms (tablesOf c)) :
    Origin input.privateState.rest.state.generators.val (withStarts plan i c ms).rest.state.generators.val (withStarts plan i c ms).waiting :=
  first.trans (feeds go).1 (feeds go).2

end DispatchProof.OnSpec.Attempts
