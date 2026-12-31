import Proof.Dispatch.BbrFirst
import Proof.Dispatch.OnSpec.AttemptPlans

/-! # The attempts of a sender with BBR -/

namespace DispatchProof.OnSpec.Attempts

open Aeneas Aeneas.Std Result RustTime
open BbrCall SwitchArm HostArm
open BbrProof.Host (Rows Source Replies Timer)

variable {src : Source} {host host' : image.HostState} {pos : Usize} {a o : Rows} {old : Option Timer} {live : Replies} {arrivals : ℕ}
  {completed : Option image.TcpAckHeader} {step : scalar.host.bbr.Step} {out : List sack.Segment} {time : U64} {l : List Nat × List Model.Seen}

/-- **A step of a sender with BBR claims only an old attempt or a packet of the step.** -/
theorem went_bbr (W : Went src host pos a old live arrivals completed step host' o out) (T : TcpCounts.Tallies a.tcp a.gen.bytes_emitted)
    (awake : a.tcp.bytes_in_flight.val ≠ 0 → a.gen.next_emission.status ≠ .Scheduled) : Writes a.gen o.gen (line time l step.plan.packets.val).2 := by
  have before : a.tcp.bytes_in_flight.val = a.tcp.next_sequence.val - a.tcp.highest_ack.val := by have := T.flight; omega
  have own : a.gen.flow = src.flow := W.rows.flow
  have joins : ∀ {p}, (∃ q ∈ step.plan.packets.val, q.id = p) → Joined (line time l step.plan.packets.val).2 o.gen.flow p := by
    rintro p ⟨q, mem, id⟩
    obtain ⟨flow, ⟨_, kind⟩, _⟩ := W.each mem
    exact joined_line mem id (flow.trans (own.symm.trans W.flow.symm)) (by rw [kind]; rfl)
  have last : o.tcp.bytes_in_flight.val ≠ 0 → a.gen.flow = o.gen.flow ∧ Claim a.gen o.tcp.last_attempt ∨
      Joined (line time l step.plan.packets.val).2 o.gen.flow o.tcp.last_attempt := fun some' => by
    rcases W.attempt with new | ⟨none', same'⟩
    · exact .inr (joins new)
    · have some' : a.tcp.bytes_in_flight.val ≠ 0 := by have := W.flight none' before; omega
      exact .inl ⟨W.flow.symm, a.tcp, W.rows.kind, awake some', .inl ⟨some', same'.symm⟩⟩
  rintro p ⟨t, kind, _, claim⟩
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (W.kind.symm.trans kind)
  rcases claim with ⟨some', rfl⟩ | ⟨e, active, rfl⟩
  · exact last some'
  · rcases W.left.timer with ⟨same', _⟩ | ⟨same', _⟩
    · have ran := W.before e (same'.symm.trans active)
      have := (T.timer e ran).1
      exact .inl ⟨W.flow.symm, a.tcp, W.rows.kind, awake (by omega), .inr ⟨e, ran, rfl⟩⟩
    · obtain ⟨_, tag, _, some'⟩ := W.starts (same'.trans active)
      rw [tag]; exact last some'

/-- **A start by a stage claims only an old attempt or a packet of the start.** -/
theorem start_bbr {g g' : image.FlowGeneratorState} {s : image.TcpGenerator} {next next' sourced sourced' : U64} {o o' : Scores}
    (kind : g.kind = .Tcp s) (own : g'.flow = g.flow) (awake : g.next_emission.status ≠ .Scheduled)
    (before : s.highest_ack.val + s.bytes_in_flight.val = s.next_sequence.val) {node : event.NodeId} {nodes : U64}
    (run : scalar.host.bbr.step ⟨node, nodes, g.flow, time⟩ (TcpTimeout.lone g next sourced o) 0#usize .Start =
      ok (.Ok step, TcpTimeout.lone g' next' sourced' o')) : Writes g g' (line time l step.plan.packets.val).2 := by
  obtain ⟨u, is, -, last, timer⟩ := start_claims rfl kind before run
  obtain ⟨-, -, -, -, each⟩ := start_tables rfl run
  have sent : u.bytes_in_flight.val ≠ 0 → g.flow = g'.flow ∧ Claim g u.last_attempt ∨
      Joined (line time l step.plan.packets.val).2 g'.flow u.last_attempt := fun some' => by
    rcases last some' with ⟨was, eq⟩ | ⟨q, mem, id⟩
    · exact .inl ⟨own.symm, s, kind, awake, .inl ⟨was, eq.symm⟩⟩
    · obtain ⟨_, _, C⟩ := each q mem
      obtain ⟨_, flow, _, _, ⟨_, kind', _⟩⟩ := C
      exact .inr (joined_line mem id (flow.trans own.symm) (by rw [kind']; rfl))
  rintro p ⟨t, kind', _, claim⟩
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (is.symm.trans kind')
  rcases claim with ⟨some', rfl⟩ | ⟨e, active, rfl⟩
  · exact sent some'
  · rcases timer e active with was | ⟨tag, some'⟩
    · exact .inl ⟨own.symm, s, kind, awake, .inr ⟨e, was, rfl⟩⟩
    · rw [tag]; exact sent some'

end DispatchProof.OnSpec.Attempts
