import Proof.Accept.AttemptMap
import Proof.Accept.TcpRows
import Proof.Accept.Receivers

/-! # Turning held TCP attempts into calls of the validator

The active timer and last attempt may differ. Both have the same
source, and both are below its next sequence number. -/

namespace DispatchProof.Accept.TcpClaims

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.SwitchArm
open OnSpec.Attempts
open HostArm (kindOf flowOf)

variable {im : Image} {s : image.HostState} {g : image.FlowGeneratorState}
  {t : image.TcpGenerator} {e : image.TcpTimerState} {i : Nat}
  {f f' : event.FlowId} {p : event.PayloadId} {q : image.PacketDescriptor}


theorem blocked (claim : Claim g p) (kind : g.kind = .Tcp t)
    (asked : Questioned im.stop_time_ns s.roce_selective g) :
    g.next_emission.status = .Blocked ∧ TcpIssued.Reserves t p := by
  obtain ⟨t', match', unscheduled, holds⟩ := claim
  cases image.FlowGeneratorKind.Tcp.inj (kind.symm.trans match')
  refine ⟨?_, holds⟩
  simp only [Questioned, kind] at asked
  obtain ⟨_, _, _, _, _, _, _, status, _⟩ := asked
  rcases holds with ⟨some', _⟩ | ⟨e, active, _⟩
  · unfold validate.tcp.status at status
    cases state : g.next_emission.status with
    | Blocked => rfl
    | Scheduled => exact absurd state unscheduled
    | Stopped => simp [state] at status
    | Finished =>
      have empty : t.bytes_in_flight = 0#u64 := by by_contra nonzero; simp [state, nonzero] at status
      exact absurd (congrArg UScalar.val empty) some'
  · exact (status_done status).2 (by simp [active])

theorem released (u : Unstarted im) (ms : s ∈ im.host_states.val)
    (at' : s.generators.val[i]? = some g) (kind : g.kind = .Tcp t) (holds : TcpIssued.Reserves t p) :
    ∀ stage, s.stages.val[i]? = some (some stage) → stage.activated = true := by
  intro stage there
  cases on : stage.activated with
  | true => rfl
  | false =>
    obtain ⟨_, run⟩ := u s ms i g t stage at' there on kind
    obtain ⟨_, _, _, _, _, zero, _, _, _, _, none', _⟩ := pristine_of run
    rcases holds with ⟨some', _⟩ | ⟨_, active, _⟩
    · exact absurd (congrArg UScalar.val zero) some'
    · cases none'.symm.trans active

/-- One validated sender identified by the map call. -/
structure Source (im : Image) (n : image.NodeDescriptor) (s : image.HostState)
    (g : image.FlowGeneratorState) (p : event.PayloadId) : Prop where
  node : n ∈ im.nodes.val
  host : n.kind = .Host
  slot : im.host_states.val[n.state_slot.val]? = some s
  member : g ∈ s.generators.val
  /-- It waits for the answer to this attempt. -/
  tcp : ∃ t e, g.kind = .Tcp t ∧ g.next_emission.status = .Blocked ∧ t.active_timer = some e ∧ (e.attempt = p ∨ t.last_attempt = p)
  owner : n.id.val = p.val % im.nodes.val.length
  issued : p.val / im.nodes.val.length < s.next_payload_seq.val

def DataAt (im : Image) : Prop :=
  ∀ n s g q, q ∈ im.initial_packets.val → Source im n s g q.id → g.flow = q.flow → kindOf q.kind = .data

theorem reservations (checked : Checked im) (attempted : Attempted im) (u : Unstarted im)
    (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length)
    (placing : Placing im) (asked : ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, Questioned im.stop_time_ns s.roce_selective g)
    (data : DataAt im) : Reservations im := by
  obtain ⟨m, log, calls, claims⟩ := checked
  have read {f p} (h : Claimed im f p) : (p, f) ∈ log ∧
      (∀ q ∈ im.initial_packets.val, q.id = p → q.flow = f) ∧
      ∃ (n : image.NodeDescriptor) (s : image.HostState) (g : image.FlowGeneratorState), g.flow = f ∧ Source im n s g p := by
    obtain ⟨s, ms, g, mg, rfl, claim⟩ := h
    obtain ⟨i, at'⟩ := List.getElem?_of_mem mg
    obtain ⟨t, kind, rest⟩ := claim
    obtain ⟨status, holds⟩ := blocked (p := p) ⟨t, kind, rest⟩ kind (asked s ms g mg)
    have awake := released u ms at' kind holds
    obtain ⟨n, mn, host, slot⟩ := host_of hosts ms
    obtain ⟨nodes, eq⟩ : ∃ v : U64, v.val = im.nodes.val.length := ⟨UScalar.cast .U64 im.nodes.len, by simp⟩
    rcases (attempted n mn host s slot i g t at' kind nodes eq).2 status awake with paced | ⟨e, ok'⟩
    · obtain ⟨zero, none'⟩ := paced.idle
      rcases holds with ⟨some', _⟩ | ⟨_, active, _⟩
      · exact absurd (congrArg UScalar.val zero) some'
      · cases none'.symm.trans active
    obtain ⟨active, one, two⟩ := attempts_read ok'
    have which : e.attempt = p ∨ t.last_attempt = p := by
      rcases holds with ⟨_, id⟩ | ⟨e', found, id⟩
      · exact .inr id
      · cases Option.some.inj (active.symm.trans found)
        exact .inl id
    obtain ⟨logged, packets⟩ := claims s ms i g t e ⟨at', kind, status, awake, active⟩ p which
    refine ⟨logged, ?_, n, s, g, rfl, ?_⟩
    · intro q mq id
      simpa [validate.tcp.attempt_of, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq,
        core.cmp.impls.PartialEqU64.eq] using packets q mq id
    · have low : n.id.val < nodes.val := by rw [eq]; exact (List.getElem?_eq_some_iff.mp (placing.at' mn)).1
      have alloc : validate.senders.allocated p n.id nodes s.next_payload_seq = ok true := by
        rcases id which with rfl | rfl
        · exact one
        · exact two
      obtain ⟨owner, below⟩ := Check.allocated alloc low
      rw [eq] at owner below
      exact ⟨mn, host, slot, mg, ⟨t, e, kind, status, active, which⟩, owner.symm, below⟩
  refine ⟨fun a b => calls.unique (read a).1 (read b).1, ?_, ?_⟩
  · intro f p claim q mq id
    subst p
    obtain ⟨_, packets, n, s, g, eq, source⟩ := read claim
    have same := packets q mq rfl
    exact ⟨same, data n s g q mq source (eq.trans same.symm)⟩
  · intro f p claim
    obtain ⟨_, _, n, s, _, _, source⟩ := read claim
    exact ⟨n, source.node, source.host, source.owner, s, source.slot, source.issued⟩

end DispatchProof.Accept.TcpClaims
