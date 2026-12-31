import Proof.Dispatch.OnSpec.AttemptPlans
import Proof.Dispatch.SackAcked

/-! # Attempt IDs after a SACK call -/

namespace DispatchProof.OnSpec.Attempts

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm
open TcpIssued (Reserves Inherits)

variable {g g' g'' : image.FlowGeneratorState} {s t : image.TcpGenerator}
  {p : event.PayloadId} {f : event.FlowId} {gs hs js : List image.FlowGeneratorState}
  {q q' : List Seen} {ps : List image.PacketDescriptor}

open Sack

variable {src : scalar.tcp.Source} {h h' : image.HostState} {pos : Usize}
  {d : image.PacketDescriptor} {rows : StepRows} {tm : Option Nat}
  {step : scalar.sack.Step} {o : Output} {kept : Option image.TcpTimerState}
  {l : List Nat × List Seen} {time : U64}

theorem start_sack {m : image.TcpGenerator} {zs : List sack.Segment}
    (B : TcpTimeout.Begun src h h' pos step g g' s m t zs) (flow : src.flow = g.flow)
    (flight_eq : s.highest_ack.val + s.bytes_in_flight.val = s.next_sequence.val) :
    Writes g g' (line time l step.plan.packets.val).2 := by
  refine .of_inherits (ps := step.plan.packets.val) B.kind B.kind' B.flow ?_ ?_ ?_
  · intro free
    exact B.status.elim (fun ⟨on, eq⟩ => absurd (by rw [eq, on]) free) (·.1)
  · have lastM : m.last_attempt = s.last_attempt := by rw [B.fills.kept]
    have timerM : m.active_timer = s.active_timer := by rw [B.fills.kept]
    have last : m.bytes_in_flight.val ≠ 0 →
        Reserves s (lastAttempt m.last_attempt step.plan.packets.val) ∨
        ∃ q ∈ step.plan.packets.val, q.id = lastAttempt m.last_attempt step.plan.packets.val := by
      intro flight
      unfold lastAttempt
      cases top : step.plan.packets.val.getLast? with
      | some p => exact .inr ⟨p, List.mem_of_getLast? top, rfl⟩
      | none =>
        have empty : zs = [] := List.length_eq_zero_iff.mp (by rw [← B.length, List.getLast?_eq_none_iff.mp top]; rfl)
        have sent := B.fills.sent
        have eq := B.fills.flight
        rw [empty] at sent
        simp only [List.map_nil, List.sum_nil, Nat.add_zero] at sent
        exact .inl (.inl ⟨by omega, lastM.symm⟩)
    rintro p (⟨flight, rfl⟩ | ⟨e, active, rfl⟩)
    · rcases B.arms with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> exact last flight
    · rcases B.arms with ⟨rfl, _⟩ | ⟨_, flight, _, _, _, eq, _, rfl⟩
      · exact .inl (.inr ⟨e, timerM.symm.trans active, rfl⟩)
      · cases active; rw [eq]; exact last flight
  · intro p mem
    obtain ⟨owns, ⟨_, kind⟩, _⟩ := B.each mem
    exact joined_line mem rfl (owns.trans flow) (by rw [kind]; rfl)

theorem ack_sack (pre : StepInputs src h pos (.Feedback d) rows tm)
    (W : Written src h pos (.Feedback d) rows tm step h' o kept)
    (valid : TcpProof.Host.Valid rows.tcp) :
    Writes rows.gen o.gen (line time l step.plan.packets.val).2 := by
  refine .of_inherits (ps := step.plan.packets.val) pre.kind (by rw [W.generator]; rfl) (by rw [W.generator]; rfl) ?_ ?_ ?_
  · intro free is
    have status : o.gen.next_emission.status = finalStatus rows.gen o.tcp := by rw [W.generator]; rfl
    exact free (by rw [status, finalStatus, ite_eq_left (TcpTimeout.reserved_iff.mpr is), is])
  · have last : o.tcp.bytes_in_flight.val ≠ 0 → Reserves rows.tcp o.tcp.last_attempt ∨
        ∃ q ∈ step.plan.packets.val, q.id = o.tcp.last_attempt := by
      intro flight
      rw [W.last]
      unfold lastAttempt
      cases top : step.plan.packets.val.getLast? with
      | some p => exact .inr ⟨p, List.mem_of_getLast? top, rfl⟩
      | none =>
        obtain ⟨una, sent, _⟩ := TcpTimeout.fed_sends pre W valid
        have empty : o.ss = [] := List.length_eq_zero_iff.mp (by rw [← W.length, List.getLast?_eq_none_iff.mp top]; rfl)
        rw [empty] at sent
        have sent : o.tcp.next_sequence.val = rows.tcp.next_sequence.val := sent
        have := valid.flight
        have := W.flight
        exact .inl (.inl ⟨by omega, rfl⟩)
    rintro p (⟨flight, rfl⟩ | ⟨e, active, rfl⟩)
    · exact last flight
    · obtain ⟨was, new⟩ := TcpTimeout.fed_timer W
      rcases new with ⟨_, eq⟩ | ⟨_, _, _, is, _, busy, tag, _⟩
      · rcases was with ⟨keeps, _⟩ | ⟨off, _⟩
        · exact .inl (.inr ⟨e, keeps.symm.trans (eq.symm.trans active), rfl⟩)
        · rw [eq, off] at active; cases active
      · cases is.symm.trans active; rw [tag]; exact last (by have := W.flight; omega)
  · intro p mem
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
    have fits := (List.getElem?_eq_some_iff.mp at').1
    rw [W.length] at fits
    obtain ⟨r, here, _, flow, _, _, _, kind, _⟩ := W.packet i _ (List.getElem?_eq_getElem fits)
    obtain rfl := Option.some.inj (at'.symm.trans here)
    exact joined_line mem rfl (flow.trans pre.flow.symm) (by rw [kind]; rfl)

theorem timeout_sack {m : image.TcpGenerator} {z : sack.Segment}
    (L : TcpTimeout.Lapsed src h h' pos step g g' s m t z d) (joined : Joined q g.flow d.id) :
    Writes g g' q := by
  rintro p ⟨v, kind, _, claim⟩
  obtain rfl := image.FlowGeneratorKind.Tcp.inj (L.kind'.symm.trans kind)
  right; rw [L.flow]
  have off : m.active_timer = none := by rw [L.lapses.kept]
  rcases claim with ⟨_, rfl⟩ | ⟨e, active, rfl⟩
  · rcases L.arms with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> exact joined
  · rcases L.arms with ⟨rfl, _⟩ | ⟨_, _, _, _, _, tag, _, rfl⟩
    · exact nomatch off.symm.trans active
    · cases active; rw [tag]; exact joined

end DispatchProof.OnSpec.Attempts
