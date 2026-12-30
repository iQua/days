import Proof.Accept.Readers
import Proof.Collective.Admission
import Proof.Dispatch.Completion
import Proof.Dispatch.Loops
import Proof.Dispatch.Started

/-! # What the scans of the validator say about an image

`image_has_hpcc`, `image_has_swift`, `image_has_credit` and `owns_selective_roce` ask whether anything in the image uses a
mechanism, and `credit::pausing` looks for a port with PFC. Each is a loop over a table. The theorems here say what it
means that such a loop found nothing. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (Image below below_vec)
open DispatchProof.Completion (bound same creditOf pfcOf)

/-- **A scan that found nothing passed the entry at each place.** `turn` is one turn of the loop: it is past the end, or it passed the
    entry at `i` and went on. -/
theorem scanned_at {X R : Type} {P : Nat → X → Prop} {l : Slice X} {loop : Usize → Result R} {r : R}
    (turn : ∀ i, loop i = ok r → ¬i < Slice.len l ∨ ∃ x j, Slice.index_usize l i = ok x ∧ P i.val x ∧ i + 1#usize = ok j ∧ loop j = ok r)
    (run : loop 0#usize = ok r) : ∀ (i : Nat) x, l.val[i]? = some x → P i x := by
  suffices ∀ (n : Nat) {i : Usize}, l.val.length - i.val = n → loop i = ok r → ∀ (k : Nat) x, i.val ≤ k → l.val[k]? = some x → P k x from
    fun k x => this _ rfl run k x (Nat.zero_le _)
  intro n
  induction n with
  | zero => intro i gap _ k x le at'; exact absurd (List.getElem?_eq_some_iff.mp at').1 (by omega)
  | succ n ih =>
    intro i gap run k x le at'
    rcases turn i run with past | ⟨y, j, read, here, add, run⟩
    · exact absurd (below.mpr (by omega)) past
    · have value := Start.next add
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst eq; cases Option.some.inj ((Start.slice_at read).symm.trans at'); exact here
      · exact ih (by omega) run k x (by omega) at'

/-- The same, for a check that does not depend on the place. -/
theorem scanned {X R : Type} {P : X → Prop} {l : Slice X} {loop : Usize → Result R} {r : R}
    (turn : ∀ i, loop i = ok r → ¬i < Slice.len l ∨ ∃ x j, Slice.index_usize l i = ok x ∧ P x ∧ i + 1#usize = ok j ∧ loop j = ok r)
    (run : loop 0#usize = ok r) : ∀ x ∈ l.val, P x := fun x mem =>
  have ⟨i, at'⟩ := List.getElem?_of_mem mem
  scanned_at (P := fun _ => P) turn run i x at'

section
variable {im : Image}

private theorem senders_hpcc {l : Slice image.FlowGeneratorState} (run : scalar.hpcc.sends_hpcc l = ok false) :
    ∀ g ∈ l.val, ∀ q, g.kind ≠ .Hpcc q := by
  refine scanned (loop := scalar.hpcc.sends_hpcc_loop l) (fun i run => ?_) run
  rw [scalar.hpcc.sends_hpcc_loop] at run
  split at run
  · obtain ⟨g, read, run⟩ := bound run
    obtain ⟨b, kind, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    obtain ⟨j, add, run⟩ := bound run
    exact .inr ⟨g, j, read, fun q is => by simp [is] at kind, add, run⟩
  · exact .inl ‹_›

/-- **An image without HPCC** has no HPCC sender, no HPCC timer packet and no HPCC reply. -/
theorem hpcc_none (run : scalar.image_has_hpcc im = ok false) :
    (∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind ≠ .Hpcc q) ∧
      ∀ d ∈ im.initial_packets.val, d.kind ≠ .HpccPacingTimer ∧ (∀ h, d.kind ≠ .HpccAck h) ∧ ∀ h, d.kind ≠ .HpccNack h := by
  unfold scalar.image_has_hpcc at run
  obtain ⟨b, hosts, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  constructor
  · refine fun s mem => scanned (l := im.host_states.deref) (loop := scalar.hpcc.hosts_have_hpcc_loop _)
      (P := fun s => ∀ g ∈ s.generators.val, ∀ q, g.kind ≠ .Hpcc q) (fun i run => ?_) hosts s (by simpa using mem)
    rw [scalar.hpcc.hosts_have_hpcc_loop] at run
    split at run
    · obtain ⟨h, read, run⟩ := bound run
      obtain ⟨o, _, run⟩ := bound run
      dsimp only at run
      split at run
      · simp at run
      obtain ⟨b, sends, run⟩ := bound run
      cases b with
      | true => simp at run
      | false =>
      obtain ⟨j, add, run⟩ := bound run
      exact .inr ⟨h, j, read, by simpa using senders_hpcc sends, add, run⟩
    · exact .inl ‹_›
  · refine fun d mem => scanned (l := im.initial_packets.deref) (loop := scalar.packets_have_hpcc_loop _) (P := fun d => d.kind ≠ .HpccPacingTimer ∧ (∀ h, d.kind ≠ .HpccAck h) ∧ ∀ h, d.kind ≠ .HpccNack h) (fun i run => ?_) run d (by simpa using mem)
    rw [scalar.packets_have_hpcc_loop] at run
    split at run
    · obtain ⟨p, read, run⟩ := bound run
      obtain ⟨b, kind, run⟩ := bound run
      cases b with
      | true => simp at run
      | false =>
      obtain ⟨j, add, run⟩ := bound run
      exact .inr ⟨p, j, read, ⟨fun is => by simp [is] at kind, fun _ is => by simp [is] at kind, fun _ is => by simp [is] at kind⟩, add, run⟩
    · exact .inl ‹_›

/-- **An image without Swift** has no Swift timer packet. -/
theorem swift_none (run : scalar.image_has_swift im = ok false) :
    ∀ d ∈ im.initial_packets.val, d.kind ≠ .SwiftPacingTimer ∧ d.kind ≠ .SwiftDrainTimer := by
  unfold scalar.image_has_swift scalar.swift.image_has_swift at run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  refine fun d mem => scanned (l := im.initial_packets.deref) (loop := scalar.swift.packets_have_swift_loop _)
    (P := fun d => d.kind ≠ .SwiftPacingTimer ∧ d.kind ≠ .SwiftDrainTimer) (fun i run => ?_) run d (by simpa using mem)
  rw [scalar.swift.packets_have_swift_loop] at run
  split at run
  · obtain ⟨p, read, run⟩ := bound run
    obtain ⟨b, kind, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    obtain ⟨j, add, run⟩ := bound run
    exact .inr ⟨p, j, read, ⟨fun is => by simp [is] at kind, fun is => by simp [is] at kind⟩, add, run⟩
  · exact .inl ‹_›

/-- No host has selective recovery. -/
theorem selective_none (run : scalar.owns_selective_roce im.host_states.deref = ok false) :
    im.host_states.val.any (·.roce_selective.isSome) = false := by
  refine List.any_eq_false.mpr fun s mem => scanned (l := im.host_states.deref) (loop := scalar.owns_selective_roce_loop _)
    (P := fun s => ¬s.roce_selective.isSome = true) (fun i run => ?_) run s (by simpa using mem)
  rw [scalar.owns_selective_roce_loop] at run
  split at run
  · obtain ⟨h, read, run⟩ := bound run
    obtain ⟨b, owns, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    obtain ⟨j, add, run⟩ := bound run
    refine .inr ⟨h, j, read, ?_, add, run⟩
    unfold image.HostState.has_selective_roce at owns
    cases some' : h.roce_selective <;> simp_all [core.option.Option.is_some]
  · exact .inl ‹_›

/-- **An image without credits** has no port with credits. -/
theorem credit_none (run : device_pfc.image_has_credit im = ok false) :
    ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, creditOf q.pfc = none := by
  unfold device_pfc.image_has_credit at run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  obtain ⟨b, switches, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  refine fun s mem => scanned (l := im.switch_states.deref) (loop := device_pfc.switches_have_credit_loop _)
    (P := fun s => ∀ q ∈ s.queues.val, creditOf q.pfc = none) (fun i run => ?_) switches s (by simpa using mem)
  rw [device_pfc.switches_have_credit_loop] at run
  split at run
  · obtain ⟨t, read, run⟩ := bound run
    obtain ⟨b, ports, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    obtain ⟨j, add, run⟩ := bound run
    refine .inr ⟨t, j, read, fun q inQ => ?_, add, run⟩
    refine scanned (l := t.queues.deref) (loop := device_pfc.queues_have_credit_loop _) (P := fun q => creditOf q.pfc = none) (fun i run => ?_) ports q (by simpa using inQ)
    rw [device_pfc.queues_have_credit_loop] at run
    split at run
    · obtain ⟨p, read, run⟩ := bound run
      obtain ⟨o, state, run⟩ := bound run
      dsimp only at run
      split at run
      · simp at run
      obtain ⟨j, add, run⟩ := bound run
      refine .inr ⟨p, j, read, ?_, add, run⟩
      unfold image.SwitchQueueState.credit_state image.SwitchLinkControl.credit_in at state
      rcases h : p.pfc with _ | (_ | _ | _ | _ | _) <;> simp only [h] at state <;> cases same state <;>
        simp_all [core.option.Option.is_some, creditOf]
    · exact .inl ‹_›
  · exact .inl ‹_›

/-- **`credit::pausing` found no port with PFC.** -/
theorem pausing_none {l : Slice image.SwitchQueueState} (run : validate.credit.pausing l = ok none) : ∀ q ∈ l.val, pfcOf q.pfc = none := by
  refine scanned (loop := validate.credit.pausing_loop l) (fun i run => ?_) run
  rw [validate.credit.pausing_loop] at run
  split at run
  · obtain ⟨p, read, run⟩ := bound run
    obtain ⟨o, state, run⟩ := bound run
    dsimp only at run
    split at run
    · simp at run
    obtain ⟨j, add, run⟩ := bound run
    refine .inr ⟨p, j, read, ?_, add, run⟩
    unfold image.SwitchQueueState.pfc_state image.SwitchLinkControl.pfc_in at state
    rcases h : p.pfc with _ | (_ | _ | _ | _ | _ | _ | port) <;> simp only [h] at state
    case some.Sack =>
      cases both : port.pfc <;> simp only [both, core.option.Option.as_deref] at state
      · exact both
      · obtain ⟨_, _, state⟩ := bound state
        cases same state
        simp_all [core.option.Option.is_some]
    all_goals cases same state; simp_all [core.option.Option.is_some, pfcOf]
  · exact .inl ‹_›

end

end DispatchProof.Accept
