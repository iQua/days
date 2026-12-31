import Proof.Dispatch.Recorded
import Proof.Dispatch.Unrecorded
import Proof.Selective.Admission
import Proof.Nscc.Holds
import Proof.Hpcc.State
import Proof.Swift.State

/-! # A queue pair between two of its steps

A queue pair uses Go-back-N, selective recovery with or without NSCC, HPCC or Swift. For each transport its folder says what
holds of a sender between two of its steps (`Stands` in `Proof/Roce`, `Proof/Selective`, `Proof/Hpcc` and `Proof/Swift`).
`PairStands` puts them together. For NSCC this part tracks the two rows. `Nscc.Known` also relates
them to a history, carried separately through the run. `PairFresh` is a pair whose collective stage has not started: it has sent nothing, and it
starts with the first tick that the stage gives it. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

/-- The sender builds its packets when the card of its host takes it. -/
def QueuePair (g : image.FlowGeneratorState) : Prop :=
  (∃ r, g.kind = .Roce r) ∨ (∃ q, g.kind = .Hpcc q) ∨ ∃ q, g.kind = .Swift q

/-- The other senders have no place at the card. -/
theorem QueuePair.of_waits {g : image.FlowGeneratorState} {b : Bool} (waits : scalar.card.waits g = ok b) (on : b = true)
    (ordinary : ∀ h, g.kind ≠ .Falcon h) : QueuePair g := by
  subst on
  unfold scalar.card.waits at waits
  unfold QueuePair
  cases kind : g.kind <;> simp [kind] at waits ⊢
  exact absurd kind (ordinary _)

/-- **A queue pair between two of its steps**, by its transport. A pair of RoCE uses selective recovery if its host has a
    selective record for its flow. What the host keeps of the last telemetry of an HPCC flow is no part of this
    (`hpcc_anew`). -/
inductive PairStands (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) : Prop
  | goBackN {r} (record : recordFor sel g.flow = none) (stands : RoceProof.Stands g r)
  | selective {r s} (record : recordFor sel g.flow = some s) (plain : controlFor sel g.flow = none)
      (stands : SelectiveProof.Stands g r s)
  | nscc {r s n} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s) (control : controlFor sel g.flow = some n)
  | hpcc {q} (stands : HpccProof.Stands 0 g q [])
  | swift {q} (stands : SwiftProof.Stands g q)

/-- **A pair whose stage has not started.** The validator has accepted it, and it has sent nothing. -/
inductive PairFresh (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) : Prop
  | goBackN {r} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = none) (state : RoceProof.StateOk g r)
      (ready : RoceProof.Ready r) (fresh : RoceProof.Fresh g r)
  | selective {r s count due} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s) (state : SelectiveProof.StateOk g r s)
      (timer : SelectiveProof.TimerOk r s count due) (ready : RoceProof.Ready r) (fresh : SelectiveProof.Fresh g r s)
  | hpcc {q} (kind : g.kind = .Hpcc q) (state : HpccProof.Checked 0 g q []) (fresh : HpccProof.Fresh g q)
  /-- No stage starts a Swift sender, so this one never sends. -/
  | swift {q} (kind : g.kind = .Swift q) (status : g.next_emission.status = .Blocked) (armed : q.pacer_armed = false)
      (quiet : q.snd_una = q.next_psn)

variable {sel sel' : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}

theorem PairStands.pair (stands : PairStands sel g) : QueuePair g := by
  cases stands with
  | goBackN _ s => exact .inl ⟨_, s.kind⟩
  | selective _ _ s => exact .inl ⟨_, s.kind⟩
  | nscc kind => exact .inl ⟨_, kind⟩
  | hpcc s => exact .inr (.inl ⟨_, s.kind⟩)
  | swift s => exact .inr (.inr ⟨_, s.kind⟩)

theorem PairFresh.pair (fresh : PairFresh sel g) : QueuePair g := by
  cases fresh with
  | goBackN kind => exact .inl ⟨_, kind⟩
  | selective kind => exact .inl ⟨_, kind⟩
  | hpcc kind => exact .inr (.inl ⟨_, kind⟩)
  | swift kind => exact .inr (.inr ⟨_, kind⟩)

/-- A step of another pair leaves the record of this one. -/
theorem PairStands.beside (stands : PairStands sel g) (same : recordFor sel' g.flow = recordFor sel g.flow)
    (shape : (controlFor sel' g.flow).isSome = (controlFor sel g.flow).isSome) : PairStands sel' g := by
  cases stands with
  | goBackN record s => exact .goBackN (same.trans record) s
  | selective record plain s =>
    rw [plain] at shape
    exact .selective (same.trans record) (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp shape)) s
  | nscc kind record control =>
    rw [control] at shape
    obtain ⟨_, next⟩ := Option.isSome_iff_exists.mp shape
    exact .nscc kind (same.trans record) next
  | hpcc s => exact .hpcc s
  | swift s => exact .swift s

theorem PairFresh.beside (fresh : PairFresh sel g) (same : recordFor sel' g.flow = recordFor sel g.flow) : PairFresh sel' g := by
  cases fresh with
  | goBackN kind record a b c => exact .goBackN kind (same.trans record) a b c
  | selective kind record a b c d => exact .selective kind (same.trans record) a b c d
  | hpcc kind a b => exact .hpcc kind a b
  | swift kind a b c => exact .swift kind a b c

/-! ## The telemetry of an HPCC flow -/

/-- The state of the sender does not depend on the telemetry that its host keeps, only on the number of its entries. -/
theorem hpcc_valid_anew {m n : Nat} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {old new : List hpcc.HpccHistoryEntry}
    (valid : (HpccProof.senderOf g q old).Valid (HpccProof.flowOf q) m) (fits : new = [] ∨ new.length = n) :
    (HpccProof.senderOf g q new).Valid (HpccProof.flowOf q) n := by
  refine ⟨?_, valid.una_sent, valid.sent_total, valid.una_next, valid.next_total, valid.deadline⟩
  have control := valid.control
  unfold HpccSpec.validState at control ⊢
  simp only [Bool.and_eq_true] at control ⊢
  refine ⟨control.1, ?_⟩
  rcases fits with rfl | rfl <;> simp [HpccProof.senderOf, HpccProof.controlOf]

theorem hpcc_anew {m n : Nat} {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} {old new : List hpcc.HpccHistoryEntry}
    (stands : HpccProof.Stands m g q old) (fits : new = [] ∨ new.length = n) : HpccProof.Stands n g q new :=
  ⟨stands.kind, stands.flow, hpcc_valid_anew stands.valid fits, stands.kept, stands.outstanding, stands.unacknowledged⟩

/-! ## What the card sees -/

/-- **A pair that waits at the card can send.** The card always serves such a pair with a frame. -/
inductive CanSend (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) : Prop
  | goBackN {r} (stands : RoceProof.Stands g r) (record : recordFor sel g.flow = none)
      (sends : LeanGuard.Days.Roce.need (RoceProof.senderConfig r) (RoceProof.rate r) (RoceProof.senderState g r) = .send)
  | selective {r s} (stands : SelectiveProof.Stands g r s) (record : recordFor sel g.flow = some s)
      (sends : SelectiveSpec.need (SelectiveProof.conf r s) (RoceProof.rate r) (SelectiveProof.selectiveSenderState g r s) = .send)
  | nscc {r s n} (kind : g.kind = .Roce r) (record : recordFor sel g.flow = some s) (control : controlFor sel g.flow = some n)
      (waits : scalar.card.waits g = ok true)
      (sends : ∀ {bytes budget q}, NsccProof.Holds g r s n bytes budget q →
        NsccSpec.need (SelectiveProof.conf r s) (NsccProof.configOf n.config) q = .send)
  | hpcc {q} (stands : HpccProof.Stands 0 g q []) (sends : (HpccProof.senderOf g q []).need (HpccProof.flowOf q) = .send)
  | swift {q} (stands : SwiftProof.Stands g q) (sends : SwiftSpec.need (SwiftProof.senderConfigOf q) (SwiftProof.senderOf g q) = .send)

/-- The card reads the waiting bit of the same recovery pacer. -/
theorem nscc_waiting {r s n bytes budget q} (h : NsccProof.Holds g r s n bytes budget q)
    (waits : scalar.card.waits g = ok true) : q.recovery.pacer = .waiting := by
  rw [h.stands.recovery]
  unfold scalar.card.waits at waits
  rw [h.kind] at waits
  cases armed : r.pacer_armed <;> cases status : g.next_emission.status <;> cases ended : s.exhausted <;>
    simp [SelectiveProof.selectiveSenderState, CardProof.pacerOf, armed, status, ended, CardProof.status_eq, CardProof.statusOf] at waits ⊢

theorem PairStands.can_send (stands : PairStands sel g) (waits : scalar.card.waits g = ok true) : CanSend sel g := by
  cases stands with
  | goBackN record s => exact .goBackN s record (s.can_send (by simpa [s.waits] using waits))
  | nscc kind record control => exact .nscc kind record control waits fun h => h.can_send (nscc_waiting h waits)
  | selective record _ s => exact .selective s record (s.can_send (by simpa [s.waits] using waits))
  | hpcc s => exact .hpcc s (s.can_send (by simpa [s.waits] using waits))
  | swift s => exact .swift s (s.can_send (by simpa [s.waits] using waits))

/-- A pair that has not started does not wait at the card. -/
theorem PairFresh.waits (fresh : PairFresh sel g) : scalar.card.waits g = ok false := by
  cases fresh with
  | goBackN kind _ _ _ fresh => simp [scalar.card.waits, kind, fresh.armed, fresh.status, CardProof.status_eq, CardProof.statusOf]
  | selective kind _ _ _ _ fresh =>
    simp [scalar.card.waits, kind, fresh.queue.armed, fresh.queue.status, CardProof.status_eq, CardProof.statusOf]
  | hpcc kind _ fresh => simp [scalar.card.waits, kind, fresh.armed, fresh.status, CardProof.status_eq, CardProof.statusOf]
  | swift kind status armed => simp [scalar.card.waits, kind, armed, status, CardProof.status_eq, CardProof.statusOf]

end DispatchProof.OnSpec
