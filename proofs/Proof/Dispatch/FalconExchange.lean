import Proof.Dispatch.FalconDeadline
import Proof.Dispatch.TickSenders
import Proof.Dispatch.StagePair

/-! # The arm supplied by Falcon feedback

An unchanged deadline emits nothing. A different deadline retires exactly
the previous identity and posts one child for the next identity, including
a clamped deadline at the time of the ACK. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {model : SimulationImage HostRoles} {s s' : falcon.FalconSender}
  {flow : event.FlowId} {ends ends' : Option image.SwiftHostReceivers} {token : event.PayloadId}
  {old new : Option U64} {a : Raw} {t : scalar.qp.Timers}

/-- The image fixes the sender and the pacing token at this node. -/
structure FalconOwner (model : SimulationImage HostRoles) (id : Nat) (flow : event.FlowId) (token : event.PayloadId) : Prop where
  sender : model.tickSenders.lookup flow.val = some (.falcon token.val (dueAt flow))
  pins : token.val ∈ model.pinnedPayloads id
  names : (model.packetIdentity token.val).flow = flow.val
  kind : (model.packetIdentity token.val).kind = .rocePacingTimer

theorem falcon_due {d : Option U64}
    (here : FalconProof.senderAt ends flow = some s) (raw : falcon.due_ns s = ok d) :
    falconDue flow ends = d.map (·.val) := by
  simp [falconDue, here, raw]

def falconArm (token : event.PayloadId) (o : Option U64) : Option ArmedTimer :=
  o.map fun d => ⟨.roce token.val, d.val⟩

theorem falconArm_inj (eq : falconArm token old = falconArm token new) : old = new := by
  cases old <;> cases new <;> simp only [falconArm, Option.map_some, Option.map_none, Option.some.injEq,
    ArmedTimer.mk.injEq, reduceCtorEq, true_and] at eq ⊢
  exact UScalar.eq_of_val_eq eq

theorem deadline_time {start finish time : Nat} {d : Option Nat} (live : time ∈ clamped start finish d) :
    start ≤ time ∧ time ≤ finish := by
  obtain ⟨inside, early⟩ := Option.mem_filter_iff.mp live
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp inside
  exact ⟨le_max_left _ _, of_decide_eq_true early⟩

theorem falcon_exchange (who : FalconOwner model a.target.val flow token)
    (order : a.key.time_ns.val ≤ model.stopTimeNs)
    (put : PutTx flow s s' ends ends')
    (before : Deadline s old a.key.time_ns.val model.stopTimeNs)
    (after : Deadline s' new a.key.time_ns.val model.stopTimeNs)
    (rule : FalconProof.Replaces old new t) (seq : Nat) :
    HostExchange model a.target.val flow.val a.key.time_ns.val ends ends'
      (falconArm token old) (falconArm token new) (falconArm token t.superseded_ns)
      ((emits a seq (asks a.target token t.tick_ns t.timer_ns)).filter fun child => child.kind == .retransmissionTimeout) := by
  rw [asked_timer, rule.superseded, rule.timer]
  rintro id slot st st' rfl was now
  obtain ⟨d, read, times⟩ := after
  have written : FalconProof.senderAt ends' flow = some s' := by rw [put.changed.2.senders, ite_eq_left rfl]
  refine .falcon who.sender ?_ ?_ ?_ ?_ ?_
  · exact decide_eq_true ⟨who.pins, who.names, who.kind⟩
  · intro off
    have no : old = none := falconArm_inj (token := token) (new := none) off
    subst old
    obtain ⟨d₀, raw, _⟩ := (show _ from before)
    change ∀ d ∈ (falconDue flow st.privateState.rest.state.swift_receivers).toList, _
    rw [was, falcon_due put.changed.1 raw]
    cases d₀ with
    | none => simp
    | some v => simpa using before.absent order raw
  · change _ = (clamped _ _ (falconDue flow st'.privateState.rest.state.swift_receivers)).map _
    rw [now, falcon_due written read, ← times]
    cases new <;> rfl
  · split
    · simp
    · cases new with
      | none => simp
      | some v =>
        intro child mem
        cases List.mem_singleton.mp mem
        have le := deadline_time (time := v.val) (by rw [← times]; rfl)
        rcases le.1.eq_or_lt with equal | earlier
        · exact .inr ⟨equal, _, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact .inl earlier
  · by_cases eq : new = old
    · subst new; simp [falconArm]
    · rw [ite_eq_right (fun same => eq (falconArm_inj same.symm)), ite_eq_right eq, ite_eq_right eq]
      refine ⟨rfl, ?_⟩
      cases new with
      | none => rfl
      | some v =>
        have carries : (⟨.roce token.val, v.val⟩ : ArmedTimer).carries a.target.val
            ⟨⟨v.val, eventPhase .retransmissionTimeout, a.target.val, seq + t.tick_ns.toList.length⟩,
              a.target.val, .retransmissionTimeout, token.val, false⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        cases old <;> simp [falconArm, timerScheduleMatches, TimerToken.canRearm, carries]

end DispatchProof.HostArm
