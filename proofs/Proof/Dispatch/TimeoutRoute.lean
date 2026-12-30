import Proof.Dispatch.TimeoutArm
import Proof.Dispatch.Lawful

/-! # The timeout dispatcher on the shipped code

`dispatch_host_retransmission_timeout` reads the kind of the timer's packet. A
RoCE token goes to selective repeat or Go-back-N, an HPCC token to HPCC, and
anything else to TCP. Runs with Swift are in `SwiftTimeoutArm.lean`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- A sender is found exactly if its position is. -/
private theorem unfound {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    (run : scalar.selective.find_sender sel flow = ok none) : plain sel flow := by
  rintro state rfl
  simp only [scalar.selective.find_sender, SelectiveProof.deref_refines, bind_ok] at run
  obtain ⟨o, found, run⟩ := bound run
  cases o with
  | none => exact found
  | some position => obtain ⟨_, _, run⟩ := bound run; cases same run

/-- The packet of a queue pair's timer: a RoCE token, or an HPCC token in a run
    with HPCC. -/
def Token (HPCC : Bool) (kind : image.PacketKind) : Prop :=
  kind = .RocePacingTimer ∨ HPCC = true ∧ kind = .HpccPacingTimer

/-- **The shipped dispatcher runs one of the handlers of `Ran`** for a queue
    pair's timer. `flagged` says what the flag `has_selective_roce` means (`Still.plain`). Admission
    refuses an image with both HPCC and selective RoCE (`apart`). -/
theorem dispatched {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} (real : Real (hostStorage sentBits) x)
    (stored : packets x a.payload.val = some e) (token : Token HPCC e.descriptor.kind)
    (flagged : x.has_selective_roce = false → ∀ s ∈ states x.hosts, s.roce_selective = none)
    (apart : HPCC = true → x.has_selective_roce = false)
    (run : scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout HPCC SPRAY x node a
      blank = ok (.Ok (), y, out)) : ∃ z, SameRun sentBits x z ∧ Ran z y node a blank out := by
  -- The branch that the token selects.
  have branch : ∀ {HPCC SELECTIVE : Bool}, Token HPCC e.descriptor.kind →
      scalar.host.timeout.TransitionState.host_retransmission_timeout HPCC SPRAY SELECTIVE x node a blank =
        ok (.Ok (), y, out) →
      (e.descriptor.kind = .RocePacingTimer ∧ (if SELECTIVE = true
        then scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective x node a blank
        else scalar.host.timeout.TransitionState.host_roce_timeout x node a blank) = ok (.Ok (), y, out)) ∨
      scalar.host.timeout.TransitionState.host_hpcc_timeout x node a blank = ok (.Ok (), y, out) := by
    intro HPCC SELECTIVE token run
    unfold scalar.host.timeout.TransitionState.host_retransmission_timeout at run
    obtain ⟨o, got, run⟩ := bound run
    have get := StoreProof.store_get StoreProof.residentInst StoreProof.copyInst StoreProof.payloadOf
      StoreProof.reads x.packets real.store a.payload
    have eq := same (get.symm.trans got)
    simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, eq] at stored
    cases o with
    | none => simp at stored
    | some r =>
      have desc : e.descriptor = r.descriptor := by
        simp only [Option.map_some, Option.some.injEq] at stored
        rw [← stored]; rfl
      obtain ⟨t, picked, run⟩ := bound run
      have kinds : t = some e.descriptor.kind := by
        simp only [core.option.Option.map,
          scalar.host.timeout.TransitionState.host_retransmission_timeout.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ResidentPacketPacketKind.call_once]
          at picked
        obtain ⟨m, read, picked⟩ := bound picked
        rw [← same picked, ← same read, desc]
      rcases token with kind | ⟨rfl, kind⟩
      · rw [kinds, kind] at run
        exact .inl ⟨kind, run⟩
      · rw [kinds, kind] at run
        exact .inr run
  unfold scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout at run
  split at run
  · rename_i selective
    unfold scalar.host.timeout.TransitionState.host_retransmission_timeout_selective at run
    have roce : Token false e.descriptor.kind := by
      rcases token with kind | ⟨on, _⟩
      · exact .inl kind
      · rw [apart on] at selective; cases selective
    rcases branch roce run with ⟨_, run⟩ | run
    · simp only [ite_true] at run
      unfold scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective at run
      obtain ⟨r, read, run⟩ := bound run
      cases r with
      | Err e => simp at run
      | Ok packet =>
      obtain ⟨e', stored', rfl⟩ := packet_read real.store read
      obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨r, back⟩, borrow, run⟩ := bound run
      simp only [uncurry] at run
      cases r with
      | Err e => cases same run
      | Ok o =>
      cases o with
      | none => cases same run
      | some p =>
      obtain ⟨position, v⟩ := p
      obtain ⟨s, i, g, L, rfl⟩ := lent real.whole borrow
      obtain ⟨hs, eq, rows, all, form⟩ := L.untouched
      obtain ⟨o, found, run⟩ := bound run
      rw [eq] at run
      refine ⟨{ x with hosts := hs }, ⟨rows, all, hs, rfl, form⟩, ?_⟩
      cases o with
      | some sender => exact .selective e' stored (by simpa [core.option.Option.is_some] using run)
      | none =>
        refine .goBackN (fun s' e'' here stored'' => ?_)
          (by simpa [core.option.Option.is_some] using run)
        have here : (states hs)[node.state_slot.val]? = some s' := here
        obtain rfl : s' = s := Option.some.inj ((all ▸ here).symm.trans L.state)
        obtain rfl : e'' = e' := Option.some.inj (stored''.symm.trans stored)
        exact unfound found
    · exact ⟨x, .refl x, .hpcc run⟩
  · rename_i off
    rcases branch token run with ⟨_, run⟩ | run
    · refine ⟨x, .refl x, .goBackN (fun s e'' here _ state some' => ?_) run⟩
      rw [flagged (by simpa using off) s (List.mem_of_getElem? here)] at some'
      cases some'
    · exact ⟨x, .refl x, .hpcc run⟩

/-- **The arm of `HostRetransmissionTimeout` in runs without TCP and Swift.**
    It covers Go-back-N, selective repeat and HPCC, with and without spraying,
    PFC and credits. `tokens` says that no TCP timer is pending. -/
theorem token_timeouts {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup) (validTokens : Tokens image net)
    (routes : Routes d .HostRetransmissionTimeout
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout HPCC SPRAY))
    (tokens : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending →
      a.kind = .RetransmissionTimeout →
      ∃ e, packets x a.payload.val = some e ∧ Token HPCC e.descriptor.kind)
    (apart : HPCC = true → net.host_states.val.any (·.roce_selective.isSome) = false)
    (listed : Listed image fix.identity)
    (spares : ∀ {net flow sel position g a new}, anyQp net flow sel position g a (some new) →
      g.flow = flow → Counted sel g → Spares sel g new)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRetransmissionTimeout
      (Alarms image (Renews (tokenFlow image) anyQp)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Alarms image (Renews (tokenFlow image) anyQp)) fix.marks .HostRetransmissionTimeout := by
  refine queue_pair_timeouts owned ids oracle distinct validTokens (fun {x _ _ _ _ _ _} there live due real _ ran => ?_) listed spares run
    buf held rest'
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, stored, token⟩ := tokens there live.1 due
  obtain ⟨z, same, ran⟩ := dispatched real stored token (run.still there).plain
    (fun on => (run.still there).flag.trans (apart on)) ran
  exact ⟨blank, z, empty, ⟨e, stored, by rcases token with kind | ⟨_, kind⟩ <;> simp [kind, kindOf]⟩, same, ran⟩

/-- **What a timer owes for F1 to F5.** It keeps the packet in service. A token that it sends for the host carries no packet
    of a service. -/
theorem alarms_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {step : Alarm.Step (Role Kept)} (once : ∀ {k input a rest ops token rest' ops' token'}, step k input a rest ops token →
      step k input a rest' ops' token' → rest = rest' ∧ ops = ops' ∧ token = token')
    (machine : MachineState (family (Role Kept))) : Lawful image choice (Alarms image step) where
  determinate := Alarms.determinate (step := step) once
  keys call := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call
    simp [ObservationRecordsUseEventKey, rung]
  channels call := (Alarms.effects call machine).channels
  starts call := by
    have due := call.2.2.1
    have other : ∀ k : event.EventKind, k ≠ .PacingTimer → k ≠ .RetransmissionTimeout → _ = k → False :=
      fun k one two is => due.elim (fun h => one (is.symm.trans h)) (fun h => two (is.symm.trans h))
    exact ⟨fun h => (other _ (by simp) (by simp) h).elim, fun h => (other _ (by simp) (by simp) h).elim,
      fun _ _ => (Alarms.still call).2.1, fun _ => carried_none fun c mem is => by
        rcases (Alarms.children call c mem).1 with ⟨eq | eq, _⟩ | ⟨eq, _⟩ <;> cases eq.symm.trans is⟩

/-- **What the arm owes for F1 to F5.** -/
theorem timeouts_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {flowOf : Raw → Nat} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (Alarms image (Renews flowOf anyQp)) :=
  alarms_lawful (Renews.once (qp := anyQp) anyQp_unique) machine

end DispatchProof.HostArm
