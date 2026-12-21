import Proof.Stage.Start

/-! Consume exactly the outstanding timer. The request of a notification is made
before any children of its successors. Time overflow on delivery is a refusal. -/
namespace StageProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.scalar RustTime.image
open LeanGuard.Days.Collective

def Fires (e : ScheduledEmission) (p : event.Event) : Prop :=
  status e.status = .scheduled ∧ e.payload = p.payload ∧ e.departure_time_ns = p.key.time_ns

private theorem wrong_status (s : GeneratorStatus) :
    core.cmp.PartialEq.ne.trait_default GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus
      s .Scheduled = ok (decide (status s ≠ .scheduled)) := by
  cases s <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq, status] <;> decide

private theorem wrong_token (x y : event.PayloadId) :
    core.cmp.PartialEq.ne.trait_default event.PayloadId.Insts.CoreCmpPartialEqPayloadId x y =
      ok (decide (x ≠ y)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, UScalar.eq_equiv]

def finished (e : ScheduledEmission) : ScheduledEmission := { e with status := .Finished }

/-- This is the guard common to both handlers, including duplicate and stale events. -/
theorem finish_refines (e : ScheduledEmission) (host flow : U64) (p : event.Event) :
    (Fires e p → stage.finish e host flow p = ok (.Ok (), finished e)) ∧
    (¬ Fires e p → stage.finish e host flow p =
      ok (.Err (.UnexpectedGeneratorEmission host flow p.payload), e)) := by
  simp only [stage.finish, wrong_status, wrong_token, bind_ok, decide_eq_true_eq, bne_iff_ne,
    Fires, finished]
  split_ifs <;> simp_all

/-- A successfully opened timer can fire exactly at its recorded deadline with
the recorded token. A stopped timer has no such event. -/
theorem fires_iff (t : stage.Timer) (host flow cursor : U64) (x : stage.Start)
    (after : U64) (r : StageSpec.Start) (p : event.Event)
    (h : StartRel t host flow cursor (.ok r) (.Ok x, after)) :
    Fires x.next p ↔ r.status = .scheduled ∧ r.payload = p.payload.val ∧
      r.deadline = p.key.time_ns.val := by
  obtain ⟨y, hy, _, hs, hd, hp, _⟩ := h
  change core.result.Result.Ok x = core.result.Result.Ok y at hy
  cases hy
  simp only [Fires, hs, UScalar.eq_equiv, hd, hp]

attribute [local simp] core.option.Option.ok_or core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

def SignalRel (s : CompletionSignal) (r : StageSpec.Finish) : Prop :=
  s.ack_number.val = 0 ∧ s.origin_ns.val = r.origin ∧ s.delay_ns.val = r.delay

theorem compute_refines (e : ScheduledEmission) (host flow : U64) (p : event.Event)
    (s : CollectiveStage) (c : ComputeStage) (kind : s.role = .Compute c)
    (fire : Fires e p) (origin : Nat) (due : p.key.time_ns.val = origin + c.duration_ns.val) :
    ∃ signal, stage.compute host flow p (some s) e = ok (.Ok signal, finished e) ∧
      SignalRel signal (StageSpec.expire (.compute c.duration_ns.val) origin 0 p.payload.val) := by
  have sub := U64.checked_sub_bv_spec p.key.time_ns c.duration_ns
  simp only [stage.compute, (finish_refines e host flow p).1 fire,
    core.result.Result.Insts.CoreOpsTry.branch, uncurry, bind_ok, kind, lift]
  cases h : U64.checked_sub p.key.time_ns c.duration_ns <;> rw [h] at sub
  · omega
  · rename_i start
    exact ⟨⟨0#u64, start, c.duration_ns⟩, by simp, rfl, show start.val = origin by omega, rfl⟩

theorem compute_early (e : ScheduledEmission) (host flow : U64) (p : event.Event)
    (s : CollectiveStage) (c : ComputeStage) (kind : s.role = .Compute c)
    (fire : Fires e p) (early : p.key.time_ns.val < c.duration_ns.val) :
    stage.compute host flow p (some s) e =
      ok (.Err (.GeneratorTimeOverflow flow), finished e) := by
  have sub := U64.checked_sub_bv_spec p.key.time_ns c.duration_ns
  simp only [stage.compute, (finish_refines e host flow p).1 fire,
    core.result.Result.Insts.CoreOpsTry.branch, uncurry, bind_ok, kind, lift]
  cases h : U64.checked_sub p.key.time_ns c.duration_ns <;> rw [h] at sub
  · simp
  · omega

def sent (g : FlowGeneratorState) (c : ConstantGenerator) : FlowGeneratorState :=
  { g with packets_emitted := 1#u64, bytes_emitted := c.packet_size_bytes,
           next_emission := finished g.next_emission }

theorem notify_refines (g : FlowGeneratorState) (c : ConstantGenerator)
    (host flow : U64) (p : event.Event) (kind : g.kind = .Constant c)
    (fire : Fires g.next_emission p) (origin : Nat)
    (due : p.key.time_ns.val = origin + c.interval_ns.val) :
    ∃ signal, stage.notify host flow p g = ok (.Ok (signal, c.first_departure_ns), sent g c) ∧
      SignalRel signal (StageSpec.expire (timer (.Notify c)) origin 0 p.payload.val) := by
  obtain ⟨start, sub, value, _⟩ := success (U64.sub_spec
    (x := p.key.time_ns) (y := c.interval_ns) (by omega))
  simp only [stage.notify, kind, (finish_refines g.next_emission host flow p).1 fire,
    core.result.Result.Insts.CoreOpsTry.branch, uncurry, bind_ok, sub]
  exact ⟨⟨0#u64, start, c.interval_ns⟩, by simp [sent, kind], rfl, show start.val = origin by omega, rfl⟩

theorem delivery_refines (p : event.Event) (target lane : U64) :
    if p.key.time_ns.val + lane.val ≤ U64.max then
      ∃ due, stage.delivery p target lane =
        ok (.Ok ⟨target, .RemoteArrival, p.payload, due⟩) ∧ due.val = p.key.time_ns.val + lane.val
    else stage.delivery p target lane = ok (.Err (.Time .ArrivalOverflow)) := by
  have h := checked_add p.key.time_ns lane
  simp only [stage.delivery, lift, bind_ok]
  split at h <;> rename_i bound
  · obtain ⟨time, eq, val⟩ := h
    rw [ite_eq_left bound, eq]
    exact ⟨time, by simp, val⟩
  · rw [ite_eq_right bound, h]; simp

/-- Composition at the host boundary. The same token goes to the target at
origin + lead + lane, even if that time is beyond the simulation stop. -/
theorem notify_request (g : FlowGeneratorState) (c : ConstantGenerator)
    (host flow target : U64) (p : event.Event) (kind : g.kind = .Constant c)
    (fire : Fires g.next_emission p) (origin : Nat)
    (due : p.key.time_ns.val = origin + c.interval_ns.val)
    (fits : origin + (timer (.Notify c)).duration ≤ U64.max) :
    let r := StageSpec.expire (timer (.Notify c)) origin target.val p.payload.val
    ∃ signal lane child,
      stage.notify host flow p g = ok (.Ok (signal, lane), sent g c) ∧
      SignalRel signal r ∧ (sent g c).packets_emitted.val = r.packets ∧
      (sent g c).bytes_emitted.val = r.bytes ∧
      stage.delivery p target lane = ok (.Ok child) ∧ child.kind = .RemoteArrival ∧
      r.requests = [.delivery child.target.val child.payload.val child.time_ns.val] := by
  change origin + (c.interval_ns.val + c.first_departure_ns.val) ≤ U64.max at fits
  obtain ⟨signal, hx, sig⟩ := notify_refines g c host flow p kind fire origin due
  have h := delivery_refines p target c.first_departure_ns
  rw [ite_eq_left (by omega)] at h
  obtain ⟨time, emit, val⟩ := h
  exact ⟨_, _, _, hx, sig, rfl, rfl, emit, rfl, by simp [StageSpec.expire, timer,
    StageSpec.Timer.isNotify, StageSpec.Timer.duration, val, due, Nat.add_assoc]⟩

def inbound : InboundProgress → StageSpec.Progress
  | .Segment _ _ n => .delivered n.val

theorem arrival_refines (chunk : U64) :
    ∃ progress, stage.arrival chunk = ok progress ∧ progress = .Segment 0#u64 chunk chunk ∧
      inbound progress = StageSpec.arrival chunk.val := by
  refine ⟨.Segment 0#u64 chunk chunk, ?_, rfl, rfl⟩
  rfl

end StageProof
