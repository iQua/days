import Proof.Roce.Frame
import Proof.Nscc.Holds

/-!
# The tick and the frame of a sender with NSCC

`host::pair::selective_tick` is `NsccSpec.tick`, and `host::pair::selective_frame` is `NsccSpec.frame`. The generic host code calls
both with the controller of the pair.
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce
open SelectiveSpec (sizeOfOrd psnOfOrd nextOrdinal SelectiveSenderState minAckSizeBytes)
open SelectiveProof (SenderInv selectiveConfig selectiveSenderState conf CursorLeMin facts_iff Moved)
open RoceProof (rate Ready emission freshPayload end_ns_spec)
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : roce_selective.RoceSelectiveSenderState}
  {n : nscc.NsccSender} {bytes budget : Nat} {q : NsccSpec.Sender}

/-- `card::release` keeps all that NSCC knows. -/
theorem released (inv : SenderInv g r s) :
    SenderInv { g with next_emission := { g.next_emission with status := .Blocked } } { r with pacer_armed := false } s :=
  facts_iff.mpr {inv.facts with}

/-- **`selective_tick` is `tick`.** -/
theorem tick_spec {context : scalar.host.pair.Context} {rows rows' : scalar.host.RoceRows} {tick : Option U64}
    {control : Option nscc.NsccSender} (h : Holds g r s n bytes budget q)
    (run : scalar.host.pair.selective_tick context g r s (some n) rows = ok (.Ok tick, g', r', control, rows')) :
    let q' := NsccSpec.tick (conf r s) (configOf n.config) context.parent.key.time_ns.val context.stop_time_ns.val q
    control = some n ∧ Holds g' r' s n bytes budget q' ∧ tick.map (·.val) = q'.recovery.pacer.due ∧ Moved g r s g' r' s := by
  intro q'
  unfold scalar.host.pair.selective_tick scalar.card.release at run
  obtain ⟨before, -, run⟩ := ran run
  simp only [bind_ok, uncurry_apply_pair] at run
  obtain ⟨done, -, run⟩ := ran run
  obtain ⟨⟨s₁, frozen⟩, choice, run⟩ := ran run
  obtain rfl : s = s₁ := by split at choice <;> cases CardProof.same choice <;> rfl
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨row, d⟩, phase, run⟩ := ran run
  obtain rfl := phase_quiet h.ready h.off phase
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨res, g₂, r₂, k₂⟩, decided, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as found
  have inv := released h.stands.recovered
  have ready : Ready { r with pacer_armed := false } := h.ready.follows rfl rfl rfl h.ready.alpha h.ready.dormant h.ready.fixed
  obtain ⟨rfl, holds, timer, settled⟩ := settled_spec (was := false) (h.stands.move inv rfl) h.few h.cursor ready h.mode h.window
    h.line (by simp) (fun _ _ => ⟨by simp, by simp⟩) decided
  have here : NsccSpec.settle (conf { r with pacer_armed := false } s) (configOf n.config) context.parent.key.time_ns.val
      context.stop_time_ns.val { q with recovery := { selectiveSenderState { g with next_emission := { g.next_emission with
        status := .Blocked } } { r with pacer_armed := false } s with
          pacer := CardProof.pacerOf false { g.next_emission with status := .Blocked } false } } = q' := by
    show _ = NsccSpec.settle _ _ _ _ { q with recovery.pacer := .resting }
    rw [h.stands.recovery]
    rfl
  have holds : Holds g₂ r₂ s n bytes budget q' := by rw [← here]; exact holds
  have timer : found.map (·.val) = q'.recovery.pacer.due := by rw [← here]; exact timer
  have ends : control = some n ∧ tick = found ∧ g' = g₂ ∧ r' = r₂ := by
    cases before with
    | none => cases CardProof.same run; exact ⟨rfl, rfl, rfl, rfl⟩
    | some v =>
      obtain ⟨w, -, run⟩ := ran run
      obtain ⟨m, -, run⟩ := ran run
      cases CardProof.same run
      exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ends
  exact ⟨rfl, holds, timer, ⟨by rw [settled.sender], by rw [settled.sender], by rw [settled.generator], ⟨rfl, rfl, rfl⟩,
    settled.departure⟩⟩

/-- The packet that leaves: the ordinal that `selective::framed` computes from its number is the one that recovery chose. -/
theorem chosen_ordinal {c : SelectiveSpec.Config} {now : Nat} {x y : SelectiveSenderState} {e : RoceEmission} {timer : Option Nat}
    {mtu : U64} (is : mtu.val = c.sender.mtuBytes) (some_ : 0 < mtu.val)
    (step : SelectiveSpec.send c now x = some (y, emission e, timer)) :
    ∃ ord : U64, e.psn / mtu = ok ord ∧ nextOrdinal c x = some ord.val ∧ e.bytes.val ≤ mtu.val := by
  unfold SelectiveSpec.send at step
  obtain ⟨o, next, made⟩ := Option.map_eq_some_iff.mp step
  have sent : emission e = ⟨psnOfOrd c.sender.mtuBytes o, sizeOfOrd c.sender.mtuBytes c.sender.totalBytes o, !x.pendingRepairs.isEmpty⟩ := by
    dsimp only at made
    split at made <;> [skip; split at made] <;> rename_i repair <;>
      (have pair := ((Prod.mk.injEq ..).mp ((Prod.mk.injEq ..).mp made).2).1; rw [← pair])
  have psn : e.psn.val = o * mtu.val := by rw [is]; exact congrArg (·.psn) sent
  have size : e.bytes.val = sizeOfOrd c.sender.mtuBytes c.sender.totalBytes o := congrArg (·.bytes) sent
  obtain ⟨ord, run, value⟩ := div64 e.psn (y := mtu) some_.ne'
  rw [psn, Nat.mul_div_cancel _ some_] at value
  exact ⟨ord, run, by rw [next, value], by rw [size, is]; exact Nat.min_le_left _ _⟩

theorem frame_config {n n' : nscc.NsccSender} {ord size : U64} {again : Bool}
    (run : nscc.NsccSender.frame n ord size again = ok n') : n'.config = n.config := by
  unfold nscc.NsccSender.frame at run
  obtain ⟨⟨a, b⟩, first, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨c, -, run⟩ := ran run
  cases CardProof.same run
  rfl

/-- **`selective_frame` is `frame`.** `chosen`: the card chooses only a sender that waits (`CardProof.choose_spec`). `few`: the budget
has room for the largest packet of the flow. `end_` is when the packet has left the card. -/
theorem frame_spec {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' : U64}
    {rows rows' : scalar.host.RoceRows} {frame : scalar.host.pair.Frame} {control : Option nscc.NsccSender}
    (h : Holds g r s n bytes budget q) (chosen : q.recovery.pacer = .waiting) (few : budget + min r.pacer.mtu_bytes.val r.pacer.total_bytes.val < mostEvents)
    (run : scalar.host.pair.selective_frame context g r s (some n) next sourced link rows =
      ok (.Ok frame, g', r', s', control, next', sourced', rows')) :
    ∃ (end_ : U64) (packet : RoceEmission) (n' : nscc.NsccSender) (q' : NsccSpec.Sender), control = some n' ∧ n'.config = n.config ∧ Holds g' r' s' n' bytes (budget + packet.bytes.val) q' ∧
      0 < packet.bytes.val ∧ packet.bytes.val ≤ r.pacer.mtu_bytes.val ∧
      end_.val = context.parent.key.time_ns.val + DaysExecutor.serializationTimeNs packet.bytes.val link.rate_bps.val ∧
      NsccSpec.frame (conf r s) (configOf n.config) context.parent.key.time_ns.val end_.val context.stop_time_ns.val q =
        some (q', emission packet, frame.timer_ns.map (·.val)) ∧
      frame.data = ⟨packet.payload, context.flow, packet.bytes, false,
        .RoceData ⟨packet.psn, context.parent.key.time_ns, packet.retransmission⟩⟩ ∧
      freshPayload context.node context.node_count next sourced packet.payload next' sourced' ∧
      frame.tick_ns.map (·.val) = q'.recovery.pacer.due ∧ Moved g r s g' r' s' := by
  unfold scalar.host.pair.selective_frame scalar.card.release at run
  obtain ⟨before, -, run⟩ := ran run
  obtain ⟨⟨res, g₁, r₁, s₁, n₁, o₁⟩, built, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as both
  obtain ⟨packet, timer⟩ := both
  simp only [bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨row, d⟩, phase, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨res, ends, run⟩ := ran run
  pass run as end_
  obtain ⟨⟨k₁, back⟩, told, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨res, g₂, r₂, k₂⟩, decided, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as found
  obtain ⟨window, -⟩ := h.open_ (h.can_send chosen)
  obtain ⟨sent, inv₁, cursor₁, fresh, filled, changed⟩ :=
    SelectiveProof.emit_spec minAckSizeBytes h.stands.recovered h.cursor window built
  have mtu₁ : r₁.pacer.mtu_bytes = r.pacer.mtu_bytes := by obtain ⟨_, ⟨_, _, e⟩, _⟩ := changed; rw [e]
  obtain ⟨ord, named, picked, short⟩ := chosen_ordinal (mtu := r.pacer.mtu_bytes) rfl h.stands.recovered.facts.mtu sent
  have few₁ : budget + packet.bytes.val < mostEvents := by
    unfold SelectiveSpec.send at sent
    rw [picked] at sent
    simp only [Option.map_some, Option.some.injEq] at sent
    have size : packet.bytes.val = SelectiveSpec.sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val ord := by
      have := congrArg (fun x : SelectiveSenderState × LeanGuard.Days.Roce.Emission × Option Nat => x.2.1.bytes) sent
      dsimp only at this
      rw [show (emission packet).bytes = packet.bytes.val from rfl] at this
      rw [← this]
      split <;> [rfl; split <;> rfl]
    have : SelectiveSpec.sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val ord ≤
        min r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
      unfold SelectiveSpec.sizeOfOrd; omega
    omega
  obtain ⟨n', framed, stands₁⟩ := frame_refines h.stands minAckSizeBytes context.parent.key.time_ns ord packet.bytes inv₁ changed
    picked sent rfl few₁
  have told : k₁ = some n' ∧ ∀ x, back (some x) = some x := by
    simp only [scalar.selective.framed, mtu₁, named, bind_ok] at told
    rw [show packet.retransmission = (emission packet).retransmission from rfl, framed, bind_ok] at told
    cases CardProof.same told
    exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨rfl, back'⟩ := told
  have config := frame_config framed
  obtain ⟨⟨_, _, gen₁⟩, ⟨_, _, send₁⟩, ⟨_, _, _, _, _, _, _, sel₁⟩⟩ := changed
  have ctrl₁ : r₁.controller = r.controller := by rw [send₁]
  have ready₁ : Ready r₁ := h.ready.follows (by rw [send₁]; rfl) ctrl₁ rfl h.ready.alpha h.ready.dormant h.ready.fixed
  have mode₁ : r₁.congestion_control = .Nscc := by rw [send₁]; exact h.mode
  obtain rfl := phase_quiet ready₁ (by simp [RoceProof.enabled, RoceProof.senderConfig, mode₁]) phase
  have ready : Ready { r₁ with pacer_armed := false } := ready₁.follows rfl rfl rfl ready₁.alpha ready₁.dormant ready₁.fixed
  obtain ⟨rfl, holds, tick, settled⟩ := settled_spec (was := false) (stands₁.move (released inv₁) rfl) few₁ cursor₁ ready mode₁
    (by rw [show ({ r₁ with pacer_armed := false } : RoceGenerator).window_bytes = r₁.window_bytes from rfl, send₁]; exact h.window)
    (by rw [config, show ({ r₁ with pacer_armed := false } : RoceGenerator).controller = r₁.controller from rfl, ctrl₁]; exact h.line)
    (by simp) (fun _ _ => ⟨by simp, by simp⟩) decided
  have cfg : conf { r₁ with pacer_armed := false } s₁ = conf r s := by rw [send₁, sel₁]; rfl
  dsimp only at holds tick
  rw [cfg, config] at holds tick
  have ends' : control = some n' ∧ frame.timer_ns = timer ∧ frame.tick_ns = found ∧
      frame.data = ⟨packet.payload, context.flow, packet.bytes, false,
        .RoceData ⟨packet.psn, context.parent.key.time_ns, packet.retransmission⟩⟩ ∧
      g' = g₂ ∧ r' = r₂ ∧ s' = s₁ ∧ next' = n₁ ∧ sourced' = o₁ := by
    cases before with
    | none =>
      simp only [bind_ok, scalar.qp.data, back'] at run
      cases CardProof.same run
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some v =>
      simp only [scalar.qp.data, back'] at run
      obtain ⟨o, -, run⟩ := ran run
      simp only [bind_ok] at run
      cases CardProof.same run
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, time, tick', data, rfl, rfl, rfl, rfl, rfl⟩ := ends'
  refine ⟨end_, packet, n', _, rfl, config, holds, filled, short, end_ns_spec ends, ?_, data, fresh, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold NsccSpec.frame
    rw [h.stands.recovery, picked, sent, time]
    rfl
  · rw [tick', tick]; rfl
  · rw [settled.sender, send₁]
  · rw [settled.sender, ctrl₁]
  · rw [settled.generator, gen₁]
  · rw [sel₁]; exact ⟨rfl, rfl, rfl⟩
  · rw [settled.departure, gen₁]

end NsccProof
