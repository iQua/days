import Proof.RoceTick.Debit

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

/-- A positive controller maximum is needed only to compare variable windows. -/
def WindowOK (c : SenderConfig) : Prop :=
  c.variableWindow = true → 0 < c.maximumRateBps

/-- Exact comparison domain on a pending packet. Saturation at maxU64
    cannot change the answer while nextPsn is strictly below totalBytes.
    Only a disabled controller maximum can require the extra guard. -/
def WindowAt (c : SenderConfig) (rate : Nat) (s : SenderState) : Prop :=
  c.windowBytes ≠ 0 → c.variableWindow = true → c.maximumRateBps = 0 →
    0 < s.nextPsn - s.sndUna → min maxU64 (c.windowBytes * rate) ≤ s.nextPsn - s.sndUna

theorem pending_domain_iff (g : FlowGeneratorState) (r : RoceGenerator)
    (hp : r.next_psn.val < r.pacer.total_bytes.val) :
    boundDomain r ↔ WindowAt (senderConfig r) r.controller.current_rate_bps.val (senderState g r) := by
  constructor
  · exact fun h enabled variableWindow => (h enabled variableWindow).1
  · intro h enabled variableWindow
    refine ⟨h enabled variableWindow, ?_⟩
    have limit : r.pacer.total_bytes.val ≤ maxU64 := U64.le_max _
    intro overflow
    omega

theorem WindowOK.atState {c : SenderConfig} (h : WindowOK c) (rate : Nat) (s : SenderState) :
    WindowAt c rate s := by
  intro _ variableWindow zero
  exact False.elim ((Nat.ne_of_gt (h variableWindow)) zero)

/-- The cheap tests before Scalar calls the closing helper. -/
def candidate (r : RoceGenerator) (sent : Option RoceEmission) : Bool :=
  r.window_bytes != 0#u64 && sent.isSome &&
    (r.variable_window || core.num.U64.saturating_sub r.next_psn r.snd_una ≥ r.window_bytes)

def close (r : RoceGenerator) (sent : Option RoceEmission) (floor : U64) : Result Bool :=
  if candidate r sent then scalar.closing_send_should_park r floor else ok false

def closePark (c : SenderConfig) (rate due next : Nat)
    (s : SenderState) (e : Option Emission) : Bool :=
  e.isSome && windowBound c rate s && !(c.variableWindow && due ≤ next) &&
    s.rtoDeadlineNs != some next

private theorem candidate_of_bound (g : FlowGeneratorState) (r : RoceGenerator) (e : RoceEmission)
    (h : windowBound (senderConfig r) r.controller.current_rate_bps.val (senderState g r)) :
    candidate r (some e) = true := by
  have hs : (core.num.U64.saturating_sub r.next_psn r.snd_una).val =
      r.next_psn.val - r.snd_una.val := by
    have := U64.le_max r.next_psn
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hz : r.window_bytes.val = 0
  · simp [windowBound, window, senderConfig, hz] at h
  cases hv : r.variable_window
  · simp [windowBound, window, senderConfig, senderState, hz, hv] at h
    simp [candidate, hz, hv, hs, h]
  · simp [candidate, hz, hv]

theorem close_refines (g : FlowGeneratorState) (r : RoceGenerator) (sent : Option RoceEmission)
    (next : U64) (hw : boundDomain r)
    (ho : sent.isSome → r.rto_ns.val ≠ 0 → r.snd_una.val < g.bytes_emitted.val) :
    close r sent next = ok (closePark (senderConfig r) r.controller.current_rate_bps.val
      (controllerDue r.controller) next.val (senderState g r) (sent.map emission)) := by
  cases sent with
  | none => simp [close, candidate, closePark]
  | some e =>
    by_cases hit : candidate r (some e) = true
    · by_cases off : r.rto_ns.val = 0
      · simp [close, hit, closePark, closing_all, heldAt, dueBy, (bound_agrees_iff g r).mpr hw,
          off, senderState, senderConfig]
      · simp [close, hit, closing_refines g r next hw (ho rfl off), closePark]
    · have hn : ¬windowBound (senderConfig r) r.controller.current_rate_bps.val
          (senderState g r) = true := fun hb => hit (candidate_of_bound g r e hb)
      simp [close, hit, closePark, Bool.eq_false_iff.mpr hn]

/-- Only `next` is enqueued. `query` also retains a suppressed, closing or
    beyond-stop tick for comparison with LeanGuard's stop query. -/
structure Landing where
  g : FlowGeneratorState
  r : RoceGenerator
  next : Option U64
  query : Option U64

/-- Scalar clears the armed bit on entry and sets it exactly when returning
    a new pacing timer. The extracted settlement also updates both mirrors. -/
def land (g : FlowGeneratorState) (r : RoceGenerator) (parked : GeneratorStatus)
    (next query : Option U64) : Step Landing := do
  let after := {r with pacer_armed := next.isSome}
  let t ← scalar.settle_roce_sender g after parked
  ok (.Ok ⟨{t with kind := .Roce after}, after, next, query⟩)

structure Observed (s : SenderState) (l : Landing) : Prop where
  state : senderState l.g l.r = s
  kind : l.g.kind = .Roce l.r
  outstanding : l.g.feedback.outstanding_bytes.val = s.bytesEmitted - s.sndUna
  unacknowledged : l.g.feedback.unacknowledged_bytes.val = s.bytesEmitted - s.sndUna

def settled (g : FlowGeneratorState) (r : RoceGenerator) (parked : GeneratorStatus)
    (next : Option U64) : SenderState :=
  settle (senderConfig r) r.controller.current_rate_bps.val
    (senderState (updateStatus g parked) {r with pacer_armed := next.isSome}) (status parked)

/-- The supplied status takes precedence over the generator's old status
    when computing an unarmed view. -/
theorem land_refines (g : FlowGeneratorState) (r : RoceGenerator) (parked : GeneratorStatus)
    (next query : Option U64)
    (hw : next.isSome → armedDomain r) (ho : r.snd_una.val ≤ g.bytes_emitted.val) :
    ∃ l, land g r parked next query = ok (.Ok l) ∧
      Observed (settled g r parked next) l ∧
      l.r = {r with pacer_armed := next.isSome} ∧ l.g.flow = g.flow ∧
      l.g.next_emission.departure_time_ns = g.next_emission.departure_time_ns ∧
      l.next = next ∧ l.query = query := by
  let a := {r with pacer_armed := next.isSome}
  have hd : settleDomain a := fun _ ha => hw ha
  obtain ⟨t, ht, hs, _, _⟩ := settle_sender_refines (updateStatus g parked) a hd ho
  obtain ⟨n, hn, vn⟩ := settle_sender_all g a parked ho
  change scalar.settle_roce_sender g a parked = ok t at ht
  rw [hn] at ht
  simp only [ok.injEq] at ht
  subst t
  refine ⟨⟨{mirror g (machineSettled a parked) n with kind := .Roce a}, a, next, query⟩,
    ?_, ⟨hs, rfl, vn, vn⟩, rfl, rfl, rfl, rfl, rfl⟩
  unfold a at hn
  simp only [land, hn, bind_ok]
  rfl

end RoceTickProof
