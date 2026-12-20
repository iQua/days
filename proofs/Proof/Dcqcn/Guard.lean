import LeanGuard.Days.DcqcnEventLog
import Proof.Dcqcn.HostSpec
import Proof.Dcqcn.Validity
import Proof.Dcqcn.TickSpec
import Proof.Dcqcn.Feedback
import Proof.Time.Key

/-! LeanGuard's DCQCN event log against the host specification.

`DcqcnEventLog.checkRow` is the row check LeanGuard replays over the Days
controller records (`stepRow` adds the per-flow continuity and grid checks). A
row is accepted when its configuration and both states are valid, its phase
and bound fit its kind, and its after-state and counts are `expected`:
`onFeedback` for a CNP, `settle` for a freezing tick and `materialize` for any
other tick.

`tick_guarded` and `feedback_guarded` show that every record of
`DcqcnHostSpec.tick` and `DcqcnHostSpec.feedback`, from a valid controller at
an event of the matching phase (a tick below the largest time), passes the
row check. `tick_record_guarded` and `feedback_record_guarded` compose them
with `tick_refines` and `feedback_refines`: every record the shipped steps
write passes LeanGuard's row check at its own event key, node and flow. -/

namespace DcqcnProof

open LeanGuard.Days.Dcqcn LeanGuard.Days LeanGuard.Shared

/-- The event-log kind of a specification record. -/
def guardKind : DcqcnHostSpec.Kind → DcqcnEventLog.Kind
  | .feedback => .feedback
  | .tick => .tick

/-- The LeanGuard row of a specification record at an event of a node and flow. -/
def guardRow (key : DaysExecutor.EventKey) (node flow : Nat) (c : Config)
    (r : DcqcnHostSpec.Record) (line : Nat) : DcqcnEventLog.Row :=
  ⟨key, node, flow, guardKind r.kind, r.bound, r.frozen, r.counts, c, r.before, r.after, line⟩

/-- The row check accepts a row whose conditions hold, with `expected` left abstract. -/
theorem checkRow_ok (row : DcqcnEventLog.Row) (hc : validConfig row.config = true)
    (hb : validState row.config row.before = true) (ha : validState row.config row.after = true)
    (hbound : row.boundNs = row.key.timeNs + row.key.phase)
    (hkind : (row.kind = .feedback ∧ row.key.phase = 0 ∧ row.frozen = false) ∨
      (row.kind = .tick ∧ row.key.phase = 1))
    (he : DcqcnEventLog.expected row = (row.after, row.counts)) :
    DcqcnEventLog.checkRow row = .ok () := by
  unfold DcqcnEventLog.checkRow
  rcases hkind with ⟨hk, hp, hf⟩ | ⟨hk, hp⟩
  · simp [require, hc, hb, ha, hbound, hk, hp, hf, he]; rfl
  · simp [require, hc, hb, ha, hbound, hk, hp, he]; rfl

/-- Every pacing-tick record of the specification passes LeanGuard's row check. -/
theorem tick_guarded (c : Config) (p : DcqcnHostSpec.Pacing) (s : DcqcnHostSpec.Source)
    (stop : Nat) (key : DaysExecutor.EventKey) (node flow line : Nat)
    (hc : validConfig c = true) (hs : validState c s.controller = true)
    (phase : key.phase = 1) (below : key.timeNs < maxU64) :
    DcqcnEventLog.checkRow
      (guardRow key node flow c (DcqcnHostSpec.tick c p s key.timeNs stop).record line) =
      .ok () := by
  have hb : DcqcnHostSpec.tickBound key.timeNs = key.timeNs + 1 := by
    unfold DcqcnHostSpec.tickBound later; omega
  obtain ⟨ctrl, pacer, nx0, arr⟩ := s
  have hv := successors_valid (DcqcnHostSpec.tickBound key.timeNs) hc hs
  rcases hm : materialize c ctrl (DcqcnHostSpec.tickBound key.timeNs) with ⟨ct, k⟩
  rw [hm] at hv
  rw [spec_tick c p ctrl pacer nx0 arr key.timeNs stop ct k hm]
  generalize DcqcnHostSpec.pending _ = P
  apply checkRow_ok
  · exact hc
  · exact hs
  · cases P
    · exact hv.2.2
    · exact hv.1
  · show DcqcnHostSpec.tickBound key.timeNs = key.timeNs + key.phase
    rw [hb, phase]
  · exact Or.inr ⟨rfl, phase⟩
  · cases P
    · rfl
    · show materialize c ctrl (DcqcnHostSpec.tickBound key.timeNs) = (ct, k)
      exact hm

/-- Every CNP record of the specification passes LeanGuard's row check. -/
theorem feedback_guarded (c : Config) (p : DcqcnHostSpec.Pacing) (s : DcqcnHostSpec.Source)
    (key : DaysExecutor.EventKey) (node flow line : Nat)
    (hc : validConfig c = true) (hs : validState c s.controller = true) (phase : key.phase = 0)
    (r : DcqcnHostSpec.Record) (hr : (DcqcnHostSpec.feedback c p s key.timeNs).2 = some r) :
    DcqcnEventLog.checkRow (guardRow key node flow c r line) = .ok () := by
  have hv := successors_valid key.timeNs hc hs
  rcases hf : onFeedback c s.controller key.timeNs with ⟨ct, k⟩
  rw [hf] at hv
  unfold DcqcnHostSpec.feedback at hr
  split at hr
  · simp only [hf, Option.some.injEq] at hr
    subst hr
    apply checkRow_ok
    · exact hc
    · exact hs
    · exact hv.2.1
    · show key.timeNs = key.timeNs + key.phase
      rw [phase, Nat.add_zero]
    · exact Or.inl ⟨rfl, phase, rfl⟩
    · exact hf
  · cases hr

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar in
/-- With a full trace, the record the shipped pacing tick writes passes LeanGuard's row check
at its event key, node and flow. -/
theorem tick_record_guarded (node : NodeId) (nc stop : U64) (parent : Event)
    (packet : PacketDescriptor) (g : FlowGeneratorState) (d : DcqcnGenerator) (seq sourced : U64)
    (rec : Option dcqcn.DcqcnTransitionRecord) (due : TickDue g d parent) (h : Admitted g d)
    (token : packet.size_bytes.val =
      min d.rate.packet_size_bytes.val (d.rate.total_bytes.val - g.bytes_emitted.val))
    (room : d.rate.credit_quanta.val +
      (if parent.key.time_ns.val + d.rate.pacing_interval_ns.val ≤ stop.val then 2 else 1) *
        (d.controller.config.maximum_rate_bps.val * d.rate.pacing_interval_ns.val) ≤ U128.max)
    (phase : parent.key.phase.val = 1) (below : parent.key.time_ns.val < maxU64) (line : Nat) :
    ∃ res g' seq' sourced' rec',
      scalar.dcqcn.tick node nc stop true parent packet g seq sourced rec =
        ok (res, g', seq', sourced', rec') ∧
      ∀ t, res = .Ok (some t) → ∃ x, rec' = some x ∧
        DcqcnEventLog.checkRow (guardRow (EventProof.key x.key) x.node.val x.flow.val
          (cfg d.controller.config) (record x) line) = .ok () := by
  have hv := h.config
  have hs := h.valid
  obtain ⟨res, g', seq', sourced', rec', hrun, hres⟩ :=
    tick_refines node nc stop true parent packet g d seq sourced rec due h token room
  refine ⟨res, g', seq', sourced', rec', hrun, ?_⟩
  rintro t rfl
  obtain ⟨d', -, -, -, hrec, -⟩ := hres
  obtain ⟨x, hx, hrx, hkey, -, -⟩ := hrec
  refine ⟨x, hx, ?_⟩
  rw [hrx, hkey]
  exact tick_guarded (cfg d.controller.config) (pace d.rate) (source g d.controller d.rate)
    stop (EventProof.key parent.key) _ _ line hv hs phase below

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar in
/-- The record the shipped CNP step writes passes LeanGuard's row check at its event key,
node and flow. -/
theorem feedback_record_guarded (parent : Event) (node : NodeId) (flow : FlowId)
    (g : FlowGeneratorState) (d : DcqcnGenerator) (h : Admitted g d)
    (phase : parent.key.phase.val = 0) (line : Nat) :
    ∃ res g', scalar.dcqcn.feedback parent node flow g = ok (res, g') ∧
      ∀ x, res = .Ok (some x) →
        DcqcnEventLog.checkRow (guardRow (EventProof.key x.key) x.node.val x.flow.val
          (cfg d.controller.config) (record x) line) = .ok () := by
  have hv := h.config
  have hs := h.valid
  obtain ⟨res, g', hrun, hres⟩ := feedback_refines parent node flow g d h
  refine ⟨res, g', hrun, ?_⟩
  rintro x rfl
  obtain ⟨d', -, -, hout, hkey, -⟩ := hres
  obtain ⟨hk, -, -⟩ := hkey x rfl
  rw [hk]
  exact feedback_guarded (cfg d.controller.config) (pace d.rate) (source g d.controller d.rate)
    (EventProof.key parent.key) _ _ line hv hs phase (record x) (by simpa [EventProof.key] using hout.symm)

end DcqcnProof
