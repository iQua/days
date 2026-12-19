import Proof.Pfc.SwitchService

/-! Connect the decisions to the live logger and publisher. Both use
the returned row and plan. A successful pair accounts for the two
cursor increments needed by the next indexed selection. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open EventProof (Children wire)
open SwitchRole

variable {K T B L : Type} {table : T → Threshold.Inventory} {put : Threshold.Insert T} {ctx : T}
  {channels : Slice RemoteChannel} {lanes : ChannelMap} {e : Event}
  {ops : pfc.reception.Sink L} {log : L → Reception.Projection B}
  {ms ms' : Meters} {l : Option LinkId} {p : Usize} {h : p.val < 8}
  {actual : Threshold.Signals} {u : Threshold.Update}
  {fifo : Bool} {m : LeanGuard.Days.Semantics.Pfc.PauseMask} {q : List Traffic}
  {contents : K → List U64} {b b' : pfc.egress.Buffer K} {cursor : U64}

/-- The interfaces are independent. The log contains the typed
threshold projection. Intervening ordinary operations establish the
packet-store projection at publication time. -/
structure Effects (ops : pfc.reception.Sink L) (log : L → Reception.Projection B) (t : L)
    (table : T → Threshold.Inventory) (put : Threshold.Insert T) (ctx : T)
    (channels : Slice RemoteChannel) (lanes : ChannelMap) (e : Event)
    (count cursor : U64) (before : Children) (actual : Threshold.Signals) (u : Threshold.Update)
    (op : pfc.egress.Suffix) (s : Suffix) (status : Status) (next : U64) : Prop where
  observed : ∃ t' kept, pfc.egress.record ops t actual.2 = ok ((log t).full, t') ∧
    log t' = (log t).append (kept.map RustTime.mechanism_trace.MechanismTransitionRecord.PfcThreshold) ∧
    List.Forall₂ Threshold.RecordView kept (rows (log t).full u)
  issued : ∃ ctx' after, pfc.egress.publish put e actual.1 op channels count cursor ctx before =
      ok (status, next, ctx', after) ∧
    Publication table ctx ctx' lanes e count cursor next before after status
      (u.record.bind Threshold.Record.request) s

theorem Pressure.effects (step : Pressure ms ms' l p h actual u)
    (logger : Reception.SinkOps ops log) (t : L) (room : (log t).log.length < Usize.max)
    (store : Threshold.Store put ctx table)
    (route : ∀ r ∈ actual.1.map Threshold.request, Threshold.Routed channels e r (lanes r))
    (count cursor : U64) (before : Children) (space : before.val.length + 3 ≤ Usize.max)
    {op : pfc.egress.Suffix} {s : Suffix} (plan : Plans e op s) :
    ∃ status next, Effects ops log t table put ctx channels lanes e count cursor before
      actual u op s status next := by
  rw [step.output.frame] at route
  obtain ⟨_, _, _, _, call, result⟩ := publish_refines step plan store route count cursor before space
  exact ⟨_, _, step.record logger t (fun _ _ => room), _, _, call, result⟩

theorem Popped.present {rings : pfc.order.Lane K}
    {old next : Option (pfc.order.PfcClassOrder K)} {sel : PfcSelection}
    (change : Popped rings old next sel) : next.isSome = old.isSome := by
  cases old with
  | none => rw [show next = none from change]
  | some o =>
    obtain ⟨_, _, _, rfl, _⟩ := change
    rfl

/-- The ready token and threshold update used for the children are
the ones returned by this admission. The charge uses the physical
pre-state total. A successful publication may advance the cursor. -/
theorem AdmissionView.effects {link : Option LinkId} {busy : Option PayloadId}
    {x : Traffic} {answer : Threshold.Decision} {out : pfc.egress.Admission}
    {pending ready : Bool} {drops drops' : U64}
    (result : AdmissionView contents b cursor q m link busy pending drops e l p h x answer
      (.Ok out, b', ready, drops'))
    (active : Active fifo b.order.isSome m)
    (phase : e.key.phase.val = 0)
    (logger : Reception.SinkOps ops log) (t : L) (room : (log t).log.length < Usize.max)
    (store : Threshold.Store put ctx table)
    (route : ∀ r ∈ out.update.1.map Threshold.request, Threshold.Routed channels e r (lanes r))
    (count : U64) (before : Children) (space : before.val.length + 3 ≤ Usize.max) :
    ∃ a status next, Threshold.arrive (x.trigger (wire e false)) (cell b.ingresses l p h)
        (Threshold.decision answer) = .ok a ∧
      Effects ops log t table put ctx channels lanes e count cursor before out.update a.update
        (.Wake out.token) (.wake (arrival (port m q busy pending cursor) link.isSome x a))
        status next ∧
      Active fifo b'.order.isSome m ∧
      (status = .Ok () → ∀ q', Placement b.order.isSome out.kept q q' x →
        BufferView contents b' q' next) := by
  dsimp only [AdmissionView] at result
  split at result
  · cases result
  rename_i a move
  obtain ⟨signals, step, _, _, ⟨_, paid⟩, preserves⟩ := result
  split at paid
  case isFalse => cases paid.1
  obtain ⟨_, eq, bill⟩ := paid
  cases eq
  obtain rfl := bill.signals
  have early : e.key.phase.val < DaysExecutor.eventPhase .txReady := by rw [phase]; decide
  obtain ⟨status, next, effects⟩ :=
    step.effects logger t room store route count cursor before space (.wake out.token early)
  refine ⟨a, status, next, move, ?_, ?_, ?_⟩
  · rw [bill.token] at effects
    exact effects
  · rw [bill.indexed]; exact active
  · rintro rfl q' place
    have pre := preserves out rfl q' place
    obtain ⟨_, _, _, posted⟩ := effects.issued
    have inc := posted.success.2.1
    exact ⟨pre.total, pre.health, pre.order.advance (by omega)⟩

/-- The two service children both name the packet removed at the
winning physical position. The preceding RESUME, when requested,
is part of the same vector. -/
theorem StartView.effects {op : pfc.order.Lane K} {s : PfcSelection}
    {answer : Status} {busy : Option PayloadId} {bound : s.priority.val < 8}
    {payload : PayloadId}
    (result : StartView op contents b b' busy q m e cursor s bound answer (.Ok (payload, actual)))
    (active : Active fifo b.order.isSome m)
    (tx arrival : U64) (target : NodeId)
    (later : e.key.time_ns.val < tx.val) (arrives : e.key.time_ns.val < arrival.val)
    (logger : Reception.SinkOps ops log) (t : L) (room : (log t).log.length < Usize.max)
    (store : Threshold.Store put ctx table)
    (route : ∀ r ∈ actual.1.map Threshold.request, Threshold.Routed channels e r (lanes r))
    (count : U64) (before : Children) (space : before.val.length + 3 ≤ Usize.max) :
    ∃ u status next, Threshold.drain ((winner s).1.trigger (wire e false))
        (cell b.ingresses s.incoming_link s.priority bound) = some u ∧
      Effects ops log t table put ctx channels lanes e count cursor before actual u
        (.Service payload tx arrival (.Ok target))
        (.serve s.packet.id.val tx.val arrival.val target.val) status next ∧
      Active fifo b'.order.isSome m ∧
      (status = .Ok () → BufferView contents b' (q.eraseIdx s.position.val) next) := by
  cases answer with
  | Err _ => cases result.1
  | Ok _ =>
    obtain ⟨signals, eq, _, _, drained, _, keys, preserves⟩ := result
    cases eq
    obtain ⟨change, move, step, _⟩ := drained
    obtain ⟨status, next, effects⟩ := step.effects logger t room store route count cursor before
      space (.service _ tx arrival target later arrives)
    refine ⟨change, status, next, move, effects, ?_, ?_⟩
    · rw [keys.present]; exact active
    · rintro rfl
      obtain ⟨_, _, _, posted⟩ := effects.issued
      exact preserves _ (by have := posted.pair; omega)

/-- When departure and the ordinary completion bookkeeping return,
the reserved token is exactly the ordinary suffix. A previously
pending event is never overwritten. -/
theorem CompletionView.emit {p : Port} {busy busy' token : Option PayloadId}
    {departed nextCount : U64} {ready : Bool} {answer : Status}
    (result : CompletionView e p busy departed answer (.Ok token, busy', ready, nextCount))
    (phase : e.key.phase.val = DaysExecutor.eventPhase .txComplete)
    (cursor : U64) (before : Children) (space : before.val.length + 2 ≤ Usize.max) :
    ∃ status next after, pfc.egress.Suffix.emit (.Wake token) e cursor before =
        ok (status, next, after) ∧
      SuffixView e cursor next before after status (.wake (completion p)) := by
  unfold CompletionView at result
  split at result
  case isFalse => cases result
  cases answer with
  | Err _ => cases result
  | Ok _ =>
    obtain ⟨_, _, rest⟩ := result
    split at rest
    · cases rest.1
    obtain ⟨_, eq, tokenEq, _⟩ := rest
    cases eq
    have early : e.key.phase.val < DaysExecutor.eventPhase .txReady := by rw [phase]; decide
    rw [← tokenEq]
    exact suffix_refines (.wake token early) cursor before space

end PfcControl.Switch
