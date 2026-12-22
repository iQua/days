import Proof.Dispatch.Host
import Proof.Tcp.Issue
import Proof.Stage.Expiry
import Proof.Credit.Publish

/-! # Protocol emission order at the dispatch boundary

Specialize the protocol rows' output theorems to M3 batches. The runtime
calls must return the very cursor and vector consumed by the FEL. In
particular the transport wake is after its timer, a notification precedes
any successor activation, and a credit return precedes both service events.
-/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime EventProof

/-- M3 with the *observed* final cursor and buffer. The word and vector
    bounds follow from their representations. -/
theorem exact_batch {p : event.Event} {seq last : U64} {before out : Children}
    {rows : List Recorded} (keys : Keys p seq.val rows) (cursor : last.val = seq.val + rows.length)
    (append : out.val = before.val ++ rows.map Recorded.event) :
    Batch p seq before rows last out := by
  have space := out.property
  rw [append, List.length_append, List.length_map] at space
  have bound : seq.val + rows.length ≤ U64.max := by rw [← cursor, U64.max_eq]; exact U64.le_max _
  obtain ⟨i, v, batch⟩ := (batch_iff p seq before rows).mpr ⟨bound, space, keys⟩
  obtain ⟨_, count, appended⟩ := batch_result batch
  have hi : i = last := UScalar.eq_of_val_eq (count.trans cursor.symm)
  have hv : v = out := alloc.vec.Vec.ext _ _ (appended.trans append.symm)
  subst i v
  exact batch

private def stamps (p : event.Event) : Nat → List DaysExecutor.Event → Prop
  | _, [] => True
  | i, e :: es => (e.key.originNode = p.target.val ∧ e.key.originSeq = i ∧
      e.key.phase = DaysExecutor.eventPhase e.kind ∧ key p.key < e.key) ∧ stamps p (i+1) es

private theorem stamps_iff (p : event.Event) (i : Nat) (rows : List Recorded) :
    Keys p i rows ↔ stamps p i (rows.map Recorded.wire) := by
  induction rows generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [Keys, List.map_cons, stamps, ih]
    rfl

open TcpProof.Host (events order tagged)

/-- TCP issue on the empty child buffer. All four combinations of
    timer and transmitter wake are possible. -/
theorem tcp_issue (p : event.Event) (tm : Option image.TcpTimerState)
    (head : Option U64) (seq : U64) (q : Children) (empty : q.val = [])
    (later : ∀ t ∈ tm, p.key.time_ns.val < t.deadline_ns.val) (phase : p.key.phase.val < 2)
    (room : seq.val + (order p tm head).length ≤ U64.max)
    (space : q.val.length + (order p tm head).length ≤ Usize.max) :
    ∃ last out rows, scalar.tcp.issue p.target p tm head seq q = ok (.Ok (), last, out) ∧
      rows.map Recorded.wire = events p.target.val seq.val (order p tm head) ∧
      Batch p seq q rows last out := by
  obtain ⟨last, out, issued, count, written⟩ := TcpProof.Host.issue p tm head seq q later phase room space
  rw [empty, List.map_nil, List.nil_append] at written
  let rows := out.val.map fun x => (⟨x, none, false⟩ : Recorded)
  have obs : rows.map Recorded.wire = events p.target.val seq.val (order p tm head) := by
    unfold rows
    rw [← written, List.map_map]
    rfl
  refine ⟨last, out, rows, issued, obs, exact_batch ?_ ?_ ?_⟩
  · rw [stamps_iff, obs]
    have wake : key p.key < ⟨p.key.time_ns.val, 2, p.target.val, seq.val⟩ :=
      .inr ⟨rfl, .inl phase⟩
    cases tm with
    | none =>
      cases head with
      | none => trivial
      | some id => exact ⟨⟨rfl, rfl, rfl, wake⟩, trivial⟩
    | some t =>
      have after := later t rfl
      cases head with
      | none => exact ⟨⟨rfl, rfl, rfl, .inl after⟩, trivial⟩
      | some id =>
        exact ⟨⟨rfl, rfl, rfl, .inl after⟩, ⟨rfl, rfl, rfl, .inr ⟨rfl, .inl phase⟩⟩, trivial⟩
  · have size := congrArg List.length obs
    rw [List.length_map] at size
    rw [size, count]
    cases tm <;> cases head <;> rfl
  · simp [rows, empty, Function.comp_def]

/-- The actual StageNotify timer selects the pacing handler. It emits
    one packet at the lane delay before successor activation. -/
theorem stage_notify (p : event.Event) (g : image.FlowGeneratorState) (c : image.ConstantGenerator)
    (flow target seq : U64) (before : Children) (timer : p.kind = .PacingTimer)
    (kind : g.kind = .Constant c) (fire : StageProof.Fires g.next_emission p)
    (origin : Nat) (due : p.key.time_ns.val = origin + c.interval_ns.val)
    (positive : 0 < c.first_departure_ns.val)
    (clock : p.key.time_ns.val + c.first_departure_ns.val ≤ U64.max)
    (room : seq.val < U64.max) (space : before.val.length < Usize.max) :
    model.resolve_transition .Host p.kind = ok (some .HostPacingTimer) ∧
    ∃ signal t last out,
      scalar.stage.notify p.target flow p g =
        ok (.Ok (signal, c.first_departure_ns), StageProof.sent g c) ∧
      StageProof.SignalRel signal (StageSpec.expire (StageProof.timer (.Notify c)) origin 0
        p.payload.val) ∧
      scalar.stage.delivery p target c.first_departure_ns =
        ok (.Ok ⟨target, .RemoteArrival, p.payload, t⟩) ∧
      t.val = p.key.time_ns.val + c.first_departure_ns.val ∧
      Batch p seq before [⟨⟨⟨t, 0#u16, p.target, seq⟩, target, .RemoteArrival, p.payload⟩,
        none, false⟩] last out := by
  obtain ⟨signal, update, effect⟩ :=
    StageProof.notify_refines g c p.target flow p kind fire origin due
  have send := StageProof.delivery_refines p target c.first_departure_ns
  rw [ite_eq_left clock] at send
  obtain ⟨t, request, time⟩ := send
  let child : event.Event := ⟨⟨t, 0#u16, p.target, seq⟩, target, .RemoteArrival, p.payload⟩
  obtain ⟨last, out, wrote⟩ := (can_write p child seq before).mpr
    ⟨room, space, rfl, rfl, rfl, .inl (show p.key.time_ns.val < t.val by omega)⟩
  exact ⟨by rw [timer]; rfl, signal, t, last, out, update, effect, request, time,
    .cons wrote (.nil ..)⟩

open ServiceProof

/-- A credit-bearing service gives one three-child batch. This establishes
    the order and inventory call alone. The credit lane does not yet have
    a corresponding DaysExecutor packet kind. -/
theorem credit_service {T : Type} (put : CreditProof.Insert T) (ctx : T)
    (s : Service) (r : scalar.CreditReturnPlan) (channels : Slice image.RemoteChannel)
    (nodes seq d a : U64) (before : Children) (ch : image.RemoteChannel)
    (lane : channels.val[r.channel_index.val]? = some ch) (positive : 0 < ch.min_delay_ns.val)
    (number : s.seq.val = seq.val + 1)
    (fresh : s.parent.target.val + nodes.val * seq.val ≤ U64.max)
    (clock : s.parent.key.time_ns.val + ch.min_delay_ns.val ≤ U64.max)
    (room : seq.val + 3 ≤ U64.max) (space : before.val.length + 3 ≤ Usize.max)
    (stored : ∀ id : event.PayloadId, id.val = s.parent.target.val + nodes.val * seq.val →
      ∃ ctx', scalar.residency.enter put ctx (CreditProof.frame id r) (some s.parent.key.time_ns) = ok (.Ok (), ctx'))
    (phase : s.parent.key.phase.val = 2) (size : 0 < s.bytes.val)
    (delivery : s.link.arrival_time_ns s.start s.bytes = ok (.Ok a))
    (departure : U64.checked_sub a s.link.propagation_ns = some d) :
    let m := CreditSpec.message s.parent.target.val nodes.val seq.val r.flow.val
      r.header.controlled_link.val r.header.credits.val ch.target.val
      s.parent.key.time_ns.val ch.min_delay_ns.val
    ∃ id : event.PayloadId, ∃ ctx' child next last out,
      id.val = m.id ∧
      scalar.residency.enter put ctx (CreditProof.frame id r) (some s.parent.key.time_ns) = ok (.Ok (), ctx') ∧
      wire child false = ⟨⟨m.time, 0, s.parent.target.val, seq.val⟩, m.target, .remoteArrival, m.id, false⟩ ∧
      scalar.credit.publish put s.parent (some r) (.Service s.payload d a (.Ok s.target))
        channels nodes seq ctx before = ok (.Ok (), last, ctx', out) ∧
      Batch s.parent seq before (⟨child, none, false⟩ :: servicePair s d a next) last out := by
  intro m
  obtain ⟨id, ctx', cursor, mid, child, ident, install, index, appended, stamp, publish⟩ :=
    CreditProof.publish_refines (put := put) (ctx := ctx) s.parent r
      (.Service s.payload d a (.Ok s.target)) channels nodes seq before ch lane positive
      ⟨by omega, fresh⟩ clock (by omega) stored
  have same : cursor = s.seq := UScalar.eq_of_val_eq (index.trans number.symm)
  subst cursor
  let control : Recorded := ⟨child, none, false⟩
  have prior : Batch s.parent seq before [control] s.seq mid := by
    refine exact_batch ?_ number appended
    rw [stamps_iff, List.map_singleton, show control.wire = _ from stamp]
    exact ⟨⟨rfl, rfl, rfl, .inl (Nat.lt_add_of_pos_right positive)⟩, trivial⟩
  have len : mid.val.length = before.val.length + 1 := by simp [appended]
  obtain ⟨next, last, out, batch⟩ := (pair_iff s mid d a phase).mpr
    ⟨by omega, by omega, (time_order _ _ _ delivery departure).2.2.mpr size⟩
  have sent : Sent s mid d a next last out := ⟨delivery, departure, batch⟩
  exact ⟨id, ctx', child, next, last, out, ident, install, stamp, publish _ _ _ (service_suffix sent),
    batch_append prior (pair_batch sent)⟩

end DispatchProof
