import Proof.Pfc.ForecastRegistry
import Proof.Pfc.ValidatedCheckpoint
import Proof.Pfc.ValidatedOrder

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control
open RustTime.validate.pfc.forecast

/-- Raw successful calls to record, in the same order as the pending
events. Neither controller keys nor deadlines are inputs to this filter. -/
def command (r : Routes) (e : Event) : Option Command :=
  match e.kind, (r.packet e.payload).kind with
  | .RemoteArrival, .Pfc header => some (e, header)
  | _, _ => none

private theorem subsequence (r : Routes) (events : List Event) :
    List.Sublist ((events.filterMap (command r)).map Prod.fst) events := by
  induction events with
  | nil => exact .slnil
  | cons e tail ih =>
    rw [List.filterMap_cons]
    cases h : command r e with
    | none => exact .cons _ ih
    | some a =>
      have eq : a.1 = e := by
        unfold command at h
        split at h <;> simp at h
        rw [← h]
      simpa only [List.map_cons, eq] using List.Sublist.cons_cons e ih

/-- An arbitrary imported control, as found in the pending events, is
on a real enabled monitor. If a trace issues a new signal, M9's order
guarantee holds for this particular imported assignment. The sparse
sweep's iteration order is arbitrary and the empty fast path is allowed.
Registry.ready discharges the structural premise, and Pass consists of
the raw forecast calls with the per-monitor threshold histories. -/
theorem future_order {T M L A : Type} {ops : Timeline T} (db : Tables ops)
    {next : Monitors M} {it : M} {find : Last L} {last : L} {lookup : Arrival A} {ctx : A}
    {events : Slice Event} {channels : Slice RemoteChannel} {charges : Slice ControlWork}
    {links : Slice LinkDescriptor} {src dst : T} {entries xs : List Ingress}
    (r : Routes) {table : Directory} (ready : Ready xs links channels table)
    {signals : Signals} {startNode endNode : Origins} {startLane endLane : Charges}
    (pass : Pass signals startNode startLane xs endNode endLane)
    (slots : ∀ i, i < channels.val.length → charges.val[i]? = some (endLane i))
    (rates : ∀ link ∈ links.val, 0 < link.rate_bps.val)
    (enum : Enumerates next it entries)
    (rows : ∀ n i, (n, i) ∈ entries ↔ ∃ target link, table (n, target, link) = some i)
    (ordered : Chronological events.val)
    (idle : ∀ n, db.busy src n = none)
    (reads : ∀ e ∈ events.val, r.reads lookup ctx e)
    {I S : Type} {actions : Actions S} {log : Log actions} {byKey : Index I} {i : I}
    {a b : S} (j : Journal log byKey i table a b (events.val.filterMap (command r)))
    (saved : ∀ k, find.call last k = ok (deadline (log.atKey b k)))
    (run : (∀ k, log.atKey b k = none) ∨
      check next find lookup ops events (channels, charges) links it last ctx src = ok (none, dst))
    (e : Event) (h : PfcHeader) (pending : e ∈ events.val)
    (remote : e.kind = .RemoteArrival) (control : (r.packet e.payload).kind = .Pfc h) :
    h.priority.val < 8 ∧
    ∃ m controlled channel reverse top tail,
      let q := Admission.monitors m h.priority.val
      let rows := events.val.map r.row
      events.val = top :: tail ∧
      table (address (e, h)) = some m ∧ (e.key.origin_node, m) ∈ xs ∧
      m.controlled_link = h.controlled_link ∧ q.xoff ≠ 0 ∧
      links.val[m.controlled_link.val]? = some controlled ∧ controlled.source = e.target ∧
      channels.val[m.control_channel_index.val]? = some channel ∧
      links.val[channel.link.val]? = some reverse ∧
      reverse.delay_ns 64#u64 = ok (.Ok channel.min_delay_ns) ∧
      (signals (e.key.origin_node, m) h.priority.val ≠ 0 →
        InFlight.Ordered
          (cutLane top.key.time_ns e.key.time_ns channel.min_delay_ns e.key.origin_node controlled
            q.asserted rows)
          q (wire e.key.origin_node.val m.controlled_link.val h.priority.val rows)) := by
  have mem : (e, h) ∈ events.val.filterMap (command r) :=
    List.mem_filterMap.mpr ⟨e, pending, by simp [command, remote, control]⟩
  obtain ⟨m, declared, bound, enabled⟩ := (imported log j.lookup j.run).1 _ mem
  obtain ⟨here, id, controlled, channel, reverse, link, target, lane, back, time⟩ := ready.row _ _ declared
  obtain ⟨top, tail, first⟩ : ∃ t rest, events.val = t :: rest := by
    cases head : events.val with
    | nil => simp [head] at pending
    | cons t rest => exact ⟨t, rest, rfl⟩
  refine ⟨bound, m, controlled, channel, reverse, top, tail, first, declared, here, id.symm,
    enabled, link, target, lane, back, time, ?_⟩
  intro issued
  let p := UScalar.cast .Usize h.priority
  have current : p.val = h.priority.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hp : p.val < 8 := current.trans_lt bound
  rw [← current] at issued
  have active := pass.active ready.valid m.control_channel_index.val p.val hp
    (.inr ⟨(e.key.origin_node, m), here, rfl, issued⟩)
  rw [flag_at _ p hp] at active
  have sorted := List.pairwise_map.mp (List.Pairwise.sublist (subsequence r events.val) ordered)
  have classEq : UScalar.cast .U8 p = h.priority :=
    (UScalar.eq_equiv _ _).mpr ((narrow p hp).trans current)
  let key := (m.control_channel_index, UScalar.cast .U8 p)
  have onLane : belongs table key (e, h) := by simp [belongs, declared, key, classEq]
  obtain ⟨time, endAt, earlier⟩ := through log _ _ sorted j.lookup j.run mem onLane
  have timing := saved key
  rw [endAt] at timing
  rcases run with empty | checked
  · simp [empty, deadline] at endAt
  have member : (e.key.origin_node, m) ∈ entries :=
    (rows _ _).mpr ⟨e.target, h.controlled_link, declared⟩
  have unique (n : NodeId) (i : PfcIngressState) (there : (n, i) ∈ entries)
      (same : n = e.key.origin_node) (sameLink : i.controlled_link = m.controlled_link) : i = m := by
    obtain ⟨t, l, hit⟩ := (rows n i).mp there
    exact same_ingress ready.distinct here n i (ready.row _ _ hit).1 same sameLink
  have rate := rates controlled (List.mem_of_getElem? link)
  have slot := slots _ (List.getElem?_eq_some_iff.mp lane).choose
  have order := check_order db r e.key.origin_node m p hp channel _ controlled time top tail lane
    slot link rate active timing enum member unique ordered first idle reads checked
  rw [← current, Admission.monitor_at m p hp]
  exact fun t possible => earlier.trans (order t possible)

end PfcControl.Validated.Forecast
