import Proof.Pfc.SwitchDrain

/-! Service always consumes a ready token. The payload removed from the
physical queue drives the discipline, the debit and both children. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole PortQueue Storage
open LeanGuard.Days.Semantics

variable {K Q T : Type} {lanes : pfc.order.Lane K} {contents : K → List U64}
  {ops : pfc.host.Queue Q} {values : Q → List PayloadId} {queue : Q}
  {b : pfc.egress.Buffer K} {q : List Traffic} {cursor : U64} {m : Pfc.PauseMask}
  {indexed : Bool} {s : PfcSelection} {e : Event}

abbrev Status := core.result.Result Unit ExecutionError

theorem claim_refines (e : Event) (link : LinkId) (busy : Option PayloadId)
    (pending : Bool) (m : Pfc.PauseMask) (q : List Traffic) (cursor : U64) :
    let p := port m q busy pending cursor
    let status := if busy.isSome then
      (.Err (.SwitchAlreadyTransmitting e.target link) : Status) else .Ok ()
    pfc.egress.claim e link busy pending = ok (status, (claim p).ready) ∧
      claim p = service p none ∧ (busy.isSome → ∀ hit, claim p = service p hit) := by
  cases busy <;> exact ⟨rfl, rfl, by simp [claim, service, port]⟩

theorem Pick.remove (pick : Pick indexed m q s) (deque : Deque ops values queue)
    (ids : (values queue).map UScalar.val = q.map Traffic.payload) :
    ∃ rest, ops.remove queue s.position = ok (some s.packet.id, rest) ∧
      values rest = (values queue).eraseIdx s.position.val ∧
      (values rest).map UScalar.val = (q.eraseIdx s.position.val).map Traffic.payload := by
  have same : ((values queue).map UScalar.val)[s.position.val]? = some s.packet.id.val := by
    rw [ids, List.getElem?_map, pick.payload.1]; rfl
  rw [List.getElem?_map] at same
  obtain ⟨id, found, eq⟩ := Option.map_eq_some_iff.mp same
  obtain rfl := UScalar.eq_of_val_eq eq
  obtain ⟨rest, run, erase⟩ := deque.remove s.position _ found
  exact ⟨_, run, erase, by rw [erase, ← List.eraseIdx_map, ids, List.eraseIdx_map]⟩

abbrev Discipline (T Q : Type) := core.ops.function.FnOnce T (Q × PayloadId) Status

abbrev StartStatus := core.result.Result (PayloadId × Threshold.Signals) ExecutionError

def StartView (lanes : pfc.order.Lane K) (contents : K → List U64) (b b' : pfc.egress.Buffer K) (busy : Option PayloadId)
    (q : List Traffic) (m : Pfc.PauseMask) (e : Event) (cursor : U64)
    (s : PfcSelection) (h : s.priority.val < 8) (answer : Status) (out : StartStatus) : Prop :=
  match answer with
  | .Err err => out = .Err err ∧ b' = b ∧ busy = none
  | .Ok _ =>
    let remaining := q.eraseIdx s.position.val
    ∃ actual, out = .Ok (s.packet.id, actual) ∧ busy = some s.packet.id ∧
      (∀ pending, port m remaining busy false cursor =
        service (port m q none pending cursor) (some (winner s))) ∧
      Drained b.ingresses b'.ingresses e q s h actual ∧
      b'.bytes.val = depth remaining ∧ Popped lanes b.order b'.order s ∧
      ∀ after : U64, cursor.val + 2 ≤ after.val → BufferView contents b' remaining after

private theorem committed (m : Pfc.PauseMask) (q : List Traffic)
    (s : PfcSelection) (pending : Bool) (cursor : U64) :
    port m (q.eraseIdx s.position.val) (some s.packet.id) false cursor =
      service (port m q none pending cursor) (some (winner s)) := by
  simp only [port, service, Option.map_none, Option.map_some, winner, chosen, List.eraseIdx_map]

/-- The callback may reject the ordinary discipline update. Its input
is all and only the remaining payloads. No debit precedes its success. -/
theorem start_refines {work : Discipline T Q} {ctx : T}
    (pre : BufferView contents b q cursor) (rings : Rings lanes contents)
    (pick : Pick b.order.isSome m q s) (h : s.priority.val < 8)
    (deque : Deque ops values queue) (ids : (values queue).map UScalar.val = q.map Traffic.payload)
    (phase : e.key.phase.val = 2) (positive : 0 < s.packet.size_bytes.val)
    (discipline : ∀ rest, values rest = (values queue).eraseIdx s.position.val →
      ∃ answer, work.call_once ctx (rest, s.packet.id) = ok answer) :
    ∃ result b' rest busy answer, pfc.egress.start lanes ops work e 0#u64 s b queue none ctx =
        ok (result, b', rest, busy) ∧
      work.call_once ctx (rest, s.packet.id) = ok answer ∧
      values rest = (values queue).eraseIdx s.position.val ∧
      (values rest).map UScalar.val = (q.eraseIdx s.position.val).map Traffic.payload ∧
      StartView lanes contents b b' busy q m e cursor s h answer result := by
  obtain ⟨rest, remove, remaining, ids'⟩ := pick.remove deque ids
  obtain ⟨answer, run⟩ := discipline rest remaining
  simp only [pfc.egress.start, remove, bind_ok, uncurry, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, run]
  cases answer with
  | Err err =>
    simp only [bind_ok, bind_tc_ok, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨_, _, _, _, _, rfl, run, remaining, ids', rfl, rfl, rfl⟩
  | Ok _ =>
    obtain ⟨actual, i, back, get, debit, state⟩ := drain_refines pre.health pick h phase positive
    obtain ⟨u, _, _, _, _, health⟩ := show Drained _ _ _ _ _ _ _ from state
    obtain ⟨n, count, size⟩ := pick.total pre
    obtain ⟨order, pop, valid⟩ := pre.order.pop rings pick
    have trig : pfc.egress.trigger e 0#u64 s.packet s.priority =
      ok (trigger e s.packet s.priority) := rfl
    simp only [bind_ok, uncurry, get, trig, debit, lift, count]
    cases old : b.order with
    | none =>
      have absent : order = none := by simpa [old, Popped] using pop
      subst order
      exact ⟨_, _, _, _, _, rfl, run, remaining, ids', _, rfl, rfl, fun z => committed m q s z cursor,
        state, size, by rw [old]; rfl, fun after spent => ⟨size, health, valid after spent⟩⟩
    | some o =>
      rw [old] at pop
      obtain ⟨key, next, update, rfl, seq⟩ := pop
      simp only [update, bind_ok, uncurry, core.option.Option.is_some, Option.isSome_some,
        massert, ite_true]
      exact ⟨_, _, _, _, _, rfl, run, remaining, ids', _, rfl, rfl, fun z => committed m q s z cursor,
        state, size, by rw [old]; exact ⟨_, _, update, rfl, seq⟩,
        fun after spent => ⟨size, health, valid after spent⟩⟩

end PfcControl.Switch
