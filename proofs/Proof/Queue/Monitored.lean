import Proof.Queue.Arrival
import Proof.Pfc.SwitchArrival
import Proof.Pfc.SwitchComplete

/-! A FIFO arrival at an egress with a PFC monitor. The M10 admission
result takes the policy's answer as an input. Here that answer is the
extracted decision on the waiting count and the very bytes the step
charges, and the placement is the trait's write. -/

namespace QueueRole

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open PfcControl.Switch PfcControl.SwitchRole PfcControl.Reception PfcControl.Switch.Storage
open LeanGuard.Days.Semantics

variable {K C Q : Type} {lanes : pfc.order.Lane K} {contents : K → List U64}
  {ctrl : pfc.reception.Controllers C} {sets : Sets C} {m : Pfc.PauseMask}
  {b : pfc.egress.Buffer K} {q : List Traffic} {cursor : U64} {e : Event}
  {l : Option LinkId} {hop : PfcControl.Switch.Hop} {v : PfcControl.Switch.Packet}
  {ops : scalar.queue.Waiting Q} {values : Q → List PayloadId}

/-- The queue after the step: the placement on a successful admission
that keeps the packet, otherwise unchanged. -/
def after (place : scalar.queue.Place) (ids : List PayloadId) (id : PayloadId) :
    core.result.Result pfc.egress.Admission ExecutionError → List PayloadId
  | .Ok o => if o.kept then placed place ids id else ids
  | .Err _ => ids

theorem arrive_monitored (line : Line ops values) (w : Q) (pol : model.DropMarkPolicy)
    (adm : Admitted pol) (cap seed : U64) (place : scalar.queue.Place)
    (fits : Place.fits place (values w).length) (short : (values w).length ≤ U64.max)
    (pre : BufferView contents b q cursor) (counts : Counts ctrl sets m)
    (rings : Rings lanes contents) (room : Space q)
    (link : Option LinkId) (busy : Option PayloadId) (pending : Bool) (drops : U64)
    (phase : e.key.phase.val = 0) (id : e.payload = v.2.id) (positive : 0 < v.2.size_bytes.val)
    (classes : v.1.priority.val < 8 ∧ v.1.feedback_priority.val < 8)
    (resolved : l = hop v.1 v.2.kind) :
    ∃ count : U64, count.val = (values w).length ∧
    ∃ p h out b' pending' drops' w', p.val = (traffic hop v).priority ∧
      scalar.queue.arrive lanes ctrl ops e 0#u64 v.2 v.1 l pol cap seed b
        ⟨some sets, link, busy⟩ pending drops w place none = ok (out, b', pending', drops', w') ∧
      AdmissionView contents b cursor q m link busy pending drops e l p h (traffic hop v)
        (verdict e.target (decision pol cap count b.bytes v.2 seed e 0#u64))
        (out, b', pending', drops') ∧
      values w' = after place (values w) e.payload out := by
  obtain ⟨count, hc, hlen⟩ := line.count w short
  refine ⟨count, hlen, ?_⟩
  have call := decide_spec pol adm cap count b.bytes v.2 seed e 0#u64
  have regular : PfcControl.Threshold.Ordinary
      (verdict e.target (decision pol cap count b.bytes v.2 seed e 0#u64)) := by
    rcases decision pol cap count b.bytes v.2 seed e 0#u64 with _ | (_ | _ | _) <;>
      first | rfl | trivial
  obtain ⟨p, h, ⟨out, b', pending', drops'⟩, peq, run, view⟩ :=
    arrive_refines (policy :=
      scalar.queue.arrive.closure.Insts.CoreOpsFunctionFnOnceTupleResultQueueAdmissionActionExecutionError
        lanes ctrl ops)
      (ctx := ((none, pol, cap, count, b.bytes, v.2, seed, e, 0#u64) : scalar.queue.arrive.closure K C Q))
      pre counts rings room link busy pending drops phase id positive classes resolved _ regular
      (fun _ _ _ _ => call)
  cases hout : out with
  | Err err =>
    refine ⟨p, h, .Err err, b', pending', drops', w, peq, ?_, hout ▸ view, by simp [after]⟩
    simp only [scalar.queue.arrive, hc, bind_ok, run, hout, uncurry]
  | Ok o =>
    have places : if o.kept then o.choice = some .Enqueue ∨ o.choice = some .Mark
        else o.choice = none ∨ o.choice = some .Drop := by
      have paid := view
      rw [hout] at paid
      dsimp only [AdmissionView] at paid
      split at paid
      · cases paid
      · rename_i a _
        obtain ⟨_, _, _, _, ⟨_, bill⟩, _⟩ := paid
        split at bill
        · obtain ⟨_, eq, cost⟩ := bill
          cases eq
          rw [cost.kept, cost.choice]
          have choices (z : PfcControl.Threshold.Arrival) :
              if admitted z then z.policy.map PfcControl.Threshold.raw = some .Enqueue ∨
                  z.policy.map PfcControl.Threshold.raw = some .Mark
              else z.policy = none ∨ z.policy.map PfcControl.Threshold.raw = some .Drop := by
            unfold admitted
            rcases z.policy with _ | (_ | _ | _) <;> simp [PfcControl.Threshold.raw]
          simpa only [account, Option.map_eq_none_iff] using choices a
        · cases bill.1
    cases hko : o.kept with
    | false =>
      refine ⟨p, h, .Ok o, b', pending', drops', w, peq, ?_, hout ▸ view, by simp [after, hko]⟩
      simp only [hko, Bool.false_eq_true, ite_false] at places
      rcases places with c | c <;> simp only [scalar.queue.arrive, hc, bind_ok, run, hout, uncurry, c]
    | true =>
      simp only [hko, ite_true] at places
      cases place with
      | Tail =>
        obtain ⟨w', happ, hw'⟩ := line.append w e.payload
        refine ⟨p, h, .Ok o, b', pending', drops', w', peq, ?_, hout ▸ view,
          by simp [after, hko, placed, hw']⟩
        rcases places with c | c <;> simp only [scalar.queue.arrive, hc, bind_ok, run, hout, uncurry, c, happ]
      | At i =>
        obtain ⟨w', hput, hw'⟩ := line.put w i e.payload fits
        refine ⟨p, h, .Ok o, b', pending', drops', w', peq, ?_, hout ▸ view,
          by simp [after, hko, placed, hw']⟩
        rcases places with c | c <;> simp only [scalar.queue.arrive, hc, bind_ok, run, hout, uncurry, c, hput]
      | Ranked =>
        refine ⟨p, h, .Ok o, b', pending', drops', w, peq, ?_, hout ▸ view,
          by simp [after, hko, placed]⟩
        rcases places with c | c <;> simp only [scalar.queue.arrive, hc, bind_ok, run, hout, uncurry, c]

end QueueRole

namespace QueueRole

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.scalar
open PfcControl.Switch PfcControl.SwitchRole PfcControl.Reception
open LeanGuard.Days.Semantics

/-- Without a monitor nothing is paused, so the first eligible waiter
is the head, at position zero. -/
theorem first_head (q : List Traffic) (id : PayloadId) (same : q.head?.map Traffic.payload = some id.val) :
    First ({} : Pfc.PauseMask) (q.map Traffic.waiter) 0 (some (0#usize, id)) := by
  cases q with
  | nil => simp at same
  | cons x rest =>
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at same
    simp [First, Pfc.eligible, Traffic.waiter, same]

theorem first_empty : First ({} : Pfc.PauseMask) (([] : List Traffic).map Traffic.waiter) 0 none := by
  simp [First]

/-- Completion at an unmonitored egress: the caller offers the head as the
next eligible waiter, and the M10 completion result applies with nothing
paused. The discipline's finish step is that of the scheduler. -/
theorem complete_unmonitored {T : Type} {finish : Finish T} {ctx : T} (q : List Traffic)
    (head : Option PayloadId) (same : q.head?.map Traffic.payload = head.map UScalar.val)
    (e : Event) (busy : Option PayloadId) (pending : Bool) (cursor departed : U64)
    (answer : PfcControl.Switch.Status) (work : busy = some e.payload → finish.call_once ctx () = ok answer) :
    ∃ result, pfc.egress.complete finish e head busy pending departed ctx = ok result ∧
      CompletionView e (port {} q busy pending cursor) busy departed answer result := by
  cases head with
  | none =>
    cases q with
    | nil => exact complete_refines first_empty e busy pending cursor departed answer work
    | cons x rest => simp at same
  | some id =>
    exact complete_refines (first_head q id same) e busy pending cursor departed answer work

end QueueRole
