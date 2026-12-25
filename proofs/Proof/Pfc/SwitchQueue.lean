import Proof.Pfc.SwitchInitial
import Proof.Pfc.ReceptionSwitchStore
import Proof.Pfc.ThresholdCertificate

/-! Join the physical buffer with the FIFO order and the monitor for
the actual packet. The same cursor bounds every key in a live order. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole Storage
open RustTime.scalar.pfc.order (Lane PfcClassOrder)
open LeanGuard.Days.Semantics

def IndexAt {K : Type} (contents : K → List U64) (order : Option (PfcClassOrder K))
    (q : List Traffic) (cursor : U64) : Prop :=
  Reception.Indexed contents order (q.map Traffic.waiter) cursor

structure BufferView {K : Type} (contents : K → List U64) (b : pfc.egress.Buffer K)
    (q : List Traffic) (cursor : U64) : Prop where
  total : b.bytes.val = depth q
  health : Healthy b.ingresses q
  order : IndexAt contents b.order q cursor

variable {K : Type} {lanes : Lane K} {contents : K → List U64}
  {order : Option (PfcClassOrder K)} {ms : Meters} {q : List Traffic} {cursor : U64}

theorem IndexAt.stored {xs : PortQueue.Packets} {hop : Hop}
    (h : IndexAt contents order (xs.map (traffic hop)) cursor) : Stored contents order xs := by
  intro o ho
  obtain ⟨es, table, waiters⟩ := h o ho
  exact ⟨es, cursor, table, by rw [List.map_map] at waiters; exact waiters⟩

theorem IndexAt.advance (h : IndexAt contents order q cursor)
    {next : U64} (later : cursor.val ≤ next.val) : IndexAt contents order q next :=
  Reception.Indexed.advance h next later

/-- The physical payload deque is nonzero-sized. Its allocation bound
also provides space for the class key of any successful insertion. -/
def Space (q : List Traffic) : Prop := q.length < 2 ^ 63 ∧ q.length < Usize.max

theorem IndexAt.push (h : IndexAt contents order q cursor)
    (rings : Rings lanes contents) (room : Space q)
    {p : Usize} (small : p.val < 8) {x : Traffic} (classEq : x.priority = p.val) :
    ∃ next, (match order with
      | none => next = none
      | some o => ∃ o', o.push lanes p = ok o' ∧ next = some o' ∧
        o'.next_seq.val = o.next_seq.val + 1) ∧
      IndexAt contents next (q ++ [x]) cursor := by
  cases order with
  | none => exact ⟨none, rfl, fun _ he => by cases he⟩
  | some o =>
    obtain ⟨es, table, waiters⟩ := h o rfl
    have size : es.length = q.length := by simpa using congrArg List.length waiters
    obtain ⟨o', run, advanced, valid⟩ := table.push rings (size ▸ room.1) (size ▸ room.2)
      x.waiter p classEq.symm (show x.priority < 8 from classEq ▸ small)
    refine ⟨some o', ⟨o', run, rfl, advanced⟩, ?_⟩
    rintro o'' eq
    obtain rfl := Option.some.inj eq
    exact ⟨_, valid, by simp [waiters]⟩

def port (mask : Pfc.PauseMask) (q : List Traffic) (busy : Option PayloadId)
    (pending : Bool) (cursor : U64) : Port :=
  ⟨mask, q.map Traffic.waiter, busy.map UScalar.val, pending, cursor.val⟩

def trigger (e : Event) (d : PacketDescriptor) (p : Usize) : pfc.threshold.Trigger :=
  ⟨e.key, e.target, 0#u64, p, d.flow, d.size_bytes⟩

theorem trigger_input (good : Healthy ms q) (e : Event) (d : PacketDescriptor)
    (l : Option LinkId) (p : Usize) (small : p.val < 8) :
    Threshold.Input (lookup ms l) (trigger e d p)
      ((chosen (0#usize, p, l) d).1.trigger (EventProof.wire e false)) := by
  refine ⟨small, rfl, rfl, rfl, ?_, rfl, rfl, rfl, good.valid l p small⟩
  intro x hx
  obtain rfl := (lookup_link hx).2
  rfl

end PfcControl.Switch
