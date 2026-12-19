import Proof.Pfc.SwitchWitnessWake
import Proof.Pfc.SwitchCapacity

/-! Both PFC frames go to node five on channel nine. Only the
fresh identifier is read by insertion. The Rust cut checks its absence
in the entire parent inventory, independent of the queue state. -/

namespace PfcControl.Switch.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole HostRole Reception Reception.Witness
open Reception.Witness.Fifo (flow0 flow1)
open LeanGuard.Days.Semantics

open EventProof (Children wire)

def edge (pause : Bool) : Threshold.Request := ⟨9, 0, 5, 3, pause⟩

def reverseLink : LinkDescriptor := ⟨12#u64, 12#u64, 5#u64, 8000000000#u64, 0#u64⟩

def lanes : ChannelMap := fun _ => ⟨TimeProof.link reverseLink, 5⟩

private theorem travel (l : LinkDescriptor) (rate : (TimeProof.link l).rateBps ≠ 0)
    (serial : DaysExecutor.serializationTimeNs (64#u64).val (TimeProof.link l).rateBps = 64)
    (total : DaysExecutor.linkDelayNs (TimeProof.link l) (64#u64).val = 64) :
    l.delay_ns 64#u64 = ok (.Ok 64#u64) := by
  have delay := TimeProof.delay_ns_refines l 64#u64
  have fits : ¬ U64.max < 64 := by scalar_tac
  rw [serial, total, TimeProof.Refines, ite_eq_right rate, ite_eq_right fits,
    ite_eq_right fits] at delay
  obtain ⟨n, run, eq⟩ := delay
  have t : n = 64#u64 := UScalar.eq_of_val_eq eq
  exact t ▸ run

theorem routed (e : Event) (controller : e.target = 14#u64) (pause : Bool) :
    links.val[12]? = some reverseLink ∧
      Threshold.Routed channels e (edge pause) (lanes (edge pause)) := by
  have run := travel reverseLink (by decide) (by decide) (by decide)
  exact ⟨rfl, ⟨⟨14#u64, 5#u64, 12#u64, .RemoteArrival, 64#u64⟩, reverseLink, rfl, rfl,
    controller.symm, rfl, rfl, rfl, run⟩⟩

def journal : Projection Unit := ⟨(), true, [], fun _ => none⟩

def vacant : Threshold.Inventory := fun _ => none

private def write (ctx : Threshold.Inventory) (p : PacketDescriptor × U64) :
    Status × Threshold.Inventory :=
  if (ctx p.1.id.val).isSome then (.Err (.DuplicatePayload p.1.id), ctx)
  else (.Ok (), Function.update ctx p.1.id.val (some ⟨p.1, some p.2, 0#u64, false⟩))

def put : Threshold.Insert Threshold.Inventory :=
  ⟨⟨fun t a => ok (write t a).1⟩, fun t a => ok (write t a)⟩

theorem store (ctx : Threshold.Inventory) : Threshold.Store put ctx id := by
  intro p t
  simp only [id, put, write]
  split
  · rfl
  · exact ⟨_, rfl, rfl⟩

variable {e : Event} {seq next : U64} {actual : Threshold.Signals} {u : Threshold.Update}
  {op : pfc.egress.Suffix} {s : Suffix} {status : Status}

abbrev Posted (e : Event) (seq : U64) (actual : Threshold.Signals) (u : Threshold.Update)
    (op : pfc.egress.Suffix) (s : Suffix) (status : Status) (next : U64) :=
  Effects (Model.sink Unit) id journal id put vacant channels lanes e 18#u64 seq empty
    actual u op s status next

theorem delivered (posted : Posted e seq actual u op s status next)
    (room : seq.val ≤ 33)
    (fits : ∀ r ∈ u.record.bind Threshold.Record.request,
      (delivery lanes e 18#u64 seq r).canIssue (fun _ => false)) :
    status = .Ok () ∧ next.val = seq.val +
      (children (wire e false) seq.val ((u.record.bind Threshold.Record.request).map
        (delivery lanes e 18#u64 seq)) s).length := by
  obtain ⟨_, _, _, pub⟩ := posted.issued
  have success : status = .Ok () := by
    apply pub.succeeds fits
    have edgeCount : (u.record.bind Threshold.Record.request).toList.length ≤ 1 := by
      cases u.record.bind Threshold.Record.request <;> simp
    have suffix (start : Nat) : (s.events (wire e false) start).length ≤ 2 := by
      cases s with
      | wake token => cases token <;> simp [Suffix.events]
      | serve => simp [Suffix.events]
    have := suffix (seq.val + (u.record.bind Threshold.Record.request).toList.length)
    unfold maxWord
    omega
  subst status
  exact ⟨rfl, pub.success.2.1⟩

end PfcControl.Switch.Witness
