import Proof.Pfc.SwitchWitnessWake
import Proof.Pfc.SwitchCapacity

/-! Both PFC frames go to node five on channel nine. Only the
fresh identifier is read by insertion. The Rust cut checks its absence
in the entire parent inventory, independent of the queue state. -/

namespace PfcControl.Switch.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open SwitchRole PortQueue Reception Reception.Witness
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

private def saved (r : Threshold.Resident) : ResidentPacket :=
  { descriptor := r.descriptor, source_time_ns := r.created, transmitters := r.transmitters,
    before_trim := 0#u32, terminal := r.terminal }

private def entry (r : ResidentPacket) : Threshold.Resident :=
  ⟨r.descriptor, r.source_time_ns, r.transmitters, r.terminal⟩

/-- A packet store that is its own table. -/
def put : Threshold.Insert Threshold.Inventory where
  contains t p := ok (t p.val).isSome
  get_mut t p := ok ((t p.val).map saved, fun r => Function.update t p.val (r.map entry))
  insert t r := ok ((t r.descriptor.id.val).map saved,
    Function.update t r.descriptor.id.val (some (entry r)))
  remove t p := ok ((t p.val).map saved, Function.update t p.val none)

theorem store (ctx : Threshold.Inventory) : Threshold.Store put ctx id := by
  intro p t
  simp only [id, put, residency.enter, bind_ok]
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
