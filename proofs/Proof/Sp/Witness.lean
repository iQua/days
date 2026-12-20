import Proof.Sp.WitnessArrival
import Proof.Sp.WitnessFeedback
import Proof.Sp.Service
import Proof.Sp.Schedule
import Proof.Pfc.SwitchWitnessSelect

/-! Exercise the selection and start theorems on the successor of the
two arrivals. The controller still holds class three. A busy packet
finishes, then service bypasses the *higher* priority packet. -/
namespace SpProof.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open PfcControl PfcControl.Switch PfcControl.SwitchRole
open PfcControl.HostRole (Descriptors)
open PfcControl.Switch.Witness (inputA inputB held incoming sets mask counts trafficOf
  Service keys fetch route fifo blocked healthy)
open PfcControl.Reception (OrderedSet)
open PfcControl.Reception.Witness.Fifo (flow0 flow1)

def exampleService : Service :=
  ⟨physical, by change 7 ≤ Usize.max; scalar_tac, held, ready, 16#u64,
    1#usize, (inputB 1#u64).2, 0#usize, some 7#u64⟩

private theorem descriptors :
    Descriptors PhysicalQueue.read PhysicalQueue.flows exampleService.packets [flow0, flow1]
      (PhysicalQueue.contents exampleService.queue) physical ∧
    (∀ v ∈ physical, route.call_once [flow0, flow1] v.2 = ok (.Ok (v.1, incoming v.1 v.2.kind))) ∧
    (∀ v ∈ physical, 0 < v.2.size_bytes.val) := by
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intro v mem <;>
    simp only [physical, initialQueue, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | decide

private theorem bypass :
    physical.find? (allowed (mask held)) = some (inputB 1#u64) ∧
    skipped (mask held) physical = 1 ∧
    physical.eraseP (allowed (mask held)) = finalQueue := by
  have off : allowed (mask held) high = false := by
    change Pfc.eligible (mask held) 3 = false
    simp [mask, Pfc.eligible, held]
  have on : allowed (mask held) (inputB 1#u64) = true := by
    change Pfc.eligible (mask held) 0 = true
    simp [mask, Pfc.eligible, Std.HashMap.getD_insert]
  simp [physical, initialQueue, finalQueue, skipped, off, on]

def Served : Prop :=
  pfc.egress.claim ready 14#u64 none true = ok (.Ok (), false) ∧
  ∃ hit reads s rest b signals,
    pfc.order.first Storage.bounded PhysicalQueue.ops OrderedSet.ops keys PhysicalQueue.read
      PhysicalQueue.flows ready.target exampleService.queue (sets held) none
      exampleService.packets [flow0, flow1] = ok (.Ok (hit, reads)) ∧
    pfc.order.selected fetch route hit exampleService.packets [flow0, flow1] = ok (.Ok (some s)) ∧
    Winner priorities (mask held) physical history s (inputB 1#u64) ∧ s.position.val = 1 ∧
    pfc.egress.start Storage.bounded PhysicalQueue.ops fifo ready 0#u64 s
      (blocked none) exampleService.queue none () =
      ok (.Ok (1#u64, signals), b, rest, some 1#u64) ∧
    PhysicalQueue.contents rest = ids finalQueue ∧
    SpSpec.Represents (level priorities) finalQueue
      (SpSpec.remaining (level priorities) (allowed (mask held)) history)

theorem served : Served := by
  have rep := inserted.2.2.2
  have pre : BufferView Slice.val (blocked none) (trafficOf physical) 16#u64 :=
    ⟨rfl, healthy _ 1000#u64 false (by decide) (by decide) rfl rfl,
      by simp [IndexAt, Reception.Indexed, blocked]⟩
  obtain ⟨ds, routes, positive⟩ := descriptors
  obtain ⟨hit, reads, out, run, choice, empty, _, picked⟩ :=
    select_refines (hop := incoming) (lookup := keys) (slot := none) (fetch := fetch)
      (route := route) (ctx := exampleService.packets) (links := [flow0, flow1])
      rep pre (PhysicalQueue.model _) ds (counts held) Storage.bounded_rings rfl ds.packet
      routes ready.target
  cases out with
  | none =>
    have noHit := (rep.first _).trans (empty.mp rfl)
    rw [bypass.1] at noHit
    cases noHit
  | some s =>
    obtain ⟨sel, p, win⟩ := picked s rfl
    have exactPacket := Option.some.inj (win.first.symm.trans bypass.1)
    subst p
    obtain ⟨result, b, rest, busy, signals, start, _, status, payload, left, post⟩ :=
      start_refines (work := fifo) (ctx := ()) (hop := incoming) rep sel win pre
        (PhysicalQueue.model _) ds Storage.bounded_rings ready rfl positive (fun _ _ => rfl)
    rw [status, payload] at start
    rw [bypass.2.2] at left post
    exact ⟨(SpProof.claim_refines ready 14#u64 none true (mask held) physical incoming 16#u64).1,
      hit, reads, s, rest, b, signals, run, choice, win, win.position.trans bypass.2.1,
      start, left, post⟩

open RustTime.mechanism_trace
open LeanGuard.Days.Sp.Semantics (SchedulerState ensureClassConfig stepSchedule)

/-- Local state after the two arrivals and the departure of packet 72.
The checker holds arrival order, while the switch holds physical order. -/
def prior : SchedulerState :=
  { classCount := 2, paused := [3], observed := some ready.key.time_ns.val,
    rate := some outbound.rate_bps.val, queue := history.map (project priorities)
    priorities := ((∅ : Std.HashMap Nat Nat).insert 0 2).insert 1 1 }

private theorem configured : SpSpec.Config (table priorities) prior := by
  refine ⟨.inr rfl, ?_⟩
  intro k v h
  simp only [prior, Std.HashMap.getElem?_insert] at h
  by_cases zero : k = 0
  · subst k
    simp at h
    subst v
    rfl
  by_cases one : k = 1
  · subst k
    simp at h
    subst v
    rfl
  simp [Ne.symm zero, Ne.symm one] at h

private theorem transmitted (l : LinkDescriptor) (rate : (TimeProof.link l).rateBps ≠ 0)
    (serial : DaysExecutor.serializationTimeNs (1000#u64).val (TimeProof.link l).rateBps = 1000)
    (total : DaysExecutor.linkArrivalTimeNs (TimeProof.link l) (7000#u64).val (1000#u64).val = 8000) :
    l.arrival_time_ns 7000#u64 1000#u64 = ok (.Ok 8000#u64) := by
  have h := TimeProof.arrival_time_ns_refines l 7000#u64 1000#u64
  have fits : ¬ U64.max < 1000 := by scalar_tac
  have due : ¬ U64.max < 8000 := by scalar_tac
  rw [serial, total, TimeProof.Refines, ite_eq_right rate, ite_eq_right fits, ite_eq_right due] at h
  obtain ⟨n, run, eq⟩ := h
  have t : n = 8000#u64 := UScalar.eq_of_val_eq eq
  exact t ▸ run

def Scheduled : Prop :=
  ∀ line, ∃ s r id next,
    Winner priorities (mask held) physical history s (inputB 1#u64) ∧
    sp_record .Schedule ready.key outbound.source 0#usize priorities s.packet (some 8000#u64) =
      ok (.Ok (.Sp r)) ∧ sp_scheduler_id r.node r.queue_id = ok id ∧
    sp_physical flow1 outbound.id = ok 0#u8 ∧
    let e := observe r id 0 (some outbound.rate_bps.val)
    ensureClassConfig line prior e = .ok next ∧
    stepSchedule line next e = .ok { next with
      queue := (initialQueue.tail ++ [high, low]).map (project priorities)
      pending := some (SpSpec.pending (project priorities (inputB 1#u64)) 8000 line) }

theorem scheduled : Scheduled := by
  intro line
  obtain ⟨_, _, _, s, _, _, _, _, _, win, _⟩ := served
  let monitors : Slots := fun link => if link = outbound.id then some none else none
  have safe : ReservedFrom flow1 monitors [] 1 := fun _ _ _ _ _ => .inl rfl
  have source : SwitchLink flow1 outbound.id := by
    change 14#u64 ∈ [2#u64, 9#u64, 17#u64, 13#u64, 6#u64] → _
    simp
  have data : TrafficAt flow1 monitors [] (inputB 1#u64).2 outbound.id := by
    change 14#u64 ∈ [1#u64, 7#u64, 14#u64, 15#u64, 8#u64]
    simp
  have clear : ∀ c, Pfc.eligible (mask held) c = !prior.paused.contains c := by
    intro c
    by_cases h : c = 3
    · subst c
      simp [prior, Pfc.eligible, mask, held]
    · simp [prior, Pfc.eligible, mask, Std.HashMap.getD_insert, h, Ne.symm h]
  have clock : outbound.arrival_time_ns ready.key.time_ns s.packet.size_bytes =
      ok (.Ok 8000#u64) := by
    rw [win.descriptor]
    exact transmitted outbound (by decide) (by decide) (by decide)
  obtain ⟨deadline, r, id, c, next, sub, record, identify, lookup, cls, check, _, step⟩ :=
    schedule_record (by simp [priorities]) inserted.2.2.2 win outbound ready.key 0#usize line
      safe source ⟨none, by simp [monitors]⟩ rfl data (by decide) (by decide) clock
      configured clear rfl (by decide) rfl
  have due : deadline = 8000#u64 := Option.some.inj (sub.symm.trans (by rfl))
  have which : c = 0#u8 := UScalar.eq_of_val_eq (cls.trans win.priority)
  subst deadline c
  have erased := inserted.2.2.2.erase win.first (project priorities) (by decide)
  rw [← erased] at step
  exact ⟨s, r, id, next, win, record, identify, lookup, check, step⟩

def Realized (actual : Capture) : Prop :=
  actual = captured ∧ Imported ∧ Inserted ∧ Served ∧ Scheduled ∧ FeedbackChecked

theorem applies : Realized captured :=
  ⟨rfl, imported, inserted, served, scheduled, feedback_checked⟩

end SpProof.Witness
