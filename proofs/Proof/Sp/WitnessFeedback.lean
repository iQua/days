import Proof.Sp.Capture
import Proof.Sp.Import

/-! At 753 ns a pacing timer and a RoCE ACK share the split flow. Neither
contributes a generic feedback start, whatever the route positions.
Link 5 is idle and link 2 is serving the ACK carrying the CE echo. -/
namespace SpProof.Witness

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.mechanism_trace
open RustTime.validate.sp RustTime.scalar
open PfcControl.Validated.Witness (reader items enumeration)

def switches : Slots := fun l =>
  if l = 5#u64 then some none else if l = 2#u64 then some (some ack) else none
def monitors : Monitor Unit := reader fun _ => switches
def scratch := Slice.from [false, false, false, false, false, false] (by simp; scalar_tac)
def position (pos : PayloadId → Usize) : PfcControl.Scope.Position Unit := reader fun _ => pos
def events := Slice.from splitEvents (by simp [splitEvents]; scalar_tac)

private theorem reverse : Reverse split scratch monitors () switches := by
  refine ⟨?_, fun _ _ _ => rfl⟩
  intro l h
  change l ∈ [1#u64, 5#u64, 2#u64] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

private theorem reserved : ReservedFrom split switches [] 1 := by
  intro j pos bound
  change j < 3 at bound
  have idx : j = 1 ∨ j = 2 := by omega
  rcases idx with rfl | rfl
  · change Safe split switches [] 1 5#u64
    rw [Safe, show switches 5#u64 = some none from rfl]
    intro b h
    cases h
    exact Or.inr ⟨by decide, by simp, by simp [serving]⟩
  · change Safe split switches [] 2 2#u64
    rw [Safe, show switches 2#u64 = some (some ack) from rfl]
    intro b h
    cases h
    refine Or.inr ⟨by decide, by simp, ?_⟩
    change ∀ c ∈ some 1, c = 1
    simp

def FeedbackChecked : Prop :=
  (∀ pos, ∃ marked start reset,
    mark scratch split.route.deref true = ok marked ∧
    RustTime.validate.pfc.scope.first items (position pos) splitPackets () = ok start ∧
    ambiguous monitors split marked start () = ok none ∧
    mark marked split.route.deref false = ok reset ∧ reset.val = scratch.val) ∧
  ReservedFrom split switches [] 1 ∧
  sp_physical split 2#u64 = ok 1#u8 ∧ split.packet_priority ack.kind = ok 1#u8 ∧
  sp_departure events 2#u64 ack.id = ok (some 758#u64) ∧
  ∃ q k v r id, sp_packet 2#u64 feedbackTable ack = ok (.Ok (q, k, v)) ∧
    fields q k v 1 = project feedbackTable (split, ack) ∧
    sp_record .Depart complete.key 2#u64 0#usize feedbackTable ack (some 758#u64) =
      ok (.Ok (.Sp r)) ∧ sp_scheduler_id r.node r.queue_id = ok id ∧
    BusyPair id.val 1 (project feedbackTable (split, ack)) 758 (some 100000000000)
      (observe r id 1 (some 100000000000))

theorem feedback_checked : FeedbackChecked := by
  have empty : Marks scratch [] := by
    intro j h
    rw [List.getElem?_eq_getElem h]
    change j < 6 at h
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have bounds : ∀ l ∈ split.route.val, l.val < scratch.val.length := by
    intro l h
    change l ∈ [0#u64, 3#u64, 4#u64] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide
  have source : SwitchLink split 2#u64 := fun _ => ⟨2, by decide, rfl⟩
  have atLink : 2#u64 ∈ split.reverse_route.val := by
    change 2#u64 ∈ [1#u64, 5#u64, 2#u64]
    simp
  obtain ⟨c, q, k, v, r, id, get, kind, eq, time, row, view, emit, identify, steps⟩ :=
    busy_record (t := feedbackTable) (d := ack) (route := split.reverse_route.deref)
      (by simp [feedbackTable]) reserved source rfl rfl rfl atLink
      2#u64 0#usize 100000000000#u64 events complete rfl rfl
  have physical : c = 1#u8 := UScalar.eq_of_val_eq eq
  subst c
  rw [view] at steps
  refine ⟨?_, reserved, get, kind, time, q, k, v, r, id, row, view, emit, identify, steps⟩
  intro pos
  obtain ⟨marked, start, out, reset, set, first, run, iff, clear, clean⟩ :=
    check_m4 (location := position pos) (index := ()) (pos := pos)
      (by decide) empty bounds reverse (enumeration splitPackets) (fun _ _ => rfl)
  have passed : out = none := iff.mpr reserved
  exact ⟨marked, start, reset, set, first, passed ▸ run, clear, clean⟩

end SpProof.Witness
