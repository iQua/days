import Proof.Pfc.ReceptionWitnessCut

/-! The host cut has one real RoCE pair, parked at generator position
zero. Its data class comes from the flow descriptor. Admission runs the
inventory scan against that same pair and the stored controller sets. -/

namespace PfcControl.Reception.Witness.Sender

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open alloc.vec (Vec)

def input : Input :=
  ⟨⟨1#u64, .Host, 1#u32⟩, ⟨487512#u64, 0#u16, 7#u64, 181#u64⟩, 1#u64, 2541#u64,
    false, 50000000#u64, 462#u64, none, ⟨[7#u64], by simp, by simp; scalar_tac⟩,
    [], Nat.zero_le _, false⟩

def flow : FlowDescriptor :=
  ⟨0#u64, 1#u64, 0#u64, 3#u8, 0#u8, false,
    Vec.from [1#u64, 7#u64, 4#u64] (by simp; scalar_tac),
    Vec.from [0#u64, 5#u64, 6#u64] (by simp; scalar_tac)⟩

private def controller : RustTime.dcqcn.DcqcnController :=
  ⟨⟨1000000000#u64, 10000000#u64, 1000000000#u64, 5000000#u64, 50000000#u64,
    36028797018963968#u64, 1000#u64, 4000#u64, 50000#u64, 1#u32, false⟩,
    9223372036854775808#u64, 1000000000#u64, 1000000000#u64, 0#u64, 0#u64,
    0#u64, 0#u32, false, false, false, false⟩

def sender : RoceGenerator :=
  ⟨⟨0#u64, 1000#u64, 1000#u64, 1000000#u64, 0#u128⟩, controller, 1#u64,
    41000#u64, 29000#u64, 0#u64, 0#u64, 0#u64, false, false, false, .Dcqcn⟩

def generator : FlowGeneratorState :=
  ⟨0#u64, 41#u64, 41000#u64, ⟨.Blocked, 473000#u64, 1#u64⟩,
    1195664969379118148#u64, ⟨29#u64, 12000#u64, 12000#u64⟩, .Roce sender⟩

def table : Host.Generators := ⟨Slice.from [generator] (by simp; scalar_tac)⟩
def stages : Slice (Option CollectiveStage) := Slice.new _
def positions : Sets PositionSet :=
  class3 BoundedSet.empty ⟨[0#usize], by simp, by simp; scalar_tac⟩
def parked (c : Nat) : List Nat := if c = 3 then [0] else []

private def recorded : ParkedAt :=
  let blocked := match generator.next_emission.status with | .Blocked => true | _ => false
  ⟨0, table.items.val.length, stages.val.length, generator.flow.val, 3, flow.priority.val,
    sender.pacing_timer_payload.val, sender.pacer.first_pacing_time_ns.val,
    sender.pacer.pacing_interval_ns.val, blocked, sender.pacer_armed, sender.window_parked,
    sender.variable_window, sender.next_psn.val, sender.snd_una.val, generator.bytes_emitted.val,
    sender.pacer.total_bytes.val, sender.controller.armed, sender.controller.increase_armed,
    sender.controller.decrease_pending⟩

def captured := input.capture [recorded]

def classes (id : FlowId) : Option U8 := (Model.flows [flow] id).map (·.priority)

private theorem resolved {id : FlowId} {p : U8} (hit : classes id = some p) :
    Model.flow.call [flow] id = ok (.Ok flow) ∧ flow.priority = p := by
  simp only [classes, Model.flows, List.find?_cons, List.find?_nil] at hit
  split at hit
  · rename_i same
    simpa [Model.flow, Model.reader, Model.flows, same] using hit
  · contradiction

theorem slot {i : Nat} {g : FlowGeneratorState} {r : RoceGenerator}
    (atPos : table.items.val[i]? = some g) (kind : g.kind = .Roce r) :
    i = 0 ∧ g = generator ∧ r = sender := by
  have bound := (List.getElem?_eq_some_iff.mp atPos).choose
  have zero : i = 0 := by simpa [table] using bound
  subst i
  have current : g = generator := by simpa [table] using atPos.symm
  subst g
  exact ⟨rfl, rfl, by simpa [generator] using kind.symm⟩

theorem held : Pfc.eligible input.mask 3 = false := by
  simp [Pfc.eligible, Input.mask, input]

theorem selected (c i : Nat) :
    Host.Selected table.items stages classes input.mask c i ↔ c = 3 ∧ i = 0 := by
  constructor
  · rintro ⟨g, r, p, atPos, kind, priority, rfl, _⟩
    have p3 : p = 3#u8 := (resolved priority).2.symm
    subst p
    exact ⟨rfl, (slot atPos kind).1⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨generator, sender, 3#u8, by simp [table], rfl, rfl, rfl, ?_⟩
    rw [Host.member_iff, held]
    exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

theorem image : Senders Model.flow [flow] input.frame.now table.items stages classes input.mask := by
  refine ⟨by simp [table], by simp [table]; scalar_tac, ?_, fun _ _ hit => ⟨flow, resolved hit⟩, ?_, ⟨?_⟩⟩
  · intro g mem
    have eq : g = generator := by simpa [table] using mem
    exact ⟨3#u8, by rw [eq]; rfl⟩
  · intro c i g r _ atPos kind
    obtain ⟨_, rfl, rfl⟩ := slot atPos kind
    refine ⟨by decide, by decide, by decide, ?_⟩
    exact fun h => False.elim ((by decide : ¬ DcqcnProof.due sender.controller < input.frame.now) h)
  · intro i g r p atPos kind priority
    obtain ⟨_, rfl, rfl⟩ := slot atPos kind
    have p3 : p = 3#u8 := (resolved priority).2.symm
    subst p
    exact ⟨by simp [generator]; decide, by simp [generator], fun _ _ _ _ _ => held⟩

theorem stored : Positions PositionSet.entries positions parked := by
  intro j h
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [positions, class3, PositionSet.entries, parked, BoundedSet.empty]

private def lookup : Host.PriorityRead Unit := Model.reader (fun _ => classes)

private def gate : Host.PauseRead (Sets OrderedSet) :=
  Model.reader fun sets c => sets.val[c.val]?.any (fun s => !s.values.isEmpty)

private abbrev Seen := List (Nat × Nat)
private def visit : Host.Visit Seen :=
  ⟨⟨fun _ _ => ok ()⟩, fun v (c, i) => ok ((), (c.val, i.val) :: v)⟩

private def put (v : Seen) (e : Nat × Nat) := e :: v
private def contains (v : Seen) (e : Nat × Nat) := e ∈ v

theorem check : Checked lookup gate visit () input.sets put [] contains table.items stages
    classes input.mask parked := by
  have view : Host.InventoryView lookup gate visit () input.sets classes input.mask put := by
    refine ⟨fun _ => rfl, ?_, ?_, fun _ _ _ _ => rfl⟩
    · intro id c hit
      rw [← (resolved hit).2]
      decide
    · intro c bound
      obtain ⟨s, get, val⟩ := input.state.mask c.val bound
      change (s.values.map (·.val)) = input.mask.getD c.val [] at val
      simp [gate, Model.reader, get, Pfc.eligible, ← val]
  have empty : ∀ x, ¬ contains [] x := by simp [contains]
  have insert : ∀ v x y, y.1 < 8 → y.2 < table.items.val.length →
      (contains (put v y) x ↔ x = y ∨ contains v x) := by simp [contains, put]
  have noHpcc : ∀ g ∈ table.items.val, ∀ h, g.kind ≠ .Hpcc h := by
    intro g hg h
    simp [table, generator] at hg
    subst hg
    simp [generator]
  refine ⟨view, noHpcc, empty, insert, ?_⟩
  intro out run e
  obtain ⟨ys, scan, same⟩ := Host.inventory_sets view table.items stages noHpcc [] contains empty insert
  rw [run] at scan
  simp only [Result.ok.injEq] at scan
  subst ys
  rcases e with ⟨c, i⟩
  rw [same, selected]
  by_cases cls : c = 3 <;> simp [parked, cls]

end PfcControl.Reception.Witness.Sender
