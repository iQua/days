import Proof.Round.Whole
import Proof.Round.Shipping
import Proof.Dispatch.Residents

/-! # The serial run is settled between two calls

The run of the serial engine carries one invariant ([InRun.lean](../Dispatch/InRun.lean) and the files that it imports). `settled` reads `Settled` from it, at
each point of the run. `left` are the packets that go nowhere since the start (`Spare`). -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets)
open Model (family decode Row)
open scoped HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {g : State} {s : MachineState Rows}

/-- The packets that go nowhere. -/
abbrev Left (r : Setting HeapT M A Y) : Nat → Prop := Spare r.image r.facts r.x₀

/-- **The model has the queue and the service of each LP.** -/
theorem rowed (sync : Synced r.image r.shape g s) {n : Node} (mem : descriptor n ∈ r.image.nodes) :
    lines g n = (s.localState (descriptor n)).serviceQueue ∧
      ∀ q, serves g n q = if q ∈ (s.localState (descriptor n)).committedService then 1 else 0 := by
  have at' := sync.arena _ mem
  have once := (List.nodup_append.mp (sync.valid.2.2.2.2.1.copies _ mem)).2.1
  obtain ⟨id, k, slot⟩ := n
  have home' : (home ⟨id, k, slot⟩).val = slot.val := StoreProof.cast_u32 slot
  cases k with
  | Host =>
    change ((HostArm.hosts r.values.sent g).map _)[slot.val]? = _ at at'
    obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
    unfold HostArm.hosts at row
    rw [List.getElem?_mapIdx] at row
    obtain ⟨h, there, rfl⟩ := Option.map_eq_some_iff.mp row
    rw [← eq]
    refine ⟨by simp only [lines, home', there]; rfl, fun q => ?_⟩
    simp only [serves, home', there, Option.elim_some]
    change _ = if q ∈ (h.in_service.map (·.val)).toList then 1 else 0
    simp only [Option.mem_toList]
  | Switch =>
    change (((hostStorage r.values.sent).rows g .switch).map _)[slot.val]? = _ at at'
    obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
    have row : (g.switch_states.val.mapIdx (SwitchArm.row r.values.sent g.switch_queue_bytes g.switch_pfc_orders g.image))[slot.val]? = some R := row
    rw [List.getElem?_mapIdx] at row
    obtain ⟨w, there, rfl⟩ := Option.map_eq_some_iff.mp row
    rw [← eq] at once ⊢
    refine ⟨?_, fun q => ?_⟩
    · simp only [lines, home', LocalProof.vec, there, Option.elim_some, decode, Row.queue, Model.PortRow.waiting_eq,
        SwitchArm.row, List.flatMap_map, Function.comp_def, SwitchArm.portRow]
    · rw [show serves g ⟨id, .Switch, slot⟩ q = ((w.queues.val.filterMap (·.in_service)).map (·.val)).count q by
        simp only [serves, home', LocalProof.vec, there, Option.elim_some, busy_count]]
      let r' := SwitchArm.row r.values.sent g.switch_queue_bytes g.switch_pfc_orders g.image slot.val w
      have list : r'.committed = (w.queues.val.filterMap (·.in_service)).map (·.val) := by
        rw [Row.committed_eq]
        simp only [r', SwitchArm.row, Model.PortRow.committed, List.filterMap_map, List.map_filterMap, Function.comp_def, SwitchArm.portRow]
      rw [← list]
      change _ = if q ∈ r'.committed then 1 else 0
      split
      · exact List.count_eq_one_of_mem once (by assumption)
      · exact List.count_eq_zero_of_not_mem (by assumption)

/-! ## The nodes, the packets and the pending events -/

variable {t : Tables r.d r.image} {SWIFT : Bool} (E : Shipped r t SWIFT) (sync : Synced r.image r.shape g s)

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp

/-- The invariant that the run keeps. -/
theorem during_of (sync : Synced r.image r.shape g s) : r.During g s := sync.valid.2.2.2.2.2.2.2.2.2

section
include E sync

theorem Shipped.declared {n : Node} (mem : n ∈ g.image.nodes.val) : descriptor n ∈ r.image.nodes := by
  rw [← E.machine.nodes, E.nodes]
  rw [(still_of sync).image] at mem
  rw [deref_val]
  exact List.mem_map_of_mem mem

theorem Shipped.named {m : NodeDescriptor} (mem : m ∈ r.image.nodes) : ∃ n ∈ g.image.nodes.val, descriptor n = m := by
  rw [← E.machine.nodes, E.nodes, deref_val] at mem
  rw [(still_of sync).image]
  obtain ⟨n, inside, eq⟩ := List.mem_map.mp mem
  exact ⟨n, inside, eq⟩

/-- An event brings a packet if it is an arrival, or a timer with a packet for later. -/
theorem Shipped.brings {e : Event} (pending : e ∈ s.pending) : Brings (Left r) e ↔ Arrives e ∨ Books r.image e := by
  have during := during_of sync
  constructor
  · rintro (arrives | first | ⟨timer, stays⟩)
    · exact .inl (.inl arrives)
    · exact .inl (.inr first)
    · rcases (during.begins e pending).timer timer with token | later
      · exact absurd (E.tokens _ token).1 stays
      · exact .inr ⟨timer, later⟩
  · rintro ((arrives | first) | books)
    · exact .inl arrives
    · exact .inr (.inl first)
    · exact .inr (.inr ⟨books.1, fun left => (during.rests.idle _ left).2.2.2.1 e pending (.inr books) rfl⟩)

end

theorem live_iff {q : Nat} : SwitchArm.content g q ≠ none ↔ ∃ x, packets g q = some x ∧ x.resident.terminal = false := by
  unfold SwitchArm.content
  cases packets g q with
  | none => simp
  | some x => cases h : x.resident.terminal <;> simp [h]

/-- An LP is not ahead of itself. -/
theorem not_after {course : Course} {p a : Nat} : ¬After course p a a := fun ⟨_, _, less⟩ => Nat.lt_irrefl _ less

/-! ## The transmissions -/

theorem countP_slots {α : Type} (p : α → Bool) : ∀ rows : List α, rows.countP p = (List.range rows.length).countP fun i => (rows[i]?).any p
  | [] => rfl
  | a :: rows => by
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons, List.countP_map, countP_slots p rows]
    rfl

/-- Each row has one node, so the rows with a property are as many as their nodes. -/
theorem countP_nodes {α : Type} {nodes : List NodeDescriptor} {k : NodeKind} {rows : List α} (p : α → Bool) (once : nodes.Nodup)
    (low : ∀ m ∈ nodes, m.kind = k → m.stateSlot < rows.length) (all : ∀ i < rows.length, ∃ m ∈ nodes, m.kind = k ∧ m.stateSlot = i)
    (one : ∀ m ∈ nodes, ∀ m' ∈ nodes, m.kind = k → m'.kind = k → m.stateSlot = m'.stateSlot → m = m') :
    rows.countP p = (nodes.filter (·.kind = k)).countP fun m => (rows[m.stateSlot]?).any p := by
  have perm : ((nodes.filter (·.kind = k)).map (·.stateSlot)).Perm (List.range rows.length) := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.map_on (fun a ha b hb eq => ?_) (once.filter _)) List.nodup_range).mpr fun i => ?_
    · simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      exact one a ha.1 b hb.1 ha.2 hb.2 eq
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨m, ⟨mem, kind⟩, rfl⟩; exact low m mem kind
      · intro less; obtain ⟨m, mem, kind, eq⟩ := all i less; exact ⟨m, ⟨mem, kind⟩, eq⟩
  rw [countP_slots, ← perm.countP_eq, List.countP_map]
  rfl

theorem countP_kinds (p : NodeDescriptor → Bool) (nodes : List NodeDescriptor) :
    nodes.countP p = (nodes.filter (·.kind = .host)).countP p + (nodes.filter (·.kind = .switch)).countP p := by
  induction nodes with
  | nil => rfl
  | cons m nodes ih =>
    rw [List.countP_cons, ih]
    cases h : m.kind <;> simp [h, List.countP_cons] <;> omega

theorem sum_countP {α : Type} (p : α → Bool) (l : List α) : (l.map fun a => if p a then 1 else 0).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.countP_cons, Nat.add_comm]

open private count_ports from Proof.Dispatch.CutStore in
include E sync in
/-- **The LPs together transmit a packet as often as the rows say.** -/
theorem Shipped.serving (q : Nat) : (g.image.nodes.val.map fun n => serves g n q).sum = SwitchArm.serving (hostStorage r.values.sent) g q := by
  have owned := E.machine.owned
  have during := during_of sync
  have size : ∀ k, ((hostStorage r.values.sent).rows g k).length = (r.image.stateArena k).length := fun k => by
    rw [E.shared.accepted.arenas]
    cases k with
    | host => exact List.length_mapIdx.trans during.still.lengths.1
    | switch => exact List.length_mapIdx.trans during.still.lengths.2
  have ids : r.image.nodes.Nodup := List.Nodup.of_map _ E.machine.ids
  have low : ∀ k, ∀ m ∈ r.image.nodes, m.kind = k → m.stateSlot < ((hostStorage r.values.sent).rows g k).length := fun k m mem is => by
    subst is; exact sync.valid.2.1 m mem
  have all : ∀ k, ∀ i < ((hostStorage r.values.sent).rows g k).length, ∃ m ∈ r.image.nodes, m.kind = k ∧ m.stateSlot = i := fun k i less => by
    obtain ⟨m, mem, kind, slot, _⟩ := (owned.2 k i).mp (size k ▸ less); exact ⟨m, mem, kind, slot⟩
  have one : ∀ k, ∀ m ∈ r.image.nodes, ∀ m' ∈ r.image.nodes, m.kind = k → m'.kind = k → m.stateSlot = m'.stateSlot → m = m' :=
    fun k m mem m' mem' kind kind' eq => by
      obtain ⟨u, _, _, _, sole⟩ := (owned.2 k m'.stateSlot).mp (size k ▸ low k m' mem' kind')
      exact (sole m mem kind eq).trans (sole m' mem' kind' rfl).symm
  have served : ∀ m ∈ r.image.nodes, ∀ k, m.kind = k → decide (q ∈ (s.localState m).committedService) =
      (((hostStorage r.values.sent).rows g k)[m.stateSlot]?).any fun R => decide (q ∈ R.committed) := fun m mem k is => by
    subst is
    have at' := sync.arena m mem
    obtain ⟨R, row, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
    rw [← eq, row]
    by_cases h : q ∈ R.committed <;> simp [decode, h]
  have copies (k : NodeKind) (R : Row (SwitchArm.Role HostArm.Kept k))
      (inside : R ∈ (hostStorage r.values.sent).rows g k) : R.committed.Nodup := by
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨m, mem, rfl, rfl⟩ := all k i (List.getElem?_eq_some_iff.mp at').1
    have state := sync.arena m mem
    obtain ⟨N, there, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ state)
    obtain rfl : N = R := Option.some.inj (there.symm.trans at')
    have nodup := sync.valid.2.2.2.2.1.copies _ mem
    rw [← eq] at nodup
    exact (List.nodup_append.mp nodup).2.1
  unfold SwitchArm.serving
  rw [count_ports q (copies .host), count_ports q (copies .switch)]
  rw [countP_nodes _ ids (low .host) (all .host) (one .host), countP_nodes _ ids (low .switch) (all .switch) (one .switch)]
  have both : ∀ k, (r.image.nodes.filter (·.kind = k)).countP (fun m => (((hostStorage r.values.sent).rows g k)[m.stateSlot]?).any fun R => decide (q ∈ R.committed)) =
      (r.image.nodes.filter (·.kind = k)).countP fun m => decide (q ∈ (s.localState m).committedService) := fun k =>
    List.countP_congr fun m mem => by
      obtain ⟨mem, kind⟩ := List.mem_filter.mp mem
      rw [served m mem k (of_decide_eq_true kind)]
  rw [both, both, ← countP_kinds, ← sum_countP, ← E.machine.nodes, E.nodes, deref_val, List.map_map, (still_of sync).image]
  refine congrArg List.sum (List.map_congr_left fun n mem => ?_)
  rw [(rowed sync (E.declared sync ((still_of sync).image ▸ mem))).2 q]
  simp

/-! ## Between two calls -/

include E sync in
/-- **The serial run is settled at each of its points.** -/
theorem Shipped.settled (wf : MachineWellFormed r.image s) : Settled (Left r) g s.pending := by
  have during := during_of sync
  have course := sync.valid.2.2.2.2.2.1
  have sound := sync.valid.2.2.2.2.1
  have rests := during.rests
  have booked := during.booked
  have line : ∀ {i q}, At (Left r) g s.pending q (.line i) → ∃ m ∈ r.image.nodes, m.id = i ∧ q ∈ (s.localState m).serviceQueue := by
    rintro i q ⟨n, mem, rfl, inside⟩
    exact ⟨_, E.declared sync mem, rfl, (rowed sync (E.declared sync mem)).1 ▸ inside⟩
  have way : ∀ {e : Event} {q}, At (Left r) g s.pending q (.way e) → e ∈ s.pending ∧ (Arrives e ∨ Books r.image e) ∧ e.payload = q :=
    fun ⟨mem, brings, eq⟩ => ⟨mem, (E.brings sync mem).mp brings, eq⟩
  have flies : ∀ {i} {e : Event} {q}, At (Left r) g s.pending q (.line i) → ¬At (Left r) g s.pending q (.way e) := fun {i e q} a b => by
    obtain ⟨m, mem, _, inside⟩ := line a
    obtain ⟨pending, arrives | books, rfl⟩ := way b
    · exact (course.queued m mem _ inside).2 e pending arrives rfl
    · exact (booked.unused e pending books).1 m mem (List.mem_append_left _ inside)
  have idles : ∀ {i q}, At (Left r) g s.pending q (.line i) → ¬Left r q := fun a no => by
    obtain ⟨m, mem, _, inside⟩ := line a
    exact (rests.idle _ no).2.2.1 m mem inside
  have quiet : ∀ {e : Event} {q}, At (Left r) g s.pending q (.way e) → ¬Left r q := fun {e q} a no => by
    obtain ⟨pending, brings, eq⟩ := way a
    exact (rests.idle _ no).2.2.2.1 _ pending brings eq
  refine { order := wf.1, known := fun e mem => ?_, clean := sync.valid.1, every := fun q x there alive => ?_, one := fun q a b ha hb => ?_,
           stored := fun q a ha => ?_, counted := fun q x there => ?_, rests := fun n mem q inside => ?_, quiet := fun e mem kind n member away => ?_,
           single := fun q cut => ?_ }
  · obtain ⟨_, m, mem, eq, _⟩ := wf.2.2.2.1 e mem
    obtain ⟨n, inside, rfl⟩ := E.named sync mem
    exact ⟨n, inside, eq.symm⟩
  · rcases rests.ends q (live_iff.mpr ⟨x, there, alive⟩) with ⟨m, mem, inside⟩ | ⟨b, pending, brings, eq⟩ | left
    · obtain ⟨n, member, rfl⟩ := E.named sync mem
      exact ⟨.line n.id.val, n, member, rfl, (rowed sync mem).1 ▸ inside⟩
    · exact ⟨.way b, pending, (E.brings sync pending).mpr brings, eq⟩
    · exact ⟨.left, left⟩
  · cases a with
    | line i =>
      cases b with
      | line j =>
        obtain ⟨m, mem, rfl, inside⟩ := line ha
        obtain ⟨m', mem', rfl, inside'⟩ := line hb
        by_cases eq : m = m'
        · rw [eq]
        have one := (course.queued m mem q inside).1 m' mem' (Ne.symm eq) (List.mem_append_left _ inside')
        have two := (course.queued m' mem' q inside').1 m mem eq (List.mem_append_left _ inside)
        exact absurd one.2.2 (Nat.lt_asymm two.2.2)
      | way e => exact absurd hb (flies ha)
      | left => exact absurd hb (idles ha)
    | way e =>
      cases b with
      | line j => exact absurd ha (flies hb)
      | way e' =>
        obtain ⟨mem, brings, rfl⟩ := way ha
        obtain ⟨mem', brings', eq⟩ := way hb
        refine congrArg Place.way ?_
        rcases brings with arrives | books <;> rcases brings' with arrives' | books'
        · exact course.single e mem e' mem' arrives arrives' eq.symm
        · exact absurd eq.symm ((booked.unused e' mem' books').2 e mem arrives)
        · exact absurd eq ((booked.unused e mem books).2 e' mem' arrives')
        · exact booked.single e mem e' mem' books books' eq.symm
      | left => exact absurd hb (quiet ha)
    | left =>
      cases b with
      | line j => exact absurd ha (idles hb)
      | way e => exact absurd ha (quiet hb)
      | left => rfl
  · refine live_iff.mp ?_
    cases a with
    | line i => obtain ⟨m, mem, _, inside⟩ := line ha; exact rests.waits m mem q inside
    | way e =>
      obtain ⟨mem, arrives | books, rfl⟩ := way ha
      · obtain ⟨c, is, _⟩ := during.comes e mem arrives; exact fun no => nomatch is.symm.trans no
      · obtain ⟨c, is, _⟩ := during.carries e mem books; exact fun no => nomatch is.symm.trans no
    | left => rw [show SwitchArm.content g q = SwitchArm.content r.x₀ q from (rests.idle q ha).1]; exact ha.1
  · rw [E.serving sync]; exact (sync.valid.2.2.1.counted q x there).symm
  · have here := rowed sync (E.declared sync mem)
    rw [here.2, ite_eq_right]
    rw [here.1] at inside
    exact fun busy => (List.nodup_append.mp (sound.copies _ (E.declared sync mem))).2.2 q inside q busy rfl
  · have declared := E.declared sync member
    rw [(rowed sync declared).2, ite_eq_right]
    intro busy
    have held : e.payload ∈ (s.localState (descriptor n)).wireCopies := List.mem_append_right _ busy
    rcases kind with kind | kind | kind
    · have after := (course.flying e mem (.inl kind)).2 _ declared held
      rcases away with same | other
      · rw [show (descriptor n).id = e.target from same] at after; exact not_after after
      · exact other kind
    · have after := (course.flying e mem (.inr kind)).2 _ declared held
      obtain ⟨head, more⟩ := List.head?_eq_some_iff.mp ((during.begins e mem).source kind).2
      have := after.2.2
      rw [more, List.idxOf_cons_self] at this
      exact absurd this (Nat.not_lt_zero _)
    · rcases (during.begins e mem).timer kind with token | later
      · have := course.held _ declared _ held
        rw [(E.tokens _ token).2.1] at this; cases this
      · exact (booked.unused e mem ⟨kind, later⟩).1 _ declared held
  · cases there : packets g q with
    | none => exact absurd (HostArm.saved_absent there) cut
    | some x => exact (sync.valid.2.2.2.2.2.2.2.2.1.2.single q x there cut).1

end RoundProof
