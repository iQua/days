import Proof.Dispatch.OnSpec.PortAdmission
import Proof.Dispatch.OnSpec.Neighbours

/-! # A packet joins one of several queues

The place in the LP list adds the sizes of the preceding queues.
The place in the selected queue, its class, its marking decision and
its byte charge are the ones specified by the local admission rule. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive

/-- A frame addresses its controlled link. Other arrivals use the
    output selected by the routing decision. -/
noncomputable def receiver {H M A Y : Type} (r : Setting H M A Y) (a : Raw) (input : RoleState Rows .switch) : Nat :=
  landingIndex input.privateState.rest.queues (r.values.slot a) (r.values.content a.payload.val a.target.val)

/-- Read the control rule or the admission rule at the same port that
    is installed below. The control decision can inspect the whole row. -/
structure AtGate {H M A Y : Type} (r : Setting H M A Y) (a : Raw) (mark : Bool)
    (input : RoleState Rows .switch) (res : TransitionResult Rows .switch)
    (ps : List PortRow) (j : Nat) (p : PortRow) (b : Landing Kept) : Prop where
  port : Port a.key.time_ns.val (localView input ps j p)
  policy : ∀ q, (input.privateState.rest.focus j).queues = [q] → QueueRole.Admitted q.drop_mark
  step : ∃ seq, gateAt j input.privateState.rest.queues (HostArm.pathsOf r.values.chosen) r.values.content
    (input.privateState.rest.focus j) p (waitingAt ps j p input.privateState.waiting) a seq = some b ∧
    res.children = b.rows.map Recorded.wire ∧ res.nextState.privateState.cursor = seq.val + b.rows.length
  plain : headerOf (r.values.content a.payload.val a.target.val) = none →
    SwitchReady.paused (input.privateState.rest.focus j) = false →
    Entry j r.values.content a mark (localView input ps j p) b

/-- The local result is observable at the named slot, including a drop,
    the new private state and the bit transmitted with a retained packet. -/
def PortReceives {H M A Y : Type} (r : Setting H M A Y) (a : Raw) (mark : Bool) (input : RoleState Rows .switch)
    (res : TransitionResult Rows .switch) (ps : List PortRow) (j : Nat) : Prop :=
  ∃ p b, ps[j]? = some p ∧ AtGate r a mark input res ps j p b ∧
    (∀ i, b.place = some i → i ≤ p.queue.length) ∧
    res.nextState.privateState.layout = some (ps.set j (b.enqueue a p)) ∧
    res.nextState.privateState.rest = input.privateState.rest.install j
      (b.bring a.payload.val (r.values.carried a.payload.val a.target.val)).rest ∧
    res.nextState.privateState.waiting = (match b.place with
      | none => input.privateState.waiting
      | some i => input.privateState.waiting.insertIdx (PortRow.offset ps j + i) b.seen) ∧
    (a.payload.val ∈ res.nextState.marked ↔ b.place.isSome ∧ (mark = true ∨ b.mark = true))

variable {H M A Y : Type} {r : Setting H M A Y} {ps : List PortRow} {j id slot : Nat} {p : PortRow}
    {b l : Landing Kept} {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .switch}
    {res : TransitionResult Rows .switch} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {h : model.TransitionHandler} {priv : Private Kept} {q busy marks : List Nat}

theorem local_install (found : ps[j]? = some p) (port : l.port = j) (wake : l.wake = b.wake)
    (place : l.place = b.place.map (PortRow.offset ps j + ·)) :
    l.install a ps = ps.set j (b.enqueue a p) := by
  simp only [Landing.install, port, PortRow.modify_at found, wake, place, Landing.enqueue, Landing.queue, PortRow.offset]
  cases b.place <;> simp

theorem local_place (found : ps[j]? = some p) (absent : a.payload.val ∉ PortRow.waiting ps)
    (joined : b.place.isSome → a.payload.val ∈ PortRow.waiting (ps.set j (b.enqueue a p))) :
    ∀ i, b.place = some i → i ≤ p.queue.length := by
  intro i place
  by_contra exceeds
  have joins := joined (by simp [place])
  obtain ⟨left, right, _, split, written⟩ := PortRow.focus found
  rw [written] at joins
  rw [split] at absent
  simp only [PortRow.waiting_eq, List.flatMap_append, List.flatMap_cons, Landing.enqueue, Landing.queue,
    place, List.insertIdx_of_length_lt (Nat.lt_of_not_le exceeds)] at joins
  exact absent (by simpa only [PortRow.waiting_eq, List.flatMap_append, List.flatMap_cons] using joins)

theorem arrival_beside (ports : LocalPorts r a.key.time_ns.val input ps)
    (call : Lands.Call r.image (landingsAt (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried r.values.slot)
      h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res priv q busy marks l)
    (at' : l.port = j) (edited : ∃ part, l.rest = priv.rest.install j part) :
    Neighbours input res.nextState ps j := by
  obtain ⟨part, edited⟩ := edited
  obtain rfl := call.read
  have layout : priv.layout = some ps := ports.layout
  have queue : q = PortRow.waiting ps := (ports.aligned ps layout).1
  have services : busy = PortRow.committed ps := ports.service
  rw [call.result]
  subst j
  refine neighbours_of (f := fun p => { p with wake := l.wake, queue := match l.place with
      | none => p.queue
      | some i => p.queue.insertIdx (i - PortRow.offset ps l.port) a.payload.val }) ?_ ?_ ?_
  · change priv.layout.map (l.install a) = _
    rw [layout]; rfl
  · intro k ne
    simp only [landed, edited]
    exact Kept.focus_other _ _ ne
  · intro k _ x at' u has
    have copy : u ∈ q ++ busy := by
      rw [queue, services, List.mem_append]
      exact (List.mem_append.mp has).imp (waiting_mem at') (serving_mem at')
    have off : u ≠ a.payload.val := fun eq => call.absent (eq ▸ copy)
    refine ⟨?_, fun seen => ⟨?_, Iff.rfl⟩⟩
    · change u ∈ l.marks a mark q busy marks ↔ u ∈ marks
      erw [Lands.Call.mem_marks (R := Role HostArm.Kept) (n := ⟨id, .switch, slot⟩), call.mem, Landing.bit_iff]
      simp only [off, and_false, false_and, or_false, false_or, ← or_and_right, ← List.mem_append, copy, true_and]
    · change (u, seen) ∈ (l.queue a q).zip (l.waiting priv.waiting) ↔ (u, seen) ∈ q.zip priv.waiting
      unfold Landing.queue Landing.waiting
      cases l.place
      · rfl
      · exact zip_insert _ _ _ _ off _

theorem spread_fields {r : Row Kept} {x : SideRecords} (many : r.ports.length ≠ 1)
    (set : (b.bring a.payload.val x).spread r j = l) :
    l.port = j ∧ l.wake = b.wake ∧ l.place = b.place.map (PortRow.offset r.ports j + ·) ∧
    l.rest = r.rest.install j (b.bring a.payload.val x).rest ∧ l.mark = b.mark ∧ l.seen = b.seen := by
  have layout := Row.layout_some (r := r) (fun one => many ((Row.layout_length r).mp one))
  subst l
  cases place : b.place <;> simp [Landing.bring, Landing.spread, putPort, layout, place]

theorem receives (ports : LocalPorts r a.key.time_ns.val input ps) (after : Aligned res.nextState)
    (call : Lands r.image (landingsAt (HostArm.pathsOf r.values.chosen) r.values.content r.values.carried r.values.slot)
      h (⟨id, .switch, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    a.kind = .RemoteArrival ∧ PortReceives r a mark input res ps (receiver r a input) ∧
    Neighbours input res.nextState ps (receiver r a input) := by
  obtain ⟨priv, q, busy, marks, l, call⟩ := call
  obtain rfl := call.read
  have layout : priv.layout = some ps := ports.layout
  have does := call.does
  change landingsAt _ _ _ _ .switch _ a seq = some l at does
  simp only [landingsAt, layout] at does
  obtain ⟨p, found, does⟩ := Option.bind_eq_some_iff.mp does
  obtain ⟨b, join, set⟩ := Option.map_eq_some_iff.mp does
  let j := landingIndex priv.rest.queues (r.values.slot a) (r.values.content a.payload.val a.target.val)
  change ps[j]? = some p at found
  obtain ⟨port, _, policy⟩ := ports.localPort j p found
  have entry : AtGate r a mark ⟨priv, q, busy, marks⟩ res ps j p b := by
    refine ⟨port, policy, ⟨seq, join, ?_⟩, fun no off => ?_⟩
    · rw [call.result, ← set]
      cases pos : b.place <;> simp only [landed, Landing.spread, Landing.bring, pos, and_self]
    · change SwitchReady.paused (priv.rest.focus j) = false at off
      change gateAt j priv.rest.queues _ _ (priv.rest.focus j) p _ a seq = some b at join
      simp only [gateAt, no, queueingAt, off, Bool.false_eq_true, ite_false] at join
      exact entry_at (j := j) (content := r.values.content) (a := a) (wake := p.wake)
        (idle := p.busy.isNone) mark port policy join
  obtain ⟨queue, many, _⟩ := ports.aligned ps layout
  change q = PortRow.waiting ps at queue
  obtain ⟨at', wake, place, edit, bit, seen⟩ := spread_fields
    (r := ⟨ps, priv.departed, priv.cursor, priv.rest⟩) (j := j) (b := b)
    (x := r.values.carried a.payload.val a.target.val) (a := a) many set
  change l.place = b.place.map (PortRow.offset ps j + ·) at place
  have updated := local_install (a := a) found at' wake place
  have rest : l.rest = priv.rest.install j (b.bring a.payload.val (r.values.carried a.payload.val a.target.val)).rest := edit
  refine ⟨call.remote, ⟨p, b, found, entry, ?_⟩, arrival_beside ports call at' ⟨_, rest⟩⟩
  rw [call.result] at after ⊢
  have next : (priv.layout.map (l.install a)) = some (ps.set j (b.enqueue a p)) := by rw [layout]; exact congrArg some updated
  have pos : l.place.isSome = b.place.isSome := by rw [place]; simp
  have absent : a.payload.val ∉ q := fun mem => call.absent (List.mem_append_left _ mem)
  refine ⟨local_place found (a := a) (queue ▸ absent) ?_, next, rest, ?_, ?_⟩
  · intro retained
    have order : l.queue a q = PortRow.waiting (ps.set j (b.enqueue a p)) := (after _ next).1
    rw [← order]
    exact call.mem.mpr (.inl ⟨pos.trans retained, rfl⟩)
  · change l.waiting priv.waiting = _
    simp only [Landing.waiting, place, seen]
    cases b.place <;> rfl
  · have free : a.payload.val ∉ marks := fun mem => call.absent (call.valid.2 _ mem).1
    change a.payload.val ∈ l.marks a mark q busy marks ↔ _
    erw [Lands.Call.mem_marks (R := Role HostArm.Kept) (n := ⟨id, .switch, slot⟩), call.mem, Landing.bit_iff]
    simp only [pos, bit, absent, free, and_true, true_and, false_or, and_false, or_false]

end DispatchProof.OnSpec
