import Proof.Dispatch.HostAlarm
import Proof.Dispatch.HostSource
import Proof.Dispatch.Determinism
import Proof.Dispatch.PairTick

/-! # The events of a tick, from their wires

A tick posts its timers, and then the ready event of a packet that departs. `sent_rows`
gives the rows of both parts. The other lemmas read the kind, the payload and the target of
each row from the wires. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children

/-- Each row is the event that its wire says. -/
theorem rows_named {a : Raw} {s : Nat} {rows : List Recorded} {ops : List scalar.ChildEmission}
    (wires : rows.map Recorded.wire = emits a s ops) :
    rows.map (fun r => (r.event.target, r.event.kind, r.event.payload)) = ops.map (fun o => (o.target, o.kind, o.payload)) := by
  apply List.ext_getElem?
  intro i
  have at' := congrArg (·[i]?) wires
  simp only [emits, List.getElem?_map, List.getElem?_mapIdx] at at' ⊢
  cases r : rows[i]? <;> cases o : ops[i]? <;> simp only [r, o, Option.map_none, Option.map_some, reduceCtorEq] at at' ⊢
  have at' := Option.some.inj at'
  simp only [Recorded.wire, EventProof.wire, Event.mk.injEq] at at'
  obtain ⟨_, target, kind', payload, _⟩ := at'
  rw [UScalar.eq_of_val_eq target, kind_injective kind', UScalar.eq_of_val_eq payload]

/-- One row for one event. -/
theorem row_of {rows : List Recorded} {ops : List scalar.ChildEmission}
    (named : rows.map (fun r => (r.event.target, r.event.kind, r.event.payload)) = ops.map (fun o => (o.target, o.kind, o.payload)))
    {r : Recorded} (mem : r ∈ rows) :
    ∃ o ∈ ops, r.event.target = o.target ∧ r.event.kind = o.kind ∧ r.event.payload = o.payload := by
  have := List.mem_map_of_mem (f := fun r : Recorded => (r.event.target, r.event.kind, r.event.payload)) mem
  rw [named] at this
  obtain ⟨o, inside, eq⟩ := List.mem_map.mp this
  simp only [Prod.mk.injEq] at eq
  exact ⟨o, inside, eq.1.symm, eq.2.1.symm, eq.2.2.symm⟩

/-- An element with a value that occurs at most once is the only one. -/
theorem only_one {α β : Type} [BEq β] [LawfulBEq β] {f : α → β} {v : β} : ∀ {l : List α}, (l.map f).count v ≤ 1 →
    ∀ {x y}, x ∈ l → y ∈ l → f x = v → f y = v → x = y
  | [], _, _, _, mem, _, _, _ => nomatch mem
  | c :: l, once, x, y, hx, hy, fx, fy => by
    rw [List.map_cons, List.count_cons] at once
    have none' : f c = v → ∀ z ∈ l, f z ≠ v := by
      intro here z mem eq
      have : 0 < (l.map f).count v := List.count_pos_iff.mpr (List.mem_map.mpr ⟨z, mem, eq⟩)
      simp only [here, BEq.rfl, ite_true] at once
      omega
    rcases List.mem_cons.mp hx with rfl | mx <;> rcases List.mem_cons.mp hy with rfl | my
    · rfl
    · exact absurd fy (none' fx y my)
    · exact absurd fx (none' fy x mx)
    · exact only_one (l := l) (by omega) mx my fx fy

/-- The timers of a tick, as events of its host. -/
def timerOps (a : Raw) (tick deadline : Option U64) : List scalar.ChildEmission :=
  (Alarm.timers tick deadline).map fun op => { target := a.target, kind := op.1, payload := a.payload, time_ns := op.2 }

/-- The ready event of the packet that departs, if the transmitter was idle. -/
def readyOps (a : Raw) (idle : Bool) (data : Option image.PacketDescriptor) : List scalar.ChildEmission :=
  if idle then (data.map (ready a.target a)).toList else []

/-- A wake of a tick is due now. -/
theorem readyOps_due {a : Raw} {idle : Bool} {data : Option image.PacketDescriptor} : ∀ o ∈ readyOps a idle data, o.time_ns = a.key.time_ns := by
  intro o mem
  unfold readyOps at mem
  split at mem
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem); rfl
  · cases mem

theorem ready_list (a : Raw) (b : Bool) (d : image.PacketDescriptor) :
    (if true && b then some (ready a.target a d) else none).toList = readyOps a b (some d) := by
  cases b <;> rfl

theorem timer_wires (a : Raw) (seq : Nat) (tick deadline : Option U64) :
    Alarm.sends a seq (Alarm.timers tick deadline) = emits a seq (timerOps a tick deadline) := by
  unfold Alarm.sends emits timerOps
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
  rfl

/-- **The rows of a tick of a queue pair**: its timers, then the ready event. -/
theorem sent_rows {look : Look} {a : Raw} {step : scalar.host.pair.Tick} {port after : scalar.HostPort}
    {before out : Children} (went : PairTick.Sent look a step port after before out) :
    ∃ rows last, Batch a port.next_origin_seq before rows last out ∧
      rows.map Recorded.wire = emits a port.next_origin_seq.val
        (timerOps a step.tick_ns step.timer_ns ++ readyOps a (SourceTick.idle port) step.data) ∧
      after.next_origin_seq.val = port.next_origin_seq.val +
        (timerOps a step.tick_ns step.timer_ns ++ readyOps a (SourceTick.idle port) step.data).length ∧
      ∀ r ∈ rows, r.marked = false := by
  obtain ⟨cursor, mid, timers, rest⟩ := went
  obtain ⟨rows, posts⟩ := timed timers
  have wires := posts.wires.trans (timer_wires ..)
  have count : cursor.val = port.next_origin_seq.val + (timerOps a step.tick_ns step.timer_ns).length := by
    have := (batch_result posts.batch).2.1
    have same := congrArg List.length wires
    simp only [List.length_map, emits, List.length_mapIdx] at same
    omega
  cases data : step.data with
  | none =>
    rw [data] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨rows, _, posts.batch, by simpa [readyOps] using wires, by simpa [readyOps] using count, posts.plain⟩
  | some d =>
    rw [data] at rest
    obtain ⟨m, s, first, second⟩ := rest.events
    obtain ⟨rfl, rfl⟩ := first
    obtain ⟨rows', batch', wires', _, count', all⟩ := offered second
    have same : (if true && SourceTick.idle { port with next_origin_seq := m } then some (ready a.target a d) else none).toList =
        readyOps a (SourceTick.idle port) (some d) := ready_list ..
    rw [same] at wires' count'
    refine ⟨rows ++ rows', _, batch_append posts.batch batch', ?_, ?_, fun r mem => ?_⟩
    · rw [List.map_append, wires, wires', emits_append, count]
    · rw [List.length_append, count', count, Nat.add_assoc]
    · rcases List.mem_append.mp mem with mem | mem
      · exact posts.plain r mem
      · obtain ⟨_, _, _, _, _, plain⟩ := all r mem
        exact plain

end DispatchProof.HostArm
