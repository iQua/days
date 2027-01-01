import Proof.Dispatch.ArrivalSplice

/-! # Lifting a port's admission to the whole switch

The port can wake, change its queue, and consume a sequence number.
Other ports see just the common counters and cursor advance. -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open scoped HostArm

variable {image : SimulationImage (family (Role H))} {course : Course} {fits : SwitchArm.Facts → Prop}
    {bits : SentBits} {good : Kept → Prop} {x y : Rust} {m : NodeDescriptor} {a : Raw}
    {R N : Row Kept} {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {l : Landing Kept}
    {seq : U64} {blank out : Children} {i : Nat} {p : PortRow}

theorem wires_putPort {k : Kept}
    (same : HostArm.wiresOf k.queues = HostArm.wiresOf (atPort R i).queues) :
    HostArm.wiresOf (putPort R i k).queues = HostArm.wiresOf R.rest.queues := by
  by_cases one : R.layout = none
  · rw [atPort_one one] at same; rw [putPort_one one]; exact same
  simp only [atPort, putPort, Row.layout_some one, Kept.focus, Kept.install, HostArm.wiresOf] at same ⊢
  split
  · rename_i q eq
    rw [eq] at same
    cases found : R.rest.queues[i]? with
    | none => simp [found] at same
    | some old =>
      rw [found] at same
      have agree := List.singleton_inj.mp same
      obtain ⟨inside, entry⟩ := List.getElem?_eq_some_iff.mp found
      let f (q : RustTime.image.SwitchQueueState) := (q.egress_link, q.pfc.isSome, tuningOf q)
      have at' : (R.rest.queues.map f)[i]? = some (f q) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem inside, entry, Option.map_some]
        exact congrArg some agree.symm
      obtain ⟨within, hit⟩ := List.getElem?_eq_some_iff.mp at'
      rw [List.map_set]
      exact (congrArg _ hit.symm).trans (List.set_getElem_self within)
  · rfl

theorem ArrivalEffect.spread
    (h : ArrivalEffect image course fits bits x y m a R N e l seq blank out p.queue (atPort R i))
    (found : R.ports[i]? = some p) :
    ArrivalEffect image course fits bits x y m a R N e (l.spread R i) seq blank out R.queue R.rest := by
  have present : (l.spread R i).place.isSome = l.place.isSome := by simp [Landing.spread]
  refine { h with
    within := ?_, marking := ?_, cutting := ?_, waits := ?_, joins := ?_, ends := ?_, names := ?_,
    wires := wires_putPort h.wires, noted := ?_ }
  · intro j at'
    obtain ⟨k, has, rfl⟩ := Option.map_eq_some_iff.mp at'
    exact Nat.le_trans (Nat.add_le_add_left (h.within k has) _) (PortRow.length_before found)
  · rw [present]; exact h.marking
  · rw [present]; exact h.cutting
  · rw [present]; exact h.waits
  · rw [present]; exact h.joins
  · simp only [Landing.spread, Option.map_eq_none_iff]; exact h.ends
  · intro c mem woke
    refine (h.names c mem woke).imp_left ?_
    intro inside
    rw [← l.spread_queue a found h.within]
    rw [PortRow.waiting_eq]
    exact List.mem_flatMap.mpr ⟨l.enqueue a p,
      List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1), inside⟩
  · have eq : (l.spread R i).notes a e.descriptor = l.notes a e.descriptor := by
      simp only [Landing.notes, Landing.spread_ends]
      rfl
    rw [eq]; exact h.noted

/-- A local effect with its queued and visible projections. -/
structure TouchedAt (image : SimulationImage (family (Role H))) (course : Course) (fits : SwitchArm.Facts → Prop)
    (bits : SentBits) (good : Kept → Prop) (x y : Rust) (m : NodeDescriptor) (a : Raw)
    (R N : Row Kept) (i : Nat) (p : PortRow) (e : StoreSpec.Entry RustTime.image.PacketDescriptor)
    (l : Landing Kept) (seq : U64) (blank out : Children) : Prop extends
    ArrivalEffect image course fits bits x y m a R N e l seq blank out p.queue (atPort R i) where
  ports : N.ports = R.ports.set i (l.enqueue a p)
  departed : N.departed = R.departed
  cursor : N.cursor = seq.val + l.rows.length
  bounded : ∃ later : U64, N.cursor = later.val
  rest : N.rest = putPort R i l.rest
  picked : atPort N i = l.rest
  good : good l.rest
  clock : Clock l.rest (l.queue a p.queue ++ p.busy.toList)
    (l.waiting (seenIn x p.queue) ++ onWire x p.busy.toList)
  behind : ∀ wfq, wfqOf l.rest = some wfq → wfq.last_updated_ns.val ≤ a.key.time_ns.val
  lines : Lines l.rest N.cursor (l.waiting (seenIn x p.queue))

theorem TouchedAt.all (T : TouchedAt image course fits bits good x y m a R N i p e l seq blank out)
    (found : R.ports[i]? = some p)
    (before : PerPort good a.key.time_ns.val ((hostStorage bits).table x) R)
    (stable : ∀ k u v, good k → good { k with arrived := u, dropped := v }) :
    TouchedPorts image course fits bits good x y m a R N e (l.spread R i) seq blank out := by
  obtain ⟨service, marks⟩ := l.spread_wires found T.ports
  refine { T.toArrivalEffect.spread found with
    queue := by rw [Row.queue, T.ports]; exact l.spread_queue a found T.within
    services := service, marks := marks, layout := l.spread_install found T.ports
    wake := l.spread_wake found T.ports rfl rfl
    departed := T.departed, cursor := T.cursor, rest := T.rest
    ports := ?_ }
  intro t waiting serving j w here
  rw [service] at serving
  have busy (v : PortRow) (mem : v ∈ R.ports) :
      v.busy.toList.map t.serving = onWire x v.busy.toList := by
    apply List.map_congr_left
    intro id inB
    apply List.map_inj_left.mp serving
    rw [Row.committed_eq]
    exact PortRow.committed_iff.mpr ⟨_, mem, by simpa using inB⟩
  rw [Row.queue, T.ports] at waiting
  have views := l.spread_views a found T.within
    (fun id => ((packets x id).map resident).map Resident.seen) (fun id => (t id).map Resident.seen) waiting
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [T.ports] at here
  by_cases selected : i = j
  · subst j
    rw [List.getElem?_set_self inside] at here
    cases here
    rw [T.picked, waitingView, views.1]
    change InStep _ _ _ _ _ _ (p.busy.toList.map t.serving)
    rw [busy p (List.mem_of_getElem? found)]
    exact ⟨T.good, T.clock, T.behind, T.lines⟩
  rw [List.getElem?_set_ne selected] at here
  have prior := before j w here
  rw [putPort_other inside T.ports T.rest (List.getElem?_eq_some_iff.mp here).1 selected,
    waitingView, views.2 j selected w here, busy w (List.mem_of_getElem? here)]
  obtain ⟨later, cur⟩ := T.bounded
  have le : R.cursor ≤ later.val := by rw [← cur, T.cursor, T.start]; omega
  have lines := prior.lined.later le
  rw [cur]
  exact ⟨stable _ _ _ prior.configured,
    ⟨prior.clock.named, prior.clock.valid, prior.clock.tagged, prior.clock.counted⟩,
    prior.past, ⟨lines.classes, lines.order, lines.controls⟩⟩

/-- A singleton stores its entire port in the direct fields of the row. -/
theorem Facing.per_port {sprayOn : Bool} {other : Kept → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {slot : Nat}
    (F : Facing sprayOn x.image other fix x a slot R e) (one : R.layout = none) (configured : good R.rest) :
    PerPort good a.key.time_ns.val ((hostStorage fix.sent).table x) R := by
  obtain ⟨p, ps⟩ := R.singleton one
  obtain ⟨queue, busy, _, _, service, _⟩ := R.single ps
  intro i w at'
  rw [ps] at at'
  obtain rfl : w = p := List.mem_singleton.mp (List.mem_of_getElem? at')
  rw [atPort_one one]
  refine ⟨configured, ?_, F.behind, ?_⟩
  · have clock := F.clock
    rw [Row.wire, queue, busy, service] at clock
    exact clock
  · have lines := F.lines
    rw [queue] at lines
    exact lines

theorem TouchedAt.one (T : TouchedAt image course fits bits good x y m a R N i p e l seq blank out)
    (one : R.layout = none) (found : R.ports[i]? = some p) :
    Touched image course fits bits good x y m a R N e l seq blank out := by
  obtain ⟨w, ps⟩ := R.singleton one
  have size := (List.getElem?_eq_some_iff.mp found).1
  rw [ps] at size found
  have zero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ size)
  obtain rfl : p = w := List.mem_singleton.mp (List.mem_of_getElem? found)
  obtain ⟨queue, busy, sent, _, _, _⟩ := R.single ps
  have effect := T.toArrivalEffect
  rw [atPort_one one, ← queue] at effect
  refine { effect with row := ?_, good := T.good, clock := ?_, behind := T.behind, lines := ?_ }
  · have ports : N.ports = [l.enqueue a p] := by rw [T.ports, ps, zero]; rfl
    have row := (N.single ports).2.2.2.2.2.2
    rw [T.departed, T.cursor, T.rest, putPort_one one] at row
    rw [queue, busy, sent]
    exact row
  · rw [Row.wire, N.committed_eq, Row.queue, T.ports, ps, zero, queue, busy]
    exact T.clock
  · rw [queue]; exact T.lines

end DispatchProof.SwitchReady
