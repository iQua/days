import Proof.Dispatch.PortFrame

/-! # Combining the port invariants at a switch

Read the configuration, queue order and WFQ clocks together. On a write to
one port the other ports see the later cursor, unchanged queues and the
same descriptors, including the launch view of any service. -/

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec Model

def waitingView (t : Table) (p : PortRow) : List Seen :=
  p.queue.map fun x => (t x).map Resident.seen

structure InStep (good : Kept → Prop) (now cursor : Nat) (k : Kept) (ids : List Nat)
    (waiting serving : List Seen) : Prop where
  configured : good k
  clock : Clock k ids (waiting ++ serving)
  past : ∀ wfq, wfqOf k = some wfq → wfq.last_updated_ns.val ≤ now
  lined : Lines k cursor waiting

def PerPort (good : Kept → Prop) (now : Nat) (t : Table) (r : Row Kept) : Prop :=
  ∀ i p, r.ports[i]? = some p →
    InStep good now r.cursor (atPort r i) (p.queue ++ p.busy.toList)
      (waitingView t p) (p.busy.toList.map t.serving)

variable {H : Type} {good : Kept → Prop} {now : Nat} {t v : Table} {r u : Row Kept}

theorem perPort_iff :
    let st := decode (R := Role H) (k := .switch) t r
    PerPort good now t r ↔ Configured good r ∧ ClockAt st ∧ BehindAt now st ∧ LinedAt st := by
  simp only [ClockAt, BehindAt, LinedAt, EachPort.decode_iff]
  constructor
  · intro all
    exact ⟨fun i p h => (all i p h).configured, fun i p h => (all i p h).clock,
      fun i p h => (all i p h).past, fun i p h => (all i p h).lined⟩
  · rintro ⟨fine, clock, past, lined⟩ i p at_i
    exact ⟨fine i p at_i, clock i p at_i, past i p at_i, lined i p at_i⟩

theorem waitingView_eq {j : Nat} {p : PortRow} (found : r.ports[j]? = some p)
    (table : ∀ x ∈ r.queue, v x = t x) : waitingView v p = waitingView t p :=
  List.map_congr_left fun x mem => by rw [table x (port_mem found mem)]

/-- All remaining ports keep their own invariant across a release. -/
theorem PerPort.release {i id : Nat} {p : PortRow} {reserve : Bool} {q : image.SwitchQueueState}
    {later : U64} (all : PerPort good now t r) (found : r.ports[i]? = some p)
    (busy : p.busy = some id) (once : r.committed.Nodup)
    (ports : u.ports = r.ports.set i (p.finish reserve))
    (done : u.rest = { r.rest with queues := r.rest.queues.set i q })
    (table : ∀ x ∈ r.queue, v x = t x) (services : ∀ x, x ≠ id → v.serving x = t.serving x)
    (le : r.cursor ≤ later.val) (seq : u.cursor = later.val)
    (step : InStep good now later.val (atPort u i) p.queue (waitingView t p) []) :
    PerPort good now v u := by
  intro j w at_j
  rw [seq]
  rw [ports] at at_j
  have inside := (List.getElem?_eq_some_iff.mp found).1
  by_cases selected : i = j
  · subst j
    rw [List.getElem?_set_self inside] at at_j
    cases at_j
    change InStep _ _ _ _ (p.queue ++ []) (waitingView v p) []
    rw [List.append_nil, waitingView_eq found table]
    exact step
  rw [List.getElem?_set_ne selected] at at_j
  have multi : r.layout ≠ none := by
    intro one
    have length := r.layout_length.mp one
    have := (List.getElem?_eq_some_iff.mp at_j).1
    omega
  have multi' : u.layout ≠ none :=
    mt (Row.Releases.single (r := r) (u := u) (id := id) (next := reserve)
      ⟨i, p, found, busy, ports⟩).mp multi
  have same : w.busy.toList.map v.serving = w.busy.toList.map t.serving := by
    refine List.map_congr_left fun x mem => services x ?_
    intro eq
    subst x
    rw [Row.committed_eq] at once
    exact selected (PortRow.unique_busy once found at_j busy (by simpa using mem))
  rw [atPort_other done multi multi' selected, waitingView_eq at_j table, same]
  have prior := all j w at_j
  exact ⟨prior.configured, prior.clock, prior.past, prior.lined.later le⟩

end DispatchProof.SwitchArm
