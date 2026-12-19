import Proof.Pfc.ReceptionSwitchRead

/-! Running the switch caller through publication. The log and terminal
effect follow all lasting fields and any installation in the order map,
even if a transmit-ready child exhausted the origin word. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.scalar.pfc.order (PfcClassOrder)
open LeanGuard.Days.Semantics
open EventProof (Children)

variable {T S K : Type} {ops : pfc.reception.SwitchStore T S K} {view : T → Bank S K}
  {slot : Usize} {flows : FlowId → Option FlowDescriptor} {contents : K → List U64}
  {t : T} {e : Egress S K} {sets : Sets S} {ids : S → List NodeId}
  {parent : Event} {header : PfcHeader} {p : Port} {f : Frame}

/-- Persistent port fields returned by the owner borrow. -/
def written (sets : Sets S) (actual : pfc.Step) : pfc.reception.PortWrite S :=
  ⟨some sets, actual.ready, actual.cursor⟩

structure OrderResult (contents : K → List U64) (e : Egress S K) (p : Port) (f : Frame)
    (actual : pfc.Step) (keys : Option (PfcClassOrder K)) (reads : Usize) : Prop where
  present : keys.isSome = indexed f e.port.fifo e.keys.isSome
  table : Indexed contents keys p.waiting actual.cursor
  retained : e.keys.isSome || !f.header.pause → keys = e.keys
  probes : reads.val = if f.header.pause then
      if e.keys.isSome || !e.port.fifo then 0 else p.waiting.length
    else actual.reads.val
  cached : e.keys.isSome → reads.val = 0

private theorem update_order {w : T} {controllers : Sets S} {actual : pfc.Step}
    (lib : SwitchOps ops view slot flows contents)
    (binding : view w = { view t with owner := some (e.store (written controllers actual)) })
    (queue : Residents flows (view t).packets e.port.payloads p.waiting)
    (old : Indexed contents e.keys p.waiting actual.cursor)
    (cost : (!f.header.pause && e.keys.isSome) → actual.reads.val = 0) :
    ∃ keys reads u,
      (if f.header.pause then pfc.reception.ensure ops w slot 0#usize
       else ok (.Ok actual.reads, w)) = ok (.Ok reads, u) ∧
      view u = { view t with owner := some { e.store (written controllers actual) with
        keys := keys } } ∧
      OrderResult contents e p f actual keys reads := by
  cases pause : f.header.pause with
  | false =>
    refine ⟨e.keys, actual.reads, w, rfl, binding, by simp [indexed, pause], old, fun _ => rfl,
      by simp [pause], ?_⟩
    simpa [pause] using cost
  | true =>
    let after := e.store (written controllers actual)
    have owner : (view w).owner = some after := by rw [binding]
    have residents : Residents flows (view w).packets after.port.payloads p.waiting := by
      rw [binding]
      exact queue
    obtain ⟨reads, u, keys, run, applied, built⟩ :=
      ensure_refines lib owner rfl residents old
    rw [binding] at applied
    refine ⟨keys, reads, u, run, applied, ?_, built.table, ?_, ?_, ?_⟩
    · simpa [indexed, pause, after, Egress.store] using built.present
    · simpa [pause, after, Egress.store] using built.retained
    · simpa [pause, after, Egress.store] using built.probes
    · intro present
      rw [built.probes]
      simp [after, Egress.store, present]

/-- Every validated switch control arrival, including repeated assignments,
same-class contention, active service and a stalled or exhausted port.
The exact error, ordered child prefix, persistent controller sets and
resulting physical FIFO order all refer to the extracted caller. -/
theorem switch_refines (lib : SwitchOps ops view slot flows contents)
    (ordered : Ordered ops.ControllersInst ids) (owner : (view t).owner = some e)
    (frame : Control parent header f) (link : addressed f (e.link.map (·.val)))
    (active : e.port.sets = some sets)
    (state : State ids sets e.port.in_service e.port.ready e.port.cursor p)
    (room : (p.mask.getD f.header.priority []).length < Usize.max)
    (queue : Residents flows (view t).packets e.port.payloads p.waiting)
    (old : Indexed contents e.keys p.waiting e.port.cursor)
    (node : NodeDescriptor) (children : Children) (space : children.val.length < Usize.max)
    (log : (view t).log.length ≤ Isize.max.toNat) :
    ∃ actual out controllers keys reads updated noted status final,
      let plan := step .switch p f
      let changed := { e.store (written controllers actual) with keys := keys }
      pfc.reception.switch ops t slot node parent header children = ok (status, final, out) ∧
      State ids controllers e.port.in_service actual.ready actual.cursor (committed p plan) ∧
      Numbered p plan children out actual.cursor ∧
      OrderResult contents e p f actual keys reads ∧
      ops.note updated node slot 0#usize reads = ok noted ∧
      pfc.reception.Receipt.finish ops.SinkInst (switchReceipt actual) noted = ok (status, final) ∧
      Delivered plan [] { view t with owner := some changed } (view final) status ∧
      (view final).owner = some changed := by
  obtain ⟨q, actual, out, prepare, used, result⟩ :=
    prepare_refines lib ordered owner frame link active state room queue old node children space
  obtain ⟨ready, numbered⟩ := switch_prefix result
  obtain ⟨s, next, before, edit, _, after⟩ :=
    commit_refines ordered state.mask result.record frame.bound room
  let controllers := sets.set (core.convert.num.FromUsizeU8.from actual.record.priority) next
  obtain ⟨back, write, persist⟩ := lib.write t e owner
  have binding := persist (written controllers actual) (by rw [active]; rfl)
  have later : e.port.cursor.val ≤ actual.cursor.val := by
    rw [state.sequence, numbered.cursor]
    exact Nat.le_add_right _ _
  have cost : (!f.header.pause && e.keys.isSome) → actual.reads.val = 0 := used ▸ result.cached
  obtain ⟨keys, reads, updated, refresh, updatedView, order⟩ :=
    update_order lib binding queue (old.advance _ later) cost
  obtain ⟨noted, note, notedView⟩ := lib.note updated node reads
  rw [updatedView] at notedView
  have roomLog : (view noted).log.length + 1 + (switchReceipt actual).restarts.val.length ≤
      Usize.max := by
    rw [notedView]
    exact log_space log (by simp [switchReceipt])
  obtain ⟨status, final, finish, delivery⟩ := finish_refines lib.sink noted ready roomLog
  rw [notedView] at delivery
  refine ⟨actual, out, controllers, keys, reads, updated, noted, status, final, ?_,
    ⟨after, state.busy, result.ready, numbered.cursor⟩, numbered, order, note, finish, delivery, ?_⟩
  · simp only [pfc.reception.switch, prepare, core.result.Result.Insts.CoreOpsTry.branch,
      lift, bind_ok, uncurry, write, Egress.fields, active, Array.index_mut_usize, Array.index_usize,
      Array.getElem?_Usize_eq, before, edit, bind_tc_ok]
    unfold switchReceipt at finish
    unfold written controllers at refresh
    cases pause : f.header.pause with
    | false =>
      simp [pause] at refresh
      obtain ⟨rfl, rfl⟩ := refresh
      simp only [Bool.false_eq_true, ↓reduceIte, note, bind_ok, finish, uncurry]
    | true =>
      simp only [pause, ↓reduceIte] at refresh
      simp only [↓reduceIte, refresh, bind_ok, uncurry, note, finish]
  · obtain ⟨_, _, _, _, installed, _⟩ := delivery.row
    rw [installed]
    rfl

end PfcControl.Reception
