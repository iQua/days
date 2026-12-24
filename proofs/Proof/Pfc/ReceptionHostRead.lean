import Proof.Pfc.ReceptionStore

/-! The two closures of the host use the same immutable flow table.
Validation and restart share the physical generator table and positions. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics
open EventProof (Children)

/-- Raw descriptor reads in physical order. The protocol chooses the
priority after these reads. -/
structure Ring {D F : Type} (read : PacketRead D) (d : D) (flows : FlowRead F) (f : F)
    (left right : Slice PayloadId) (xs : List Waiting)
    (packets : List (FlowDescriptor × PacketDescriptor)) : Prop where
  ids : left.val ++ right.val = packets.map fun (_, p) => p.id
  order : packets.map Switch.waiter = xs
  allocated : packets.length ≤ Usize.max
  classes : ∀ x ∈ packets, x.1.priority.val < 8 ∧ x.1.feedback_priority.val < 8
  descriptors : ∀ x ∈ packets, read.call d x.2.id = ok (.Ok x.2) ∧
    flows.call f x.2.flow = ok (.Ok x.1)

/-- The sender domain for the imported or previously established table.
A generator occupies at least two bytes of a Rust allocation. -/
structure Senders {F : Type} (flows : FlowRead F) (ctx : F) (now : Nat) (generators : Host.Table)
    (stages : Slice (Option CollectiveStage)) (classes : FlowId → Option U8)
    (mask : Pfc.PauseMask) : Prop where
  sorted : generators.val.Pairwise (fun g h => g.flow.val < h.flow.val)
  allocation : 2 * generators.val.length ≤ Isize.max.toNat
  resolved : ∀ g ∈ generators.val, ∃ d, classes g.flow = some d
  data : ∀ id d, classes id = some d → ∃ flow, flows.call ctx id = ok (.Ok flow) ∧ flow.priority = d
  bounds : ∀ c i g r, Host.Selected generators stages classes mask c i →
    generators.val[i]? = some g → g.kind = .Roce r →
      0 < r.pacer.pacing_interval_ns.val ∧ r.snd_una.val ≤ g.bytes_emitted.val ∧
      (r.variable_window = true → 0 < r.controller.config.maximum_rate_bps.val) ∧
      Host.WhenDue r.controller now
  gates : Host.SenderGates generators stages classes mask

/-- The validator uses an initially empty inventory. The accepted entries
are exactly the stored generator positions, including other classes. -/
structure Checked {A B V : Type} (lookup : Host.PriorityRead A) (gate : Host.PauseRead B)
    (visit : Host.Visit V) (arg : A) (b : B) (put : V → Nat × Nat → V)
    (initial : V) (contains : V → Nat × Nat → Prop) (generators : Host.Table)
    (stages : Slice (Option CollectiveStage)) (classes : FlowId → Option U8)
    (mask : Pfc.PauseMask) (parked : Nat → List Nat) : Prop where
  view : Host.InventoryView lookup gate visit arg b classes mask put
  noHpcc : ∀ g ∈ generators.val, ∀ h, g.kind ≠ .Hpcc h
  empty : ∀ x, ¬ contains initial x
  insert : ∀ v x y, y.1 < 8 → y.2 < generators.val.length →
    (contains (put v y) x ↔ x = y ∨ contains v x)
  equal : ∀ out, validate.parked.inventory lookup gate visit generators stages none none arg b
    initial = ok out → ∀ e, contains out e ↔ e.2 ∈ parked e.1

variable {S W I C Q D F A B V : Type}
  {ops : pfc.reception.Controllers S} {ids : S → List NodeId}
  {park : pfc.reception.Parked W} {entries : W → List Nat}
  {next : Host.Positions I} {it : I} {look : Switch.ClassRead C} {c : C}
  {prio : Host.Priority Q} {q : Q}
  {sets : Sets S} {holds : Sets W} {parked : Nat → List Nat} {service : Option PayloadId}
  {ready : Bool} {cursor : U64} {parent : Event} {header : PfcHeader} {p : Port} {f : Frame}
  {read : PacketRead D} {flows : FlowRead F} {d : D} {fc : F}
  {left right : Slice PayloadId} {packets : List (FlowDescriptor × PacketDescriptor)}
  {table : Host.Generators} {stages : Slice (Option CollectiveStage)}
  {classes : FlowId → Option U8}
  {lookup : Host.PriorityRead A} {gate : Host.PauseRead B} {visit : Host.Visit V}
  {arg : A} {b : B} {put : V → Nat × Nat → V} {initial : V} {contains : V → Nat × Nat → Prop}

/-- The two closures that the host passes read one packet table and one
flow table: the class of a resident packet, and a flow's data priority. -/
structure Closures {C Q : Type} (look : Switch.ClassRead C) (c : C) (prio : Host.Priority Q) (q : Q)
    (read : PacketRead P) (ctx : P) (flows : FlowRead F) (fctx : F) : Prop where
  classes : ∀ {id d f}, read.call ctx id = ok (.Ok d) → flows.call fctx d.flow = ok (.Ok f) →
    look.call c id = (do
      let p ← f.packet_priority d.kind
      ok (.Ok (core.convert.num.FromUsizeU8.from p)))
  priority : ∀ {id f}, flows.call fctx id = ok (.Ok f) → prio.call q id = ok (.Ok f.priority)

theorem Ring.host (queue : Ring read d flows fc left right p.waiting packets)
    (closures : Closures look c prio q read d flows fc) :
    Switch.Resident look c left right packets := by
  refine ⟨queue.ids, queue.allocated, queue.classes, ?_⟩
  intro x hx
  obtain ⟨packet, flow⟩ := queue.descriptors x hx
  exact closures.classes packet flow

theorem Senders.view {generators : Host.Table} {now : Nat} {mask : Pfc.PauseMask}
    (image : Senders flows fc now generators stages classes mask)
    (closures : Closures look c prio q read d flows fc) :
    Host.InventoryInputs prio q now generators stages classes mask := by
  refine ⟨image.sorted, by have := image.allocation; omega, ?_, image.bounds⟩
  intro id priority h
  obtain ⟨flow, found, rfl⟩ := image.data id priority h
  exact closures.priority found

theorem Checked.members {generators : Host.Table} {mask : Pfc.PauseMask}
    (check : Checked lookup gate visit arg b put initial contains generators stages classes mask parked)
    (c i : Nat) : i ∈ parked c ↔ Host.Selected generators stages classes mask c i := by
  obtain ⟨out, run, members⟩ :=
    Host.inventory_sets check.view generators stages check.noHpcc initial contains check.empty check.insert
  exact (check.equal out run (c, i)).symm.trans (members c i)

/-- The caller supplies the indexed table and raw queue and obtains the
actual controller edit, terminal descriptor, ordered sender changes and
child writes. Positions and the data class each come from a live read. -/
theorem host_read (lib : Ordered ops ids) (inventory : ParkedOps park entries)
    (frame : Control parent header f) (state : State ids sets service ready cursor p)
    (original : Positions entries holds parked)
    (room : (p.mask.getD f.header.priority []).length < Usize.max)
    (queue : Ring read d flows fc left right p.waiting packets)
    (image : Senders flows fc f.now table.items stages classes p.mask)
    (check : Checked lookup gate visit arg b put initial contains table.items stages classes
      p.mask parked)
    (closures : Closures look c prio q read d flows fc)
    (positions : ∀ w, holds.val[f.header.priority]? = some w → Host.GetPositions next it (entries w))
    (stop : U64) (children : Children) (allocated : children.val.length ≤ Isize.max.toNat) :
    ∃ qs actual final out,
      pfc.reception.host ops look next prio parent header stop sets service ready cursor
        (left, right) c table none it q children = ok (actual, final, out) ∧
      qs.Pairwise (fun a b : Host.Pair => a.parked.flow < b.parked.flow) ∧
      (∀ c i, (∃ a ∈ qs, a.parked.priority = c ∧ a.position = i) ↔
        Host.Selected table.items stages classes p.mask c i) ∧
      Host.PairTable prio q f.now table.items qs ∧
      Host.Output parent p f stop.val qs table cursor children actual final out := by
  obtain ⟨port, snapshot, input⟩ := snapshot_refines lib frame state room
  obtain ⟨w, slot, stored⟩ := original _ frame.bound
  obtain ⟨qs, order, all, _, pairs, actual, final, out, run, result⟩ :=
    Host.checked_host stop children input (queue.host closures) queue.order image.resolved
      check.view (image.view closures) check.noHpcc initial contains check.empty check.insert
      (fun e => e.2 ∈ parked e.1) check.equal (entries w) (inventory.order w)
      (by simp [stored]) (positions w slot) allocated
  have seq : port.cursor = cursor := UScalar.eq_of_val_eq (input.cursor.trans state.sequence.symm)
  refine ⟨qs, actual, final, out, ?_, order, all, pairs, seq ▸ result⟩
  simp only [pfc.reception.host, lift, snapshot, bind_ok]
  exact run

end PfcControl.Reception
