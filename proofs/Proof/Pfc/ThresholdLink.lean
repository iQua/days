import Proof.Pfc.ThresholdDelivery
import Proof.Pfc.Receive

namespace PfcControl.Threshold

open Aeneas Aeneas.Std Result RustTime.image RustTime.event RustTime.scalar
open EventProof (Children wire key)

/-- The input fields shared by both receivers. The header comes from
the installed descriptor and the remaining fields from the child. -/
structure FrameView (child : Event) (header : PfcHeader) (f : Frame) : Prop where
  event : wire child false = f.event
  header : DaysExecutor.PfcHeader.mk header.controlled_link.val header.priority.val header.pause =
    f.header

theorem FrameView.unique {child : Event} {header : PfcHeader} {f : Frame}
    (view : FrameView child header f) : ∃! candidate, FrameView child header candidate := by
  refine ⟨f, view, ?_⟩
  intro candidate other
  have events := other.event.symm.trans view.event
  have headers := other.header.symm.trans view.header
  cases candidate
  cases f
  simp only [Frame.event, DaysExecutor.Event.mk.injEq, DaysExecutor.EventKey.mk.injEq] at events
  grind

/-- A successfully emitted control is the sole appended child, with its
own unmarked PFC descriptor installed at that very payload ID. -/
structure Transmission (inventory : Inventory) (child : Event) (header : PfcHeader)
    (d : Delivery) : Prop where
  packet : ∃ packet, ∃ created : U64,
    inventory child.payload.val = some ⟨packet, some created, 0#u64, false⟩ ∧
    packet.id = child.payload ∧ packet.kind = .Pfc header ∧
    packetView packet = some d.packet ∧ created.val = d.created
  frame : FrameView child header d.frame

private theorem descriptor {packet : PacketDescriptor} {r : Request} {id : Nat}
    (view : packetView packet = some ⟨id, r.flow, 64, false, .pfc r.header⟩) :
    ∃ header, packet.kind = .Pfc header ∧ packet.id.val = id ∧
      DaysExecutor.PfcHeader.mk header.controlled_link.val header.priority.val header.pause =
        r.header := by
  unfold packetView at view
  split at view
  · rename_i h kind
    simp only [Option.some.injEq, DaysExecutor.PacketDescriptor.mk.injEq,
      DaysExecutor.PacketKind.pfc.injEq] at view
    exact ⟨h, kind, view.1, view.2.2.2.2⟩
  · contradiction

variable {T : Type} {table : T → Inventory} {ctx ctx' : T} {parent : Event}
  {seq next : U64} {before after : Children} {r : Request} {lane : Lane} {count : Nat}

theorem DeliveryView.arrival
    (sent : DeliveryView table ctx ctx' parent seq next before after (.Ok ())
      (deliver r lane parent.target.val count parent.key.time_ns.val seq.val)) :
    ∃ child header, after.val = before.val ++ [child] ∧
      Transmission (table ctx') child header
        (deliver r lane parent.target.val count parent.key.time_ns.val seq.val) := by
  obtain ⟨cursor, fits, fresh, time⟩ := sent.success_iff.mp rfl
  rw [DeliveryView, ite_eq_left ⟨cursor, fits⟩, ite_eq_right (by simpa using fresh),
    ite_eq_left time] at sent
  obtain ⟨⟨packet, created, view, stamp, installed⟩, _, _, child, suffix, event⟩ := sent
  obtain ⟨header, kind, payload, fields⟩ := descriptor (r := r) view
  have id : child.payload.val = parent.target.val + count * seq.val :=
    congrArg DaysExecutor.Event.payload event
  refine ⟨child, header, suffix, ⟨packet, created, ?_, UScalar.eq_of_val_eq (payload.trans id.symm),
    kind, view, stamp⟩, event, fields⟩
  simp only [installed, id, deliver, Function.update_self]

/-- Specialize to any actual successful execution of the shipped transmitter.
The paired descriptor and child are observed in its returned store and buffer. -/
theorem transmitted {channels : Slice RemoteChannel} {plan : PfcFramePlan} {put : Insert T}
    (count : U64) (route : Routed channels parent (request plan) lane)
    (store : Store put ctx table) (space : before.val.length < Usize.max)
    (success : pfc.threshold.deliver put plan channels count parent seq ctx before =
      ok (.Ok (), next, ctx', after)) :
    ∃ child header, after.val = before.val ++ [child] ∧
      Transmission (table ctx') child header
        (deliver (request plan) lane parent.target.val count.val parent.key.time_ns.val seq.val) := by
  obtain ⟨status, cursor, state, out, run, view⟩ := deliver_refines route store count seq before space
  simp [success] at run
  rcases run with ⟨rfl, rfl, rfl, rfl⟩
  exact view.arrival

variable {inventory : Inventory} {child : Event} {header : PfcHeader}
  {controller now cursor : Nat}

/-- Fixed reverse serialization and propagation preserve the order of
controller triggers. Equal-time arrivals are ordered by their cursors.
The conclusion also covers the generated Rust key comparison. -/
theorem Transmission.ordered {inventory' : Inventory} {child' : Event}
    {header' : PfcHeader} {r' : Request} {now' cursor' : Nat}
    (a : Transmission inventory child header (deliver r lane controller count now cursor))
    (b : Transmission inventory' child' header' (deliver r' lane controller count now' cursor'))
    (time : now ≤ now') (sequence : cursor < cursor') :
    key child.key < key child'.key ∧
      core.cmp.PartialOrd.lt.trait_default EventKey.Insts.CoreCmpPartialOrdEventKey
        child.key child'.key = ok true := by
  have first : key child.key = (deliver r lane controller count now cursor).frame.event.key :=
    congrArg DaysExecutor.Event.key a.frame.event
  have second : key child'.key = (deliver r' lane controller count now' cursor').frame.event.key :=
    congrArg DaysExecutor.Event.key b.frame.event
  rw [EventProof.lt_refines, first, second]
  suffices h : (deliver r lane controller count now cursor).frame.event.key <
      (deliver r' lane controller count now' cursor').frame.event.key from
    ⟨h, by rw [decide_eq_true h]⟩
  rcases Nat.lt_or_eq_of_le time with earlier | rfl
  · exact Or.inl (Nat.add_lt_add_right earlier _)
  exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, sequence⟩⟩⟩

/-- A delivered descriptor and child supply all event and header fields
of the input to `Switch.receive_refines`.
The receiver supplies its own storage, never a requested controller edit. -/
theorem Transmission.receive
    (sent : Transmission inventory child header (deliver r lane controller count now cursor))
    (port : pfc.Port) (p : Port) (bound : r.header.priority < 8)
    (queue : port.queue_id.val = 0)
    (before : port.controllers.val.map (·.val) = p.mask.getD r.header.priority [])
    (strict : (p.mask.getD r.header.priority []).Pairwise (· < ·))
    (room : port.controllers.val.length < Usize.max)
    (mask : Switch.Mask port.paused p.mask)
    (busy : port.in_service.map (·.val) = p.busy) (ready : port.ready = p.ready)
    (cursorAtPort : port.cursor.val = p.cursor) :
    let f := (deliver r lane controller count now cursor).frame
    Switch.Input port child header p f ∧
    (∀ role, ∃ h, RustTime.model.resolve_transition (EventProof.rustRole role) child.kind =
      ok (some h) ∧ EventProof.handler h = (role, .remoteArrival)) ∧
    ∃ edit, pfc.apply port.controllers port.paused port.queue_id child header = ok edit ∧
      edit.released = released p f ∧ Switch.Mask edit.paused (f.maskAfter p.mask) ∧
      ∀ id, id ∈ edit.record.after_controllers.val ↔
        if id.val = controller then r.header.pause = true else id ∈ port.controllers.val := by
  intro f
  have fields := sent.frame.header
  have inp : Switch.Input port child header p f :=
    ⟨sent.frame.event, congrArg DaysExecutor.PfcHeader.controlledLink fields,
      congrArg DaysExecutor.PfcHeader.priority fields, congrArg DaysExecutor.PfcHeader.pause fields,
      bound, queue, before, strict, .small room, mask, busy, ready, cursorAtPort⟩
  obtain ⟨edit, run, row, release, gates⟩ := Switch.apply_refines inp
  refine ⟨inp, fun role => arrival_supported role f child inp.frame, edit, run, release, gates, ?_⟩
  intro id
  have previous : edit.record.before_controllers.val = port.controllers.val := by
    have mapped := row.before.trans before.symm
    exact List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) mapped
  rw [row.controller_edit strict, previous]
  simp only [UScalar.eq_equiv id, row.controller, row.action]
  change (if id.val = controller then
    (if r.header.pause then RustTime.mechanism_trace.PfcControlAction.Pause else .Resume) = .Pause
    else _) ↔ _
  cases r.header.pause <;> simp

open LeanGuard.Days.LinkReplay (Monitor)
open LeanGuard.Days.Semantics

/-- An observed edge changes the assertion exactly once. Between edges
the bit is stable, even when the number of waiting bytes changes. -/
structure Edges (s : Trigger) (prior : Option Monitor) (u : Update) : Prop where
  quiet : u.record.bind Record.request = none →
    u.state.map Monitor.asserted = prior.map Monitor.asserted
  signal : ∀ r, u.record.bind Record.request = some r →
    r.header.priority = s.priority ∧ prior.map Monitor.asserted = some (!r.header.pause) ∧
    u.state.map Monitor.asserted = some r.header.pause
  address : ∀ r, u.record.bind Record.request = some r →
    r.header.controlledLink = s.link ∧ prior.map Monitor.channel = some r.channel

private theorem quiet (s : Trigger) (m : Option Monitor) : Edges s m ⟨m, none⟩ :=
  ⟨fun _ => rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem changed (s : Trigger) (m : Monitor) (a : Movement) (n : Nat) :
    Edges s (some m) (change s m a n) := by
  cases bit : m.asserted <;>
    simp [change, LeanGuard.Days.Semantics.Pfc.occupancyTransition, bit] <;>
    split <;> constructor <;> simp [Record.request, bit]

theorem arrival_edges {ε : Type} {s : Trigger} {m : Option Monitor}
    {policy : Except ε Aqm.Action} {result : Arrival}
    (run : arrive s m policy = .ok result) : Edges s m result.update := by
  unfold arrive at run
  split at run
  · cases run
    exact quiet _ _
  cases policy with
  | error e => cases run
  | ok choice =>
    cases run
    cases m with
    | none => exact quiet _ _
    | some monitor =>
      simp only
      split
      · exact quiet _ _
      · exact changed _ _ _ _

theorem drain_edges {s : Trigger} {m : Option Monitor} {u : Update}
    (run : drain s m = some u) : Edges s m u := by
  cases m with
  | none => cases run; exact quiet _ _
  | some monitor =>
    rw [drain] at run
    split_ifs at run <;> cases run
    · exact quiet _ _
    · exact changed _ _ _ _

/-- The threshold input discharges the receiving slot bound. -/
theorem Edges.priority {i : Option PfcIngressState} {t : pfc.threshold.Trigger}
    {s : Trigger} {u : Update} {m : Option Monitor} (a : Edges s m u) (inp : Input i t s)
    (edge : u.record.bind Record.request = some r) : r.header.priority < 8 := by
  rw [(a.signal r edge).1, ← inp.priority]
  exact inp.bound

/-- Consecutive signals on a continuous monitor alternate. Any number
of intervening silent updates can be linked using `Edges.quiet`. -/
theorem Edges.alternate {s t : Trigger} {m n : Option Monitor} {u v : Update} {r' : Request}
    (a : Edges s m u) (b : Edges t n v)
    (continuity : u.state.map Monitor.asserted = n.map Monitor.asserted)
    (first : u.record.bind Record.request = some r)
    (second : v.record.bind Record.request = some r') :
    r.header.pause = !r'.header.pause := by
  rw [(a.signal r first).2.2, (b.signal r' second).2.1] at continuity
  exact Option.some.inj continuity

end PfcControl.Threshold
