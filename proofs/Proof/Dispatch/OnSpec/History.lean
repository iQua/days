import Proof.Dispatch.OnSpec.HistoryClock
import Proof.Dispatch.HostCase

/-! # One history through a whole execution

A protocol chooses what to remember at a host and on a packet, and what
constitutes its step. Only the acting LP needs a local proof. The other LPs
keep their states. Their facts and the packets already in flight are carried
forward to the enlarged history. There is no FIFO or delivery hypothesis. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {H M A Y X : Type} {r : Setting H M A Y} {s t : MachineState Rows} {f : Frame Rows}

/-- The contents on the link, including any CE bit set at departure. -/
def Carries (r : Setting H M A Y) (e : DaysExecutor.Event) (p : image.PacketDescriptor) : Prop :=
  ∃ time, r.values.content e.payload e.target = some (time, p)

/-- A protocol may keep a bound on the time in a packet, or the reply
    row beside it. At a port the bound holds for all remaining events.
    On a link it holds at the pending arrival. A host reads the reply of TCP
    and that of Falcon in different fields, and `row` is the one of the protocol. -/
structure WireView where
  Item : Type
  read : (Nat → Prop) → image.PacketDescriptor → Option image.SackReply → Item
  row : SideRecords → Option image.SackReply := (·.bitmap)

def packetOnly : WireView := { Item := image.PacketDescriptor, read := fun _ p _ => p }

/-- `onWire` applies to arrivals and to packets waiting at a switch.
    `atHost` also sees the host queue, before any stamp at service. -/
structure History (X : Type) (view : WireView := packetOnly) where
  atHost : MachineState Rows → X → NodeDescriptor → RoleState Rows .host → Prop
  onWire : X → view.Item → Prop
  record : X → Frame Rows → X → Prop
  beside : ∀ {s t f h h' n st}, Crossing r s f t → record h f h' → n ≠ f.node →
    atHost s h n st → atHost t h' n st
  later : ∀ {f h h' p row} {P Q : Nat → Prop}, record h f h' → (∀ t, P t → Q t) →
    onWire h (view.read P p row) → onWire h' (view.read Q p row)

namespace History

variable {view : WireView} {C : History (r := r) X view} {h h' : X}

/-- Queue membership, indexed by the link. -/
def inLine (ps : List PortRow) (id j : Nat) : Prop :=
  ∃ p, ps[j]? = some p ∧ id ∈ p.queue

open Classical in
/-- Read the side table of the queue that contains the packet. In a
    synchronized state each waiting id occurs in just one queue. -/
noncomputable def blocks (layout : Option (List PortRow)) (k : SwitchArm.Kept) (id : Nat) :
    Option image.SackReply :=
  match layout with
  | none => k.options id
  | some ps =>
    let j := if h : ∃ j, inLine ps id j then h.choose else 0
    (k.info j).options id

theorem blocks_one (k : SwitchArm.Kept) : blocks none k = k.options := rfl

def localAt (C : History (r := r) X view) (s : MachineState Rows) (h : X) :
    (n : NodeDescriptor) → RoleState Rows n.kind → Prop
  | ⟨id, .host, slot⟩, st => C.atHost s h ⟨id, .host, slot⟩ st
  | ⟨_, .switch, _⟩, st => ∀ time p, some (time, p) ∈ st.privateState.waiting →
      C.onWire h (view.read (Since s) p (blocks st.privateState.layout st.privateState.rest p.id.val))

/-- All the witnesses at one cut. -/
structure At (C : History (r := r) X view) (s : MachineState Rows) (h : X) : Prop where
  nodes : ∀ n ∈ r.image.nodes, C.localAt s h n (s.localState n)
  links : ∀ e ∈ s.pending, e.kind = .remoteArrival → ∀ p, Carries r e p →
    C.onWire h (view.read (· ≤ e.key.timeNs) p (view.row (r.values.carried e.payload e.target)))

/-- The three obligations of one call. The protocol supplies the row of
    this flow or a step beside it, the state it writes, and any new packets. -/
structure Advances (C : History (r := r) X view) (t : MachineState Rows) (h : X) (f : Frame Rows) (h' : X) : Prop where
  record : C.record h f h'
  here : C.localAt t h' f.node f.result.nextState
  sends : ∀ e ∈ f.result.children, e.kind = .remoteArrival → ∀ p, Carries r e p →
    C.onWire h' (view.read (· ≤ e.key.timeNs) p (view.row (r.values.carried e.payload e.target)))

theorem At.input (a : C.At s h) (step : Crossing r s f t) : C.localAt s h f.node f.input :=
  step.input.symm ▸ a.nodes _ step.member

theorem At.arrives {a : Raw} {mark : Bool} {p : image.PacketDescriptor} (old : C.At s h)
    (live : wire a mark ∈ s.pending) (remote : a.kind = .RemoteArrival) (came : Brings r.values.content a p) :
    C.onWire h (view.read (· ≤ a.key.time_ns.val) p (view.row (r.values.carried a.payload.val a.target.val))) :=
  old.links _ live (by change kind a.kind = _; rw [remote]; rfl) _ came

theorem Advances.keeps (step : Crossing r s f t) (a : C.At s h) (move : C.Advances t h f h') : C.At t h' := by
  constructor
  · intro n mem
    by_cases same : n = f.node
    · subst n; rw [step.here]; exact move.here
    rw [step.away _ same]
    have old := a.nodes n mem
    obtain ⟨id, role, slot⟩ := n
    cases role with
    | host => exact C.beside step move.record same old
    | switch => exact fun time p inside => C.later move.record (fun _ prev => prev.moves step) (old time p inside)
  · intro e mem remote p carried
    rcases step.sent mem with child | was
    · exact move.sends e child remote p carried
    · exact C.later move.record (fun _ prev => prev) (a.links e was remote p carried)

/-- Consecutive rows share the same history and machine state at the cut. -/
inductive Trace (C : History (r := r) X view) :
    MachineState Rows → X → List (Frame Rows) → MachineState Rows → X → Prop
  | done {s : MachineState Rows} {h : X} (atEnd : C.At s h) : Trace C s h [] s h
  | next {s t u : MachineState Rows} {h h' last : X} {f : Frame Rows} {fs : List (Frame Rows)} (atStart : C.At s h) (step : Crossing r s f t) (move : C.Advances t h f h')
      (tail : Trace C t h' fs u last) : Trace C s h (f :: fs) u last

theorem Trace.atEnd {fs} (tr : C.Trace s h fs t h') : C.At t h' := by
  induction tr with
  | done last => exact last
  | next _ _ _ _ ih => exact ih

theorem Trace.each {fs} (tr : C.Trace s h fs t h') : ∀ f ∈ fs, ∃ u v i j, C.At u i ∧ Crossing r u f v ∧ C.Advances v i f j ∧ C.At v j := by
  induction tr with
  | done => simp
  | next a step move _ ih =>
    intro g mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, _, _, _, a, step, move, move.keeps step a⟩
    · exact ih g mem

/-- The single induction used for any protocol that needs history. -/
theorem follow {body : Body Rows} {cut : Option Nat} {fs : List (Frame Rows)}
    (stop : r.image.stopTimeNs = r.net.stop_time_ns.val)
    (calls : Through (Across r.image body r.shape cut) s fs t)
    (start : C.At s h)
    (advance : ∀ f ∈ fs, ∀ {s t h}, Crossing r s f t → C.At s h → ∃ h', C.Advances t h f h') :
    ∃ last, C.Trace s h fs t last := by
  induction calls generalizing h with
  | done => exact ⟨_, .done start⟩
  | next head _ ih =>
    have step := crossing stop head
    obtain ⟨_, move⟩ := advance _ List.mem_cons_self step start
    obtain ⟨_, tail⟩ := ih (move.keeps step start) (fun f mem => advance f (List.mem_cons_of_mem _ mem))
    exact ⟨_, .next start step move tail⟩

end History
end DispatchProof.OnSpec
