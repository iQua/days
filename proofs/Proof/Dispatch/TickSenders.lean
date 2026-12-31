import Proof.Dispatch.Assembly
import Proof.Dispatch.TimerOwners
import Proof.Falcon.Ends

/-! # Senders that can replace a live deadline on transmission

The image fixes the flow and the token. For Falcon, the deadline
itself comes from the current LP state. It is the value computed by
`falcon::due_ns`, before the stop check and without the feedback clamp.
A TCP sender with a row of BBR has the octets in flight in this place. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor
open Assembly SwitchArm

def falconDue (flow : event.FlowId) (host : Option image.SwiftHostReceivers) : Option Nat := do
  let s ← FalconProof.senderAt host flow
  match (falcon.due_ns s).match with
  | .ok limit => limit.map (·.val)
  | _ => none

def dueAt (flow : event.FlowId) : (n : NodeDescriptor) → RoleState Rows n.kind → Option Nat
  | ⟨_, .host, _⟩, input => falconDue flow input.privateState.rest.state.swift_receivers
  | ⟨_, .switch, _⟩, _ => none

/-- SND.UNA and SND.NXT of the TCP sender of the flow. -/
def windowIn (flow : event.FlowId) (gs : List image.FlowGeneratorState) : Nat × Nat :=
  (gs.findSome? fun g => if g.flow = flow then match g.kind with
    | .Tcp t => some (t.highest_ack.val, t.next_sequence.val)
    | _ => none
  else none).getD (0, 0)

def windowAt (flow : event.FlowId) : (n : NodeDescriptor) → RoleState Rows n.kind → Nat × Nat
  | ⟨_, .host, _⟩, input => windowIn flow input.privateState.rest.state.generators.val
  | ⟨_, .switch, _⟩, _ => (0, 0)

/-- What the model knows of a sender that can replace its own timer: `departs` are the flows with BBR and their tokens. -/
def tickEntry (departs : List (event.FlowId × event.PayloadId)) (g : image.FlowGeneratorState) : Option (Nat × TickSender Rows) :=
  match g.kind with
  | .Falcon h => some (g.flow.val, .falcon h.pacing_timer_payload.val (dueAt g.flow))
  | .Tcp _ => (departs.find? fun e => decide (e.1 = g.flow)).map fun e => (g.flow.val, .bbr e.2.val (windowAt g.flow))
  | _ => none

def tickSenders (net : image.SimulationImage) : List (Nat × TickSender Rows) :=
  net.host_states.val.flatMap fun s => s.generators.val.filterMap (tickEntry (tickersOf (scores s.tcp_receivers)))

/-- Saved traffic brings the stamps of its own transport. -/
def SeparatePackets (net : image.SimulationImage) : Prop :=
  ∀ p ∈ net.initial_packets.val, (kindOf p.kind = .feedback ∨ forward p.kind = true) →
    ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, g.flow = p.flow →
      ∀ h, g.kind = .Falcon h → falconPacket p.kind = true

variable {net : image.SimulationImage} {model : SimulationImage Rows} {f : Nat} {v : TickSender Rows}

private theorem lookup_mem {l : List (Nat × TickSender Rows)} (found : l.lookup f = some v) : (f, v) ∈ l := by
  induction l with
  | nil => cases found
  | cons pair l ih =>
    obtain ⟨key, value⟩ := pair
    by_cases same : f = key
    · subst key
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at found
      cases found; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa only [List.lookup_cons, show (f == key) = false by simp [same]] using found))

private theorem lookup_of {l : List (Nat × TickSender Rows)} (mem : (f, v) ∈ l)
    (one : ∀ u, (f, u) ∈ l → u = v) : l.lookup f = some v := by
  induction l with
  | nil => cases mem
  | cons pair l ih =>
    obtain ⟨key, value⟩ := pair
    by_cases same : f = key
    · subst key
      simp [List.lookup_cons, one value List.mem_cons_self]
    · simp only [List.lookup_cons, show (f == key) = false by simp [same]]
      exact ih ((List.mem_cons.mp mem).resolve_left fun eq => same (Prod.mk.inj eq).1)
        fun u there => one u (List.mem_cons_of_mem _ there)

theorem tick_sender (mem : (f, v) ∈ tickSenders net) :
    ∃ s ∈ net.host_states.val, ∃ g ∈ s.generators.val, g.flow.val = f ∧
      ((∃ h, g.kind = .Falcon h ∧ v = .falcon h.pacing_timer_payload.val (dueAt g.flow)) ∨
        ∃ t e, g.kind = .Tcp t ∧ (tickersOf (scores s.tcp_receivers)).find? (fun e => decide (e.1 = g.flow)) = some e ∧
          v = .bbr e.2.val (windowAt g.flow)) := by
  obtain ⟨s, host, rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨g, gen, entry⟩ := List.mem_filterMap.mp rest
  unfold tickEntry at entry
  cases kind : g.kind with
  | Falcon h =>
    simp only [kind, Option.some.injEq, Prod.mk.injEq] at entry
    exact ⟨s, host, g, gen, entry.1, .inl ⟨_, kind, entry.2.symm⟩⟩
  | Tcp t =>
    simp only [kind, Option.map_eq_some_iff, Prod.mk.injEq] at entry
    obtain ⟨e, found, flow, rfl⟩ := entry
    exact ⟨s, host, g, gen, flow, .inr ⟨t, e, kind, found, rfl⟩⟩
  | _ => simp [kind] at entry

theorem tick_falcon (list : model.tickSenders = tickSenders net) (one : Edges.Single net)
    {s : image.HostState} (host : s ∈ net.host_states.val) {g : image.FlowGeneratorState} (gen : g ∈ s.generators.val)
    {h : image.FalconHandle} (kind : g.kind = .Falcon h) :
    model.tickSenders.lookup g.flow.val = some (.falcon h.pacing_timer_payload.val (dueAt g.flow)) := by
  rw [list]
  refine lookup_of (List.mem_flatMap.mpr ⟨s, host, List.mem_filterMap.mpr ⟨g, gen, by simp [tickEntry, kind]⟩⟩) ?_
  intro u mem
  obtain ⟨s', host', g', gen', eq, ⟨h', is, rfl⟩ | ⟨_, _, is, _⟩⟩ := tick_sender mem <;>
    obtain rfl := one _ host' _ gen' _ host _ gen (UScalar.eq_of_val_eq eq) <;> cases is.symm.trans kind
  rfl

/-- **The entry of a sender with BBR.** `alone`: a host has one row of a flow. -/
theorem tick_bbr (list : model.tickSenders = tickSenders net)
    (one : ∀ {s s' : image.HostState} {g g' : image.FlowGeneratorState}, s ∈ net.host_states.val → g ∈ s.generators.val →
      s' ∈ net.host_states.val → g' ∈ s'.generators.val → g.flow = g'.flow → s = s' ∧ g = g')
    {s : image.HostState} (host : s ∈ net.host_states.val) {g : image.FlowGeneratorState} (gen : g ∈ s.generators.val)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) {token : event.PayloadId}
    (row : (g.flow, token) ∈ tickersOf (scores s.tcp_receivers)) (single : ((tickersOf (scores s.tcp_receivers)).map Prod.fst).Nodup) :
    model.tickSenders.lookup g.flow.val = some (.bbr token.val (windowAt g.flow)) := by
  have found : (tickersOf (scores s.tcp_receivers)).find? (fun e => decide (e.1 = g.flow)) = some (g.flow, token) := by
    obtain ⟨e, is⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, row, by simp⟩ :
      ((tickersOf (scores s.tcp_receivers)).find? (fun e => decide (e.1 = g.flow))).isSome)
    rw [is]
    exact congrArg some (List.inj_on_of_nodup_map single (List.mem_of_find?_eq_some is) row (by simpa using List.find?_some is))
  rw [list]
  refine lookup_of (List.mem_flatMap.mpr ⟨s, host, List.mem_filterMap.mpr ⟨g, gen, by simp [tickEntry, kind, found]⟩⟩) ?_
  intro u mem
  obtain ⟨s', host', g', gen', eq, ⟨h', is, rfl⟩ | ⟨_, e, is, found', rfl⟩⟩ := tick_sender mem <;>
    obtain ⟨rfl, rfl⟩ := one host' gen' host gen (UScalar.eq_of_val_eq eq)
  · cases is.symm.trans kind
  · rw [found] at found'
    cases found'
    rfl
theorem timer_owners (list : model.tickSenders = tickSenders net) (one : Edges.Single net)
    (separate : SeparatePackets net) : TimerOwners model net := by
  constructor
  · intro s host g gen other token due found
    rw [list] at found
    obtain ⟨s', host', g', gen', eq, ⟨h, is, _⟩ | ⟨_, _, _, _, off⟩⟩ := tick_sender (lookup_mem found)
    · cases one _ host' _ gen' _ host _ gen (UScalar.eq_of_val_eq eq)
      simp [fixedOf, is, Transport.isFalcon] at other
    · cases off
  · intro p packet travels other token due found
    rw [list] at found
    obtain ⟨s, host, g, gen, eq, ⟨h, is, _⟩ | ⟨_, _, _, _, off⟩⟩ := tick_sender (lookup_mem found)
    · exact Bool.false_ne_true (other.symm.trans (separate _ packet travels _ host _ gen (UScalar.eq_of_val_eq eq) h is))
    · cases off

end DispatchProof.HostArm
