import Proof.Dispatch.HostState
import Proof.Dispatch.InRun

/-! # What the arms read from a Rust state for the facts of the run

`reads` gives `InRun` its values: what the run fixes of a stored packet
(`Facts`), the path that a sprayed run chose for it, and the HPCC record that an
LP holds for it. `stores` proves `Stores` for a call that creates no packet and
queues none. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-! ## A packet -/

/-- Whether the packet takes the flow's forward route. -/
def forward (kind : image.PacketKind) : Bool :=
  match (image.PacketKind.is_data kind).match with
  | .ok b => b
  | _ => false

/-- The model's kind of a packet. A credit return is a control frame of its link, and
    each timer token has the pinned kind. Header fields that a transmission may
    stamp are left out. -/
def kindOf : image.PacketKind → PacketKind
  | .Data | .TcpData _ | .RoceData _ | .SwiftData _ | .HpccData _ => .data
  | .Pfc h => .pfc ⟨h.controlled_link.val, h.priority.val, h.pause⟩
  | .CreditReturn h => .pfc ⟨h.controlled_link.val, 0, false⟩
  | .RocePacingTimer | .SwiftPacingTimer | .SwiftDrainTimer | .HpccPacingTimer => .rocePacingTimer
  | .StageNotify => .stageNotify
  | .Feedback | .TcpAck _ | .DcqcnCnp _ | .RoceAck _ | .RoceNack _ | .RoceSelectiveAck _
  | .RoceSelectiveNack _ | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ | .HpccAck _
  | .HpccNack _ => .feedback

theorem data_kind (k : image.PacketKind) : image.PacketKind.is_data k = ok (decide (kindOf k = .data)) := by
  cases k <;> simp [kindOf, image.PacketKind.is_data]

theorem forward_kind (k : image.PacketKind) : forward k = decide (kindOf k = .data) := by
  unfold forward; rw [data_kind]; rfl

/-- The path that the run decodes for a packet. Without spraying there is none. -/
def decodes (SPRAY : Bool) (x : Rust) (packet : image.PacketDescriptor) : Result (Option spray.DecodedPath) :=
  if SPRAY then scalar.TransitionState.spray_decoded_data_path x packet else ok none

/-- Whether a sprayed run chooses a path for this packet. -/
def sprays (net : image.SimulationImage) (packet : image.PacketDescriptor) : Bool :=
  forward packet.kind && net.spray.any fun plan =>
    (plan.flows.val[(UScalar.cast .Usize packet.flow).val]?).any (·.routed)

/-- **The engine decodes a path only for a packet that `sprays` names.** So a packet
    that needs no path never gets one later. -/
theorem decoded_sprays {SPRAY : Bool} {x : scalar.TransitionState} {packet : image.PacketDescriptor}
    {path : spray.DecodedPath} (run : decodes SPRAY x packet = ok (some path)) :
    (SPRAY && sprays x.image packet) = true := by
  cases SPRAY with
  | false => simp [decodes] at run
  | true =>
  simp only [decodes, ite_true] at run
  unfold scalar.TransitionState.spray_decoded_data_path at run
  obtain ⟨b, data, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
  simp only [ite_true] at run
  cases plan : x.image.spray with
  | none => simp [plan] at run
  | some plan' =>
  simp only [plan] at run
  cases runtime : x.spray with
  | none => simp [runtime] at run
  | some _ =>
  simp only [runtime, lift, bind_ok] at run
  split at run
  · simp at run
  obtain ⟨flow, look, run⟩ := bound run
  have at' := looked look
  have routed : flow.routed = true := by
    by_contra off; simp [off] at run
  unfold sprays forward
  rw [data, plan]
  simp only [Result.match.ok, Bool.true_and, Option.any_some, at', routed]

/-! ## The senders -/

/-- The sender records of the hosts, by state slot. -/
def senders (x : Rust) : List (List image.FlowGeneratorState) :=
  (states x.hosts).map fun s => s.generators.val

/-- A sender that is done: all its data is acknowledged. `Stopped` does not suffice. An
    ACK can shorten the packet gap of a stopped Swift sender, which then sends again. -/
def Idle (sender : image.FlowGeneratorState) : Prop := sender.next_emission.status = .Finished

/-- **A sender that is done in `a` is done in `b`.** With `a` the senders of the image,
    a flow whose data the validator did not count never starts to send. -/
def Resting (a b : List (List image.FlowGeneratorState)) : Prop :=
  ∀ {slot i : Nat} {l : List image.FlowGeneratorState} {g : image.FlowGeneratorState},
    a[slot]? = some l → l[i]? = some g → Idle g →
      ∃ l' g', b[slot]? = some l' ∧ l'[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g'

theorem Resting.refl (a : List (List image.FlowGeneratorState)) : Resting a a :=
  fun at' here idle => ⟨_, _, at', here, rfl, idle⟩

/-- A call that writes the senders of one host owes the fact for that host. -/
theorem Resting.set {a b : List (List image.FlowGeneratorState)} (rest : Resting a b) {slot : Nat}
    {old new : List image.FlowGeneratorState} (at' : b[slot]? = some old)
    (keeps : ∀ (i : Nat) (g : image.FlowGeneratorState), old[i]? = some g → Idle g →
      ∃ g' : image.FlowGeneratorState, new[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g') :
    Resting a (b.set slot new) := by
  intro slot' i l g was here idle
  obtain ⟨l', g', now, there, flow, idle'⟩ := rest was here idle
  by_cases eq : slot = slot'
  · subst eq
    obtain rfl := Option.some.inj (at'.symm.trans now)
    obtain ⟨g2, there, flow', idle'⟩ := keeps i g' there idle'
    exact ⟨new, g2, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1], there,
      flow'.trans flow, idle'⟩
  · exact ⟨l', g', by rw [List.getElem?_set_ne eq]; exact now, there, flow, idle'⟩

/-- The host rows hold the senders. -/
theorem senders_rows (bits : SentBits) (x : Rust) :
    senders x = (hosts bits x).map fun R => R.rest.state.generators.val := by
  unfold senders hosts
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  rfl

/-- A call that writes one host row and keeps its senders keeps all senders. -/
theorem senders_kept {bits : SentBits} {x y : Rust} {slot : Nat} {R N : Row Kept}
    (old : (hosts bits x)[slot]? = some R) (own : hosts bits y = (hosts bits x).set slot N)
    (same : N.rest.state.generators = R.rest.state.generators) : senders y = senders x := by
  rw [senders_rows bits, senders_rows bits, own, List.map_set, same]
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_set]
  split
  · rename_i eq
    subst eq
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp old
    simp [inside]
  · rfl

/-! ## The HPCC record of a packet -/

/-- The record that each packet brings to each LP: `carried packet lp`. -/
abbrev Carried := Nat → Nat → Option Hops

/-- The record of packet `p` in the table of LP `n`, queued there or not. -/
def held (x : Rust) (n : NodeDescriptor) (p : Nat) : Option Hops :=
  match n.kind with
  | .host => (states x.hosts)[n.stateSlot]?.bind fun s => recordIn (HostArm.recordsOf s.pfc) p
  | .switch => x.switch_states.val[n.stateSlot]?.bind fun s =>
      recordIn (SwitchArm.recordsOf (s.queues.val.head?.bind (·.pfc))) p

/-- A call that writes one host changes the records there only. -/
theorem held_host {x y : Rust} {slot : Nat} {t t' : image.HostState} {n : NodeDescriptor} {p : Nat}
    (old : (states x.hosts)[slot]? = some t) (own : states y.hosts = (states x.hosts).set slot t')
    (switches : y.switch_states = x.switch_states)
    (same : n.kind = .host → n.stateSlot = slot →
      recordIn (recordsOf t'.pfc) p = recordIn (recordsOf t.pfc) p) : held y n p = held x n p := by
  unfold held
  split
  · rename_i kind
    rw [own, List.getElem?_set]
    split
    · rename_i eq
      subst eq
      simp only [(List.getElem?_eq_some_iff.mp old).1, ite_true, Option.bind_some, old, same kind rfl]
    · rfl
  · rw [switches]

/-- A call that writes one switch changes the records there only. -/
theorem held_switch {x y : Rust} {slot : Nat} {t t' : image.SwitchState} {n : NodeDescriptor} {p : Nat}
    (old : x.switch_states.val[slot]? = some t) (own : y.switch_states.val = x.switch_states.val.set slot t')
    (hosts : y.hosts = x.hosts)
    (same : n.kind = .switch → n.stateSlot = slot →
      recordIn (SwitchArm.recordsOf (t'.queues.val.head?.bind (·.pfc))) p =
        recordIn (SwitchArm.recordsOf (t.queues.val.head?.bind (·.pfc))) p) : held y n p = held x n p := by
  unfold held
  split
  · rw [hosts]
  · rename_i kind
    rw [own, List.getElem?_set]
    split
    · rename_i eq
      subst eq
      simp only [(List.getElem?_eq_some_iff.mp old).1, ite_true, Option.bind_some, old, same kind rfl]
    · rfl

end DispatchProof.HostArm

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm

variable {H : Type} {x y : Rust}

/-- The counters of packet ids: `next_origin_seq` at a switch. `payloads` reads
    a host's `next_payload_seq`. -/
def counters (payloads : RoleState (family (Role H)) .host → Nat) : Counter (family (Role H))
  | .host, st => payloads st
  | .switch, st => st.privateState.cursor

/-- What the run fixes of a stored packet, which is all that the model image says of
    it. The CE bit is not among it, nor is a header field, because a later
    transmission may stamp it. -/
structure Facts where
  size : U64
  flow : event.FlowId
  kind : PacketKind

/-- Whether the packet goes over links. PFC frames, credit returns and stage
    notifications have lanes of their own, and a timer token stays at its LP. -/
def Facts.travels (t : Facts) : Prop := t.kind.deliveryLane = some .service

def factsOf (packet : RustTime.image.PacketDescriptor) : Facts :=
  ⟨packet.size_bytes, packet.flow, kindOf packet.kind⟩

/-- The path of a stored packet, `some none` if it needs none. A packet of a
    sprayed flow has no choice until it is injected. -/
def chosenPath (SPRAY : Bool) (x : Rust) (p : Nat) : Option (Option spray.DecodedPath) :=
  (packets x p).bind fun e => match (decodes SPRAY x e.descriptor).match with
    | .ok (some path) => some (some path)
    | .ok none => if SPRAY && sprays x.image e.descriptor then none else some none
    | _ => none

/-- A choice agrees with what the engine decodes. -/
theorem chosen_decodes {SPRAY : Bool} {p : Nat} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    {v w : Option spray.DecodedPath} (stored : packets x p = some e) (chosen : chosenPath SPRAY x p = some w)
    (decoded : decodes SPRAY x e.descriptor = ok v) : v = w := by
  simp only [chosenPath, stored, Option.bind_some, decoded, Result.match.ok] at chosen
  cases v with
  | some path => exact Option.some.inj chosen
  | none => split at chosen <;> simp_all

/-- **What the facts of a run read from a Rust state.** `net` is the run's image.
    `fits` is the condition on the size of a new packet, which the validator's
    channel check needs. -/
def reads (SPRAY : Bool) (net : RustTime.image.SimulationImage) (fits : Facts → Prop)
    (payloads : RoleState (family (Role H)) .host → Nat) :
    Reads (family (Role H)) Rust Facts (Option Hops) (Option spray.DecodedPath) where
  timers x := x.superseded_timers.val
  still x := x.image = net ∧ Choosing x ∧
    Resting (net.host_states.val.map fun s => s.generators.val) (senders x)
  mark y p := (packets y p).any fun e => e.descriptor.ecn_marked
  identity y p := (packets y p).map fun e => factsOf e.descriptor
  queued t := t.travels
  fits := fits
  chosen := chosenPath SPRAY
  stored {x p} chosen := by
    intro none
    rw [Option.map_eq_none_iff] at none
    exact chosen (by simp [chosenPath, none])
  record := held
  counter := counters payloads

/-- The descriptors of one packet at two times. A call may set the CE bit or stamp
    a header field, but it keeps what the run fixes. -/
structure Alike (d d' : RustTime.image.PacketDescriptor) : Prop where
  id : d.id = d'.id
  size : d.size_bytes = d'.size_bytes
  flow : d.flow = d'.flow
  kind : kindOf d.kind = kindOf d'.kind

theorem Alike.refl (d : RustTime.image.PacketDescriptor) : Alike d d := ⟨rfl, rfl, rfl, rfl⟩

theorem Alike.data {d d' : RustTime.image.PacketDescriptor} (alike : Alike d d') :
    RustTime.image.PacketKind.is_data d.kind = RustTime.image.PacketKind.is_data d'.kind := by
  rw [data_kind, data_kind, alike.kind]

theorem Alike.forward {d d' : RustTime.image.PacketDescriptor} (alike : Alike d d') :
    forward d.kind = HostArm.forward d'.kind := by
  unfold HostArm.forward; rw [alike.data]

theorem Alike.facts {d d' : RustTime.image.PacketDescriptor} (alike : Alike d d') : factsOf d = factsOf d' := by
  unfold factsOf; rw [alike.size, alike.flow, alike.kind]

theorem Alike.path {d d' : RustTime.image.PacketDescriptor} (alike : Alike d d') (z : Rust) :
    scalar.TransitionState.spray_decoded_data_path z d = scalar.TransitionState.spray_decoded_data_path z d' := by
  unfold scalar.TransitionState.spray_decoded_data_path
  rw [alike.data, alike.flow, alike.id]

/-- A stored packet has its own id. -/
theorem stored_id {z : Rust} (inv : StoreProof.StoreInv StoreProof.payloadOf z.packets) {p : Nat}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} (stored : packets z p = some e) :
    e.descriptor.id.val = p := by
  obtain ⟨r, look, rfl⟩ := Option.map_eq_some_iff.mp stored
  exact StoreProof.packet_store_ops.keys _ inv p r look

/-- **A stored packet keeps its chosen path**, if the call keeps the paths and
    the descriptors. -/
theorem chosen_kept {SPRAY : Bool} (net : y.image = x.image) (choosing : Choosing x) (paths : KeepsPaths x y)
    (inv : StoreProof.StoreInv StoreProof.payloadOf y.packets)
    {p : Nat} {e e' : StoreSpec.Entry RustTime.image.PacketDescriptor} (old : packets x p = some e)
    (now : packets y p = some e') (alike : Alike e'.descriptor e.descriptor) :
    chosenPath SPRAY y p = chosenPath SPRAY x p := by
  have here := stored_id inv now
  have there : StoreProof.storeMap StoreProof.payloadOf y.packets e'.descriptor.id.val ≠ none := by
    obtain ⟨r, look, _⟩ := Option.map_eq_some_iff.mp now
    rw [here, ← StoreProof.storeView_eq, look]; simp
  have same : decodes SPRAY y e'.descriptor = decodes SPRAY x e.descriptor := by
    unfold decodes; rw [paths.path choosing _ there, alike.path x]
  have static : sprays y.image e'.descriptor = sprays x.image e.descriptor := by
    unfold sprays; rw [net, alike.forward, alike.flow]
  unfold chosenPath; rw [now, old, Option.bind_some, Option.bind_some, same, static]

variable {image : SimulationImage (family (Role H))} {s : MachineState (family (Role H))} {n : NodeDescriptor}
  {e : Event} {r : TransitionResult (family (Role H)) n.kind}

/-- **`Stores` for a call that creates no packet and queues none.** It keeps the
    image, the senders, the paths and the descriptors of the stored packets. `records` is the
    field of `Stores`. A call that writes no record proves it with `fun _ _ _ => .inl rfl`. -/
theorem stores {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {payloads : RoleState (family (Role H)) .host → Nat}
    (still : (reads (H := H) SPRAY net fits payloads).still x) (same : y.image = x.image)
    (quiet : senders y = senders x) (paths : KeepsPaths x y)
    (inv : StoreProof.StoreInv StoreProof.payloadOf y.packets)
    (old : ∀ p e', packets y p = some e' → ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor)
    (grows : counters payloads (s.localState n) ≤ counters payloads r.nextState)
    (waits : ∀ p ∈ r.nextState.serviceQueue, p ∈ (s.localState n).serviceQueue)
    (records : ∀ m ∈ image.nodes, ∀ p, held y m p = held x m p ∨
      m = n ∧ (p ∈ r.nextState.wireCopies ∨ Arrives e ∧ e.payload = p) ∨
      ∃ c ∈ r.children, Arrives c ∧ c.payload = p ∧ c.target = m.id) :
    Stores image (reads SPRAY net fits payloads) x y s n e r where
  grows := grows
  kept p t now := by
    obtain ⟨e', stored, rfl⟩ := Option.map_eq_some_iff.mp now
    obtain ⟨e, before, alike⟩ := old p e' stored
    exact .inl (Option.map_eq_some_iff.mpr ⟨e, before, alike.facts.symm⟩)
  still := ⟨same.trans still.1, paths.choosing still.2.1, quiet ▸ still.2.2⟩
  chosen p w chose stored := by
    obtain ⟨t, now⟩ := Option.ne_none_iff_exists'.mp stored
    obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp now
    obtain ⟨e, before, alike⟩ := old p e' now
    exact (chosen_kept same still.2.1 paths inv before now alike).trans chose
  queued p waiting := .inl (waits p waiting)
  records := records

end DispatchProof.SwitchArm
