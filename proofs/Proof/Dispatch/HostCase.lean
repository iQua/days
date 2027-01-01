import Proof.Dispatch.HostAnswer
import Proof.Dispatch.HostArm
import Proof.Dispatch.HostLogs
import Proof.Dispatch.PacketEnd
import Proof.Dispatch.HostTimeout
import Proof.Dispatch.Inbound
import Proof.Dispatch.HostRecords
import Proof.Dispatch.Line
import Proof.Dispatch.Split

/-! # `host_remote_arrival`, one kind of packet at a time

The arm is proved one kind at a time (`HandlesCase`), because no run brings only one kind of packet to its hosts.
This file has what the kinds share. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- A node with the role of a host is a host. -/
theorem hosted_by {n : image.NodeDescriptor} (kind : NodeKind.host = (descriptor n).kind) : n.kind = .Host := by
  change _ = role n.kind at kind
  cases k : n.kind with
  | Host => rfl
  | Switch => rw [k] at kind; cases kind

/-! ## From the handler to the run

`alone` is the run-level half of every arrival that puts no packet into the queue. -/

/-- A pair keeps its flow, so the host keeps its part of the TCP ledger. -/
theorem flows_kept {gens : List image.FlowGeneratorState} {position : Nat}
    {g g' : image.FlowGeneratorState} (at' : gens[position]? = some g) (flow : g'.flow = g.flow)
    (id : event.FlowId) :
    ((gens.set position g').any fun g => decide (g.flow = id)) = gens.any fun g => decide (g.flow = id) := by
  obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  have flows : (gens.set position g').map (·.flow) = gens.map (·.flow) := by
    rw [List.map_set, flow]
    exact List.ext_getElem? fun j => by
      by_cases h : position = j
      · subst h; simp [fits]
      · simp [h]
  have := congrArg (fun l => l.any fun f => decide (f = id)) flows
  rw [List.any_map, List.any_map] at this
  exact this

/-- What the run fixes of an arriving packet: its source time and the whole packet. -/
abbrev Sent := Nat → Nat → Option Content

/-- The arrival `a` brings `packet`, as it was sent. -/
def Brings (sent : Sent) (a : Raw) (packet : RustTime.image.PacketDescriptor) : Prop :=
  ∃ time, sent a.payload.val a.target.val = some (time, packet)

theorem Brings.once {sent : Sent} {a : Raw} {p q : RustTime.image.PacketDescriptor} (one : Brings sent a p)
    (two : Brings sent a q) : p = q := by
  obtain ⟨_, one⟩ := one
  obtain ⟨_, two⟩ := two
  exact congrArg Prod.snd (Option.some.inj (one.symm.trans two))

/-- **The stored packet of an arrival is the one that was sent**, and the event has its CE bit. -/
theorem brought {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {body : Body (family (Role Kept))}
    {arm : model.TransitionHandler} {course : Course} {reached : Reached Kept}
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm body reached)
    {x : Rust} {s : MachineState (family (Role Kept))} {a : Raw} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    (there : reached x s) (pending : project fix.marks a ∈ s.pending) (kind' : a.kind = .RemoteArrival)
    (stored : packets x a.payload.val = some e) :
    Brings fix.content a e.descriptor ∧ fix.marks a = e.descriptor.ecn_marked := by
  obtain ⟨c, now, fixed, bit⟩ := run.comes there _ pending (.inl (by change kind a.kind = _; rw [kind']; rfl))
  have now : content x a.payload.val = some c := now
  simp only [content, stored, Option.bind_some] at now
  split at now
  · cases now
  · cases now; exact ⟨⟨_, fixed⟩, bit⟩

/-- **What an arrival records**: the packet that arrives, if the call says how it `ends`, and then the
    packets `joins` that enter the queue. -/
def Logged (x y : Rust) (a : Raw) (ends : Option scalar.ArrivalDisposition) (joins : List image.PacketDescriptor) : Prop :=
  ∃ e, packets x a.payload.val = some e ∧
    Completion.Wrote (ends.toList.map (.arrived e.descriptor a.key) ++ joins.map .sourced) x y

theorem Logged.then {x y z : Rust} {a : Raw} {ends : Option scalar.ArrivalDisposition} {ps qs : List image.PacketDescriptor}
    (one : Logged x y a ends ps) (two : Completion.Wrote (qs.map .sourced) y z) : Logged x z a ends (ps ++ qs) := by
  obtain ⟨e, stored, wrote⟩ := one
  exact ⟨e, stored, by rw [List.map_append, ← List.append_assoc]; exact wrote.trans two⟩

/-- **The records are those of the model's event.** `ds` are the packets that join the queue. They are new, so
    they were at no LP and had no CE bit in the model. -/
theorem Logged.books {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {body : Body (family (Role Kept))}
    {arm : model.TransitionHandler} {course : Course} {reached : Reached Kept}
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm body reached) (listed : Listed image fix.identity)
    {x y : Rust} {s : MachineState (family (Role Kept))} {a : Raw} {slot : Nat} {R N : Row Kept} {plan : Plan Kept} {echoes : Bool}
    {seq : U64} {sends : Nat} {marked : List Nat} {ds : List RustTime.image.PacketDescriptor}
    (there : reached x s) (pending : project fix.marks a ∈ s.pending) (came : a.kind = .RemoteArrival)
    (E : Seats sentBits x y slot R N plan.join echoes seq sends) (own : echoes = fix.marks a) (stays : plan.join.stays = false)
    (ids : ds.map (·.id.val) = plan.join.fresh) (new : ∀ p ∈ plan.join.fresh, p ∉ marked)
    (known : ∀ q ∈ ds, fix.identity q.id.val = some (factsOf q)) (entry : ∀ q ∈ ds, ∃ t r, packets y q.id.val = some ⟨q, t, r⟩)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (logged : Logged x y a plan.ends ds)
    (wired : ∀ e, packets x a.payload.val = some e → image.wirePacket (project fix.marks a) = copyOf a.payload.val e.descriptor)
    (drives : SwitchArm.Drives SPRAY x y a.payload ds) : Booking SPRAY image x y a (fix.marks a) marked plan := by
  obtain ⟨e, stored, wrote⟩ := logged
  refine ⟨e, ds, fun _ => ⟨stored, ?_⟩, wrote, ?_, drives⟩
  · have copy : image.wirePacket (wire a (fix.marks a)) = copyOf a.payload.val e.descriptor := wired e stored
    have bit := (brought run there pending came stored).2
    rw [bit] at copy ⊢
    simp only [arrivalRecord, copy, copyOf, Trace.descriptor, PacketIdentity.toDescriptor, factsOf]
    rw [show e.descriptor.id.val = a.payload.val from stored_id store stored]
  · refine joined_same listed (by unfold Join.own; rw [stays, ite_eq_right (by simp), List.nil_append, ids]) fun q inside => ⟨known q inside, ?_⟩
    have isNew : q.id.val ∈ plan.join.fresh := ids ▸ List.mem_map_of_mem inside
    obtain ⟨_, _, now⟩ := entry q inside
    obtain ⟨e', now', bit, _⟩ := E.enter _ (List.mem_append_left _ isNew)
    obtain rfl := Option.some.inj (now.symm.trans now')
    have bit : q.ecn_marked = (echoes && plan.join.echo.contains q.id.val) := bit
    rw [bit, own]; simp [Join.bit, Join.own, stays, new _ isNew]

/-- The arm of a remote arrival gets only remote arrivals. -/
theorem arrives {a : Raw} {k : NodeKind} (role : handler .HostRemoteArrival = (k, kind a.kind)) :
    a.kind = .RemoteArrival := by
  have same := congrArg Prod.snd role
  cases which : a.kind <;> rw [which] at same <;> first | rfl | cases same

/-- **What an arrival needs besides `InRun`.** The first two are facts about the image. -/
structure Fits (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage)
    (reached : Reached Kept) : Prop where
  arenas : ∀ k, (image.stateArena k).length = match k with
    | .host => net.host_states.val.length
    | .switch => net.switch_states.val.length
  /-- The timer of a queue pair carries its token, for RoCE and for HPCC. -/
  tokens : ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ r, g.kind = .Roce r →
    (image.packetIdentity r.pacing_timer_payload.val).kind = .rocePacingTimer
  hpcc_tokens : ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ q, g.kind = .Hpcc q →
    (image.packetIdentity q.pacing_timer_payload.val).kind = .rocePacingTimer
  /-- No two senders of a host have the same flow. -/
  lone : ∀ h ∈ net.host_states.val, (h.generators.val.map (·.flow)).Nodup

theorem Fits.filled {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
    {reached : Reached Kept} {bits : SentBits} {x : Rust} (given : Fits image net reached) (still : Still net x) :
    Filled bits image x := by
  intro k
  rw [given.arenas]
  cases k with
  | host => exact List.length_mapIdx.trans still.lengths.1
  | switch => exact List.length_mapIdx.trans still.lengths.2

/-- The host `slot` of a reached state is the host `slot` of the image, with the same fixed parts. -/
theorem Still.host_at {net : RustTime.image.SimulationImage} {x : Rust} (still : Still net x) {slot : Nat}
    {h : RustTime.image.HostState} (at' : (states x.hosts)[slot]? = some h) :
    ∃ h0, net.host_states.val[slot]? = some h0 ∧ h0.generators.val.map fixedOf = h.generators.val.map fixedOf ∧
      HostArm.planned h0.stages.val = HostArm.planned h.stages.val := by
  have gens := congrArg (·[slot]?) still.fixed
  have stages := congrArg (·[slot]?) still.planned
  simp only [senders, others, List.getElem?_map, List.getElem?_mapIdx, at', Option.map_some] at gens stages
  cases first : net.host_states.val[slot]? with
  | none => rw [first] at gens; cases gens
  | some h0 =>
  rw [first] at gens stages
  exact ⟨h0, rfl, (Option.some.inj gens).symm, (Option.some.inj stages).symm⟩

/-- The senders keep their flows, so no two senders of a reached host have the same one. -/
theorem Fits.distinct {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
    {reached : Reached Kept} {x : Rust} (given : Fits image net reached) (still : Still net x)
    {h : RustTime.image.HostState} (host : h ∈ states x.hosts) : (h.generators.val.map (·.flow)).Nodup := by
  have here : h.generators.val.map fixedOf ∈ (senders x).map (·.map fixedOf) :=
    List.mem_map_of_mem (List.mem_map_of_mem (f := fun h : RustTime.image.HostState => h.generators.val) host)
  rw [still.fixed] at here
  obtain ⟨h0, first, same⟩ := List.mem_map.mp here
  have flows : ∀ l : List RustTime.image.FlowGeneratorState, l.map (·.flow) = (l.map fixedOf).map Prod.fst := by
    intro l; rw [List.map_map]; rfl
  rw [flows, ← same, ← flows]
  exact given.lone h0 first

/-- A pair keeps its token, so this holds in a reached state too. -/
theorem Fits.token {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
    {reached : Reached Kept} {x : Rust} (given : Fits image net reached) (still : Still net x)
    {h : RustTime.image.HostState} (host : h ∈ states x.hosts) {g : RustTime.image.FlowGeneratorState}
    (sender : g ∈ h.generators.val) {r : RustTime.image.RoceGenerator} (roce : g.kind = .Roce r) :
    (image.packetIdentity r.pacing_timer_payload.val).kind = .rocePacingTimer := by
  have here : h.generators.val.map fixedOf ∈ (senders x).map (·.map fixedOf) :=
    List.mem_map_of_mem (List.mem_map_of_mem (f := fun h : RustTime.image.HostState => h.generators.val) host)
  rw [still.fixed] at here
  obtain ⟨h0, first, same⟩ := List.mem_map.mp here
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := same ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, roce] at eq
  cases old : g0.kind <;> rw [old] at eq <;> first | cases eq; done | skip
  rw [← (Transport.roce.inj eq).1]
  exact given.tokens h0 first g0 there _ old

/-- The end of one packet changes no other packet. -/
theorem drop_other {m m' : Nat → Option (StoreSpec.Entry RustTime.image.PacketDescriptor)} {p q : Nat} {b : Bool}
    (drops : StoreSpec.drop m q b = .ok m') (other : p ≠ q) : m' p = m p := by
  unfold StoreSpec.drop at drops
  cases was : m q with
  | none => rw [was] at drops; cases drops
  | some e =>
    rw [was] at drops
    rw [← Except.ok.inj drops]
    unfold StoreSpec.settle StoreSpec.Map.erase StoreSpec.Map.put
    split <;> simp [other]

/-- A fact about the senders of each host, at one host. -/
theorem at_host {P} {x : Rust} (each : Each P x) {slot : Nat} {s : image.HostState}
    (host : (states x.hosts)[slot]? = some s) : P s.generators.val
      ⟨s.roce_selective, (indices x.hosts)[slot]?.map fun i => i.index.generators_by_flow, receiversOf s, s.stages.val,
        (indices x.hosts)[slot]?.map fun i => i.index.stage_views,
        (indices x.hosts)[slot]?.map fun i => i.index.receivers_by_flow, s.next_payload_seq.val,
        waitingOf s.pfc, turnsOf s.generators.val.length s.pfc, scores s.tcp_receivers⟩ :=
  each.at' (slot := slot) (by unfold senders; rw [List.getElem?_map, host]; rfl)
    (by unfold others; rw [List.getElem?_mapIdx, host]; rfl)

/-- **The index of a host finds the TCP receiver of the flow that it is asked for.** -/
theorem receiver_named {net : image.SimulationImage} {x : Rust} (still : Still net x) {slot : Nat} {s : image.HostState}
    {i : stage_index.HostStageSlot} {flow : event.FlowId} {position : Usize} {r : image.TcpReceiverState}
    (host : (states x.hosts)[slot]? = some s) (index : (indices x.hosts)[slot]? = some i)
    (first : stage_index.HostStageIndex.first_receiver i.index flow = ok (some position, i.index))
    (here : (tcpRows s.tcp_receivers).val[position.val]? = some r) : r.flow = flow := by
  unfold stage_index.HostStageIndex.first_receiver at first
  obtain ⟨o, look, first⟩ := bound first
  obtain ⟨_, _, first⟩ := bound first
  obtain rfl := (Prod.mk.inj (same first)).1
  exact at_host still.heard host (by rw [index]; rfl) look here

/-- **A new packet, which `fits`, ends at a packet boundary of its flow.** -/
def Bounded (net : image.SimulationImage) (fits : SwitchArm.Facts → Prop) : Prop :=
  ∀ t, fits t → ∀ n, t.edge = some n → Edged net t.flow n

/-- A boundary of the flow is one of its sender in every reached state, because the sender
    keeps its packet size and its bytes in all. -/
theorem edge_here {net : image.SimulationImage} {x : Rust} (still : Still net x) {h : image.HostState}
    (host : h ∈ states x.hosts) {g : image.FlowGeneratorState} (sender : g ∈ h.generators.val) {n size total : Nat}
    (edged : Edged net g.flow n) (here : grid g = some (size, total)) : Edge size total n := by
  have row : h.generators.val.map fixedOf ∈ (senders x).map (·.map fixedOf) :=
    List.mem_map_of_mem (List.mem_map_of_mem (f := fun h : image.HostState => h.generators.val) host)
  rw [still.fixed] at row
  obtain ⟨h0, first, same⟩ := List.mem_map.mp row
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := same ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  refine (edged h0 first g0 there (congrArg Prod.fst eq)).1 size total (Eq.trans ?_ here)
  have eq := congrArg Prod.snd eq
  unfold grid
  simp only [fixedOf] at eq
  cases old : g0.kind <;> cases now : g.kind <;> rw [old, now] at eq <;>
    first | rfl | (cases eq; done) | (simp at eq; simp [eq])

/-- **A stored packet ends at a packet boundary of its flow.** It is one of the image, or the
    run made it and then it `fits`. A cut packet has no end of its own (`whole`). -/
theorem edged_here {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {body : Body (family (Role Kept))}
    {arm : model.TransitionHandler} {course : Course} {reached : Reached Kept}
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm body reached) (bounded : Bounded net fits)
    {x : Rust} {s : MachineState (family (Role Kept))} (there : reached x s) {p : Nat}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} (stored : packets x p = some e) {n : Nat}
    (whole : kindOf e.descriptor.kind ≠ .roceTrimmed) (ends : (factsOf e.descriptor).edge = some n) : Edged net e.descriptor.flow n := by
  have own : (factsOf e.descriptor).original net = factsOf e.descriptor := Facts.intact whole
  have ends' : ((factsOf e.descriptor).original net).edge = some n := by rw [own]; exact ends
  have flow : ((factsOf e.descriptor).original net).flow = e.descriptor.flow := by rw [own]; rfl
  exact flow ▸ (run.fits there p ((factsOf e.descriptor).original net) (by change (packets x p).map _ = _; rw [stored]; rfl)).elim
    (fun given => given.2 n ends') fun fresh => bounded _ fresh n ends'

/-- The search of an arm finds a sender of the flow. -/
theorem found_flow {x : Rust} {net : image.SimulationImage} (still : Still net x) {slot : Nat} {s : image.HostState}
    {i : stage_index.HostStageSlot} {flow : event.FlowId} {position : Usize} {g : image.FlowGeneratorState}
    (host : (states x.hosts)[slot]? = some s) (index : (indices x.hosts)[slot]? = some i)
    (first : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index))
    (generator : s.generators.val[position.val]? = some g) : g.flow = flow :=
  at_host still.finds host (by rw [index]; rfl) (first_position_of first) generator

/-- The private state of a host whose queue and records stay. -/
theorem rest_of {indices : List stage_index.HostStageSlot} {ledger : Ledger} {net : image.SimulationImage}
    {slot : Nat} {s s' : image.HostState} (queue : s'.queue = s.queue) (records : recordsOf s'.pfc = recordsOf s.pfc)
    (flows : ∀ id, (s'.generators.val.any fun g => decide (g.flow = id)) =
      s.generators.val.any fun g => decide (g.flow = id))
    (options : optionsOf s'.tcp_receivers = optionsOf s.tcp_receivers := by rfl)
    (bitmaps : bitmapsOf s'.swift_receivers = bitmapsOf s.swift_receivers := by rfl) :
    (row sentBits indices ledger net slot s').rest =
      { (row sentBits indices ledger net slot s).rest with state := erase s' } := by
  simp only [row, queue, records, flows, options, bitmaps]

/-- The receivers of a host do not depend on what the row leaves out. -/
@[simp] theorem receivers_erased (s : image.HostState) : receiversOf (erase s) = receiversOf s := by
  simp only [receiversOf, erase, tcpRows_withoutOptions, swiftRows_withoutBitmaps, falconReceivers_withoutBitmaps]

/-- **A call that rewrites one sender of the host.** -/
theorem renewed_one {sentBits : SentBits} {indices indices' : List stage_index.HostStageSlot} {ledger ledger' : Ledger}
    {net net' : image.SimulationImage} {slot : Nat} {s s' : image.HostState} {position : Usize}
    {g g' : image.FlowGeneratorState} (at' : s.generators.val[position.val]? = some g)
    (write : s'.generators = s.generators.set position g') (sel : s'.roce_selective = s.roce_selective)
    (fixed : fixedOf g' = fixedOf g) (idle : Idle g → Idle g')
    (counted : Counted s.roce_selective g → Counted s.roce_selective g')
    (receivers : receiversOf s' = receiversOf s)
    (keeps : ∀ t, g.kind = .Tcp t → TcpKept (scores s.tcp_receivers) net.nodes.val.length s.next_payload_seq.val s'.next_payload_seq.val g g')
    (card : Carded (row sentBits indices ledger net slot s).rest (row sentBits indices' ledger' net' slot s').rest)
    (boarded : Boarded s.generators.val (scores s.tcp_receivers) → Boarded s'.generators.val (scores s'.tcp_receivers))
    (stages : Progress s.stages.val s'.stages.val := by rfl) (finds : tableAt indices' slot = tableAt indices slot := by rfl)
    (indexed : Agreeing (row sentBits indices ledger net slot s).rest (row sentBits indices' ledger' net' slot s').rest := by exact .still rfl rfl)
    (tickers : tickersOf (scores s'.tcp_receivers) = tickersOf (scores s.tcp_receivers) := by rfl)
    (sacks : (scores s'.tcp_receivers).isSome = (scores s.tcp_receivers).isSome := by rfl) :
    Renewed (row sentBits indices ledger net slot s).rest (row sentBits indices' ledger' net' slot s').rest := by
  have list : s'.generators.val = s.generators.val.set position.val g' := by rw [write]; simp
  obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp at'
  refine .sends (fun i g0 old done => ?_) (fun all g0 mem => ?_) ?_ (congrArg recorded sel) finds
    (by change receiversOf (erase s') = receiversOf (erase s); rw [receivers_erased, receivers_erased, receivers])
    (fun i g0 g1 old now tcp => ?_) card (by simpa only [row, erase, scores_withoutOptions] using boarded) stages indexed
    (by simpa only [row, erase, scores_withoutOptions] using tickers)
    (by simpa only [row, erase, scores_withoutOptions] using sacks)
  · change s.generators.val[i]? = some g0 at old
    change ∃ g1 : image.FlowGeneratorState, s'.generators.val[i]? = some g1 ∧ _
    rw [list]
    by_cases eq : position.val = i
    · subst eq
      obtain rfl := Option.some.inj (at'.symm.trans old)
      exact ⟨g', List.getElem?_set_self inside, congrArg Prod.fst fixed, idle done⟩
    · exact ⟨g0, by rw [List.getElem?_set_ne eq]; exact old, rfl, done⟩
  · change g0 ∈ s'.generators.val at mem
    change Counted s'.roce_selective g0
    rw [list] at mem
    rw [sel]
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact all g0 old
    · exact counted (all g (here ▸ List.getElem_mem inside))
  · change s'.generators.val.map fixedOf = s.generators.val.map fixedOf
    rw [list, List.map_set, fixed]
    refine List.ext_getElem? fun j => ?_
    by_cases eq : position.val = j
    · subst eq; simp [inside, here]
    · simp [eq]
  · change s.generators.val[i]? = some g0 at old
    change s'.generators.val[i]? = some g1 at now
    rw [list] at now
    by_cases eq : position.val = i
    · subst eq
      obtain rfl := Option.some.inj (at'.symm.trans old)
      obtain rfl := Option.some.inj ((List.getElem?_set_self inside).symm.trans now)
      simp only [row, erase, scores_withoutOptions]
      exact tcp.elim fun t kind => keeps t kind
    · rw [List.getElem?_set_ne eq] at now
      obtain rfl := Option.some.inj (old.symm.trans now)
      exact .same

/-- A call that rewrites one sender leaves the card alone if the sender has the same place there. -/
theorem carded_one {sentBits : SentBits} {indices indices' : List stage_index.HostStageSlot} {ledger ledger' : Ledger}
    {net net' : image.SimulationImage} {slot : Nat} {s s' : image.HostState} {position : Usize}
    {g g' : image.FlowGeneratorState} (at' : s.generators.val[position.val]? = some g)
    (write : s'.generators = s.generators.set position g') (same : standing g' = standing g)
    (port : waitingOf s'.pfc = waitingOf s.pfc ∧ ∀ n, turnsOf n s'.pfc = turnsOf n s.pfc := by exact ⟨rfl, fun _ => rfl⟩) :
    Carded (row sentBits indices ledger net slot s).rest (row sentBits indices' ledger' net' slot s').rest :=
  .still (by change s'.generators.val.map standing = s.generators.val.map standing
             rw [write, alloc.vec.Vec.set_val_eq]; exact set_view at' standing same)
    ((waiting_unrecorded _).trans (port.1.trans (waiting_unrecorded _).symm))
    fun n round => (turns_unrecorded n _).trans ((port.2 n).trans ((turns_unrecorded n _).symm.trans round))

/-- What a call keeps that writes no sender, of the selective records: the senders, and the
    flow and the ACK size of each receiver. -/
def senderSide (selective : Option roce_selective.HostSelectiveRoceState) :
    Option (Slice roce_selective.RoceSelectiveSenderState) × Option (List event.FlowId × List (event.FlowId × U64)) :=
  (selective.map (·.senders), recorded selective)

/-- Only the recovery rows matter to the counts. The controller of a flow may change. -/
theorem Counted.of_search {sel sel' : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    (look : scalar.selective.find_sender sel' g.flow = scalar.selective.find_sender sel g.flow)
    (counted : Counted sel g) : Counted sel' g := by
  unfold Counted at counted ⊢
  cases kind : g.kind <;> rw [kind] at counted <;> try exact counted
  refine ⟨fun back run => ?_, fun ⟨s, c⟩ back run => ?_⟩
  · obtain ⟨back', run⟩ := mut_found (look.symm.trans (found_of_mut run))
    exact counted.1 back' run
  · obtain ⟨back', run⟩ := mut_found (look.symm.trans (found_of_mut run))
    exact counted.2 (s, controlFor sel g.flow) back' run

theorem Counted.heard {selective selective' : Option roce_selective.HostSelectiveRoceState}
    {g : image.FlowGeneratorState} (same : HostArm.senderSide selective' = HostArm.senderSide selective) (counted : Counted selective g) :
    Counted selective' g := by
  refine counted.of_search ?_
  have eq : selective'.map (·.senders) = selective.map (·.senders) := congrArg Prod.fst same
  cases selective <;> cases selective' <;> simp only [Option.map, Option.some.injEq, reduceCtorEq] at eq
  · rfl
  · unfold roce_selective.HostSelectiveRoceState.senders at eq
    simp only [scalar.selective.find_sender, SelectiveProof.deref_refines, bind_ok, eq]

/-- **What a call owes that writes no sender**: the receivers still expect packet
    boundaries, and they keep their flows and the sizes of their replies. The stage records
    may count progress. -/
structure Reception (net : image.SimulationImage) (s s' : image.HostState) : Prop where
  senders : s'.generators = s.generators
  selective : senderSide s'.roce_selective = senderSide s.roce_selective
  received : (∀ r ∈ (receiversOf s).roce, Edged net r.flow r.expected_psn.val) →
    ∀ r ∈ (receiversOf s').roce, Edged net r.flow r.expected_psn.val
  replies : (receiversOf s').fixed = (receiversOf s).fixed
  stages : Progress s.stages.val s'.stages.val := by rfl
  /-- The scoreboards of the senders stay. -/
  boards : scores s'.tcp_receivers = scores s.tcp_receivers := by rfl
  /-- The card has the same senders. -/
  card : waitingOf s'.pfc = waitingOf s.pfc ∧ ∀ n, turnsOf n s'.pfc = turnsOf n s.pfc := by exact ⟨rfl, fun _ => rfl⟩

/-- A call that writes no receiver either. -/
theorem Reception.same {net : image.SimulationImage} {s s' : image.HostState} (senders : s'.generators = s.generators)
    (selective : s'.roce_selective = s.roce_selective) (receivers : receiversOf s' = receiversOf s)
    (stages : Progress s.stages.val s'.stages.val := by rfl)
    (boards : scores s'.tcp_receivers = scores s.tcp_receivers := by rfl)
    (card : waitingOf s'.pfc = waitingOf s.pfc ∧ ∀ n, turnsOf n s'.pfc = turnsOf n s.pfc := by exact ⟨rfl, fun _ => rfl⟩) :
    Reception net s s' :=
  ⟨senders, congrArg senderSide selective, by rw [receivers]; exact id, by rw [receivers], stages, boards, card⟩

theorem Reception.renewed {sentBits : SentBits} {indices indices' : List stage_index.HostStageSlot} {ledger ledger' : Ledger}
    {net net' : image.SimulationImage} {slot : Nat} {s s' : image.HostState} (own : Reception net s s')
    (finds : tableAt indices' slot = tableAt indices slot := by rfl)
    (indexed : Agreeing (row sentBits indices ledger net slot s).rest (row sentBits indices' ledger' net' slot s').rest := by exact .still rfl rfl) :
    Renewed (row sentBits indices ledger net slot s).rest (row sentBits indices' ledger' net' slot s').rest where
  rests _ g there idle := ⟨g, (congrArg (·.val[_]?) own.senders).trans there, rfl, idle⟩
  counted all := by
    change ∀ g ∈ s'.generators.val, Counted s'.roce_selective g
    rw [own.senders]
    exact fun g mem => (all g mem).heard own.selective
  attended := .still (congrArg (·.val.map standing) own.senders)
    ((waiting_unrecorded _).trans (own.card.1.trans (waiting_unrecorded _).symm))
    fun n round => (turns_unrecorded n _).trans ((own.card.2 n).trans ((turns_unrecorded n _).symm.trans round))
  boarded := by
    change Boarded s.generators.val (scores (withoutOptions s.tcp_receivers)) → Boarded s'.generators.val (scores (withoutOptions s'.tcp_receivers))
    rw [scores_withoutOptions, scores_withoutOptions, own.senders, own.boards]; exact id
  fixed := congrArg (·.val.map fixedOf) own.senders
  records := congrArg Prod.snd own.selective
  planned := own.stages.planned
  sacks := by
    change (scores (withoutOptions s'.tcp_receivers)).isSome = (scores (withoutOptions s.tcp_receivers)).isSome
    rw [scores_withoutOptions, scores_withoutOptions, own.boards]
  tickers := by
    change tickersOf (scores (withoutOptions s'.tcp_receivers)) = tickersOf (scores (withoutOptions s.tcp_receivers))
    rw [scores_withoutOptions, scores_withoutOptions, own.boards]
  unreleased := by
    change Unreleased (scores (withoutOptions s.tcp_receivers)) _ _ → Unreleased (scores (withoutOptions s'.tcp_receivers)) s'.generators.val s'.stages.val
    rw [scores_withoutOptions, scores_withoutOptions, own.senders, own.boards]
    exact fun old => old.progress own.stages
  table := finds
  indexed := indexed
  received := by
    change (∀ r ∈ (receiversOf (erase s)).roce, _) → ∀ r ∈ (receiversOf (erase s')).roce, _
    rw [receivers_erased, receivers_erased]; exact own.received
  replies := by
    change (receiversOf (erase s')).fixed = (receiversOf (erase s)).fixed
    rw [receivers_erased, receivers_erased]; exact own.replies
  issued grows := by
    change _ → ∀ g ∈ s'.generators.val, _
    rw [own.senders]
    exact fun old g inside => (old g inside).later grows

/-- The flows of the senders stay, so the host keeps its part of the TCP ledger. -/
theorem flows_of {s s' : image.HostState} {position : Usize} {g g' : image.FlowGeneratorState}
    (at' : s.generators.val[position.val]? = some g) (write : s'.generators = s.generators.set position g')
    (flow : g'.flow = g.flow) (id : event.FlowId) :
    (s'.generators.val.any fun g => decide (g.flow = id)) = s.generators.val.any fun g => decide (g.flow = id) := by
  have := flows_kept at' flow id
  rw [write]; simpa using this

/-- **What a call did that took a packet and queued none.** `s` becomes `s'` at one host.
    The other fields of the port stay. `ops` are the timers that it sent. `mark` is the new
    stage index of the host, if the call changed it. -/
structure Alone (sentBits : SentBits) (x y : Rust) (slot : Nat) (a : Raw) (s s' : image.HostState)
    (ops : List scalar.ChildEmission) (mark : Option stage_index.HostStageSlot := none) : Prop where
  host : (states x.hosts)[slot]? = some s
  hosts : states y.hosts = (states x.hosts).set slot s'
  slots : layout y.hosts = relaid x.hosts slot mark
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = none
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  flag : y.has_selective_roce = x.has_selective_roce
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) a.payload.val false = .ok (packets y)
  paths : KeepsPaths x y
  lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p
  records : recordsOf s'.pfc = recordsOf s.pfc
  /-- The call may take the SACK blocks of the packet that arrives. -/
  options : ∀ p, p ≠ a.payload.val → replyIn (optionsOf s'.tcp_receivers) p = replyIn (optionsOf s.tcp_receivers) p
  bitmaps : ∀ p, p ≠ a.payload.val → replyIn (bitmapsOf s'.swift_receivers) p = replyIn (bitmapsOf s.swift_receivers) p
  grows : s.next_payload_seq.val ≤ s'.next_payload_seq.val
  waits : s'.queue.contents = s.queue.contents
  busy : s'.in_service = s.in_service
  departed : s'.departed_packets = s.departed_packets
  /-- Nothing of the port changes but the private state and the cursor. -/
  port : ∀ tcp net, ∃ rest, row sentBits (reindexed x.hosts slot mark) tcp net slot s' =
    { row sentBits (indices x.hosts) tcp net slot s with
      cursor := s.next_origin_seq.val + ops.length, rest := rest }

/-- The store after the packets `later` enter. -/
def added (m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)) (a : Raw) (later : List image.PacketDescriptor) :
    StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor) := fun p =>
  match later.find? fun r => r.id.val == p with
  | some r => some ⟨r, some a.key.time_ns.val, ⟨0, false⟩⟩
  | none => m p

theorem added_other {m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)} {a : Raw} {later : List image.PacketDescriptor} {p : Nat}
    (aside : p ∉ later.map (·.id.val)) : added m a later p = m p := by
  unfold added
  rw [List.find?_eq_none.mpr fun r is eq => aside (List.mem_map.mpr ⟨r, is, by simpa using eq⟩)]

theorem added_new {m : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)} {a : Raw} {later : List image.PacketDescriptor}
    {r : image.PacketDescriptor} (once : (later.map (·.id.val)).Nodup) (is : r ∈ later) :
    added m a later r.id.val = some ⟨r, some a.key.time_ns.val, ⟨0, false⟩⟩ := by
  unfold added
  cases found : later.find? fun q => q.id.val == r.id.val with
  | none => exact absurd (List.find?_eq_none.mp found r is) (by simp)
  | some q =>
    have same : q.id.val = r.id.val := by simpa using List.find?_some found
    obtain rfl := List.inj_on_of_nodup_map once (List.mem_of_find?_eq_some found) is same
    rfl

/-- The store after the arriving packet ends and the answer, if there is one, enters. The
    packets `later` belong to new timers, and enter as well. -/
def Stocked (x y : Rust) (a : Raw) (reply : Option image.PacketDescriptor)
    (later : List image.PacketDescriptor := []) : Prop :=
  ∃ m, StoreSpec.drop (packets x) a.payload.val false = .ok m ∧ (∀ r ∈ later, m r.id.val = none) ∧
    match reply with
    | none => packets y = added m a later
    | some r => m r.id.val = none ∧ packets y = added (m.put r.id.val ⟨r, some a.key.time_ns.val, ⟨0, false⟩⟩) a later

/-- The queue after the answer, if there is one, takes its place in the source order. -/
def Lined (y : Rust) (a : Raw) (reply : Option image.PacketDescriptor) (q q' : List event.PayloadId) : Prop :=
  match reply with
  | none => q' = q
  | some r => q' = SourceTick.placed (fun p => StoreProof.storeView y.packets p.val) r a.key.time_ns q

/-- **What a call did that took a packet and queued at most one answer.** `s` becomes `s'`
    at one host. The packet in service stays. `mark` is the new stage index of the host, if the
    call changed it. -/
structure Answering (x y : Rust) (slot : Nat) (a : Raw) (s s' : image.HostState)
    (reply : Option image.PacketDescriptor) (ops : List scalar.ChildEmission)
    (mark : Option stage_index.HostStageSlot := none) (later : List image.PacketDescriptor := []) : Prop where
  host : (states x.hosts)[slot]? = some s
  hosts : states y.hosts = (states x.hosts).set slot s'
  slots : layout y.hosts = relaid x.hosts slot mark
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = none
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  flag : y.has_selective_roce = x.has_selective_roce
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  stock : Stocked x y a reply later
  lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p
  queue : Lined y a reply s.queue.contents s'.queue.contents
  /-- Only the answer may get a path choice, and only from the packet that ended (`Echoes`). -/
  paths : KeepsPaths x y (fun p => ∃ r, reply = some r ∧ p = r.id ∧ Echoes x a.payload r)
  grows : s.next_payload_seq.val ≤ s'.next_payload_seq.val
  busy : s'.in_service = s.in_service
  departed : s'.departed_packets = s.departed_packets
  cursor : s'.next_origin_seq.val = s.next_origin_seq.val + ops.length

/-- The queue of the host and what its packets show, after the answer. -/
def queueAfter {sentBits : SentBits} (x : Rust) (slot : Nat) (a : Raw) (s : image.HostState)
    (reply : Option image.PacketDescriptor) : List Nat × List Seen :=
  let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s
  line a.key.time_ns (R.queue, R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen) reply.toList

/-- The new packet that a timer among the rows brings later. -/
def bringsOf (later : List Nat) (r : Recorded) : Option Nat :=
  match r.event.kind with
  | .PacingTimer => if r.event.payload.val ∈ later then some r.event.payload.val else none
  | _ => none

theorem bringsOf_nil (r : Recorded) : bringsOf [] r = none := by
  unfold bringsOf; split <;> simp

/-- A packet that is not stored has no saved length. -/
theorem saved_absent {x : Rust} {p : Nat} (absent : packets x p = none) : saved x.packets p = 0#u32 := by
  unfold saved
  rw [show StoreProof.storeView x.packets p = none from Option.map_eq_none_iff.mp absent]
  rfl

/-- A packet that is whole does not end as a header. -/
theorem untrimmed {x : Rust} {p : Nat} {e : StoreSpec.Entry image.PacketDescriptor} {ends : Option scalar.ArrivalDisposition}
    (stored : packets x p = some e) (plain : kindOf e.descriptor.kind ≠ .roceTrimmed) (other : ends ≠ some .Trimmed) :
    ∀ e', packets x p = some e' → (ends = some .Trimmed ↔ kindOf e'.descriptor.kind = .roceTrimmed) := by
  intro e' stored'
  obtain rfl := Option.some.inj (stored.symm.trans stored')
  exact ⟨fun is => absurd is other, fun is => absurd is plain⟩

/-- **The run-level half of an arrival that queues at most one answer.** `does` is the
    protocol, on the host's row before the call. `echoes` says that the answer carries the
    CE bit of the event. `later` are the new packets of timers that the call sets. -/
theorem answering {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler} {SPRAY : Bool}
    {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup) (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {s s' : RustTime.image.HostState} {ops : List scalar.ChildEmission}
    {reply : Option RustTime.image.PacketDescriptor} {echoes : Bool} {mark : Option stage_index.HostStageSlot}
    {later : List RustTime.image.PacketDescriptor}
    {rows : List Recorded} {cursor : U64} {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer} {ends : Option scalar.ArrivalDisposition}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Answering x shown n.state_slot.val a s s' reply ops mark later) (empty : blank.val = [])
    (batch : Batch a s.next_origin_seq blank rows cursor children)
    (wires : rows.map Recorded.wire = emits a s.next_origin_seq.val ops)
    (rings : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧ (row.event.kind = .TxReady ∨
      row.event.kind = .PacingTimer ∧ ((image.packetIdentity row.event.payload.val).kind = .rocePacingTimer ∨
          Deferred (image.packetIdentity row.event.payload.val).kind ∧ row.event.payload.val ∈ later.map (·.id.val)) ∨
        row.event.kind = .RetransmissionTimeout))
    (renewed : Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest)
    (request : Request req (wire a (fix.marks a)) timer)
    (released : shown.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (releases : ∀ {seq rows req r}, r.supersededTimer = timer →
      Replied image replies arm (descriptor n) a (fix.marks a) (before.localState (descriptor n)) seq rows req r →
      FeedbackTimerEffect image (descriptor n) (project fix.marks a) (before.localState (descriptor n)) r)
    (minted : ∀ r ∈ reply, r.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧
      r.id.val / image.nodes.length < s'.next_payload_seq.val)
    (paths : ∀ r ∈ reply, HasPath SPRAY x shown r)
    (sound : ∀ r ∈ reply, r.ecn_marked = (fix.marks a && echoes) ∧ kindOf r.kind = .feedback ∧ fits (factsOf r) ∧
      a.target.val ∈ course r.id.val)
    (echo : echoes = true → ∀ r ∈ reply, (image.packetIdentity a.payload.val).kind = .data ∧
      (image.packetIdentity r.id.val).kind = .feedback ∧
      (image.packetIdentity r.id.val).flow = (image.packetIdentity a.payload.val).flow)
    (records : ∀ m ∈ image.nodes, ∀ p, HostArm.held shown m p = HostArm.held x m p ∨
      m = descriptor n ∧ (p ∈ (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').queue ++
        (s.in_service.map (·.val)).toList ∨ Arrives (wire a (fix.marks a)) ∧ a.payload.val = p))
    (does : let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
      let N := row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s'
      let l := queueAfter (sentBits := sentBits) x n.state_slot.val a s reply
      let new := reply.toList.map (·.id.val)
      replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a
        { rest := N.rest, wake := N.wake, waiting := l.2
          join := ⟨false, new, later.map (·.id.val), if echoes then new else [], l.1⟩, ops := ops, ends := ends } timer)
    (starts : ∀ r ∈ later, r.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧
      r.id.val / image.nodes.length < s'.next_payload_seq.val ∧ r.ecn_marked = false ∧ fits (factsOf r) ∧
      (r.kind = .Data ∨ r.kind = .StageNotify) ∧ a.target.val ∈ course r.id.val := by simp)
    (once : (later.map (·.id.val)).Nodup ∧ ∀ r ∈ reply, r.id.val ∉ later.map (·.id.val) := by simp)
    (brings : rows.filterMap (bringsOf (later.map (·.id.val))) = later.map (·.id.val) := by simp [bringsOf_nil])
    (logged : Logged x shown a ends reply.toList)
    (now : ∀ o ∈ ops, o.kind = .TxReady → o.time_ns = a.key.time_ns)
    (names : ∀ o ∈ ops, o.kind = .TxReady →
      o.payload.val ∈ s'.queue.contents.map (·.val) ∨ (image.packetIdentity o.payload.val).kind ≠ .data)
    (trimmed : ∀ e, packets x a.payload.val = some e → (ends = some .Trimmed ↔ kindOf e.descriptor.kind = .roceTrimmed))
    (silent : ends = some .Trimmed → echoes = false) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  obtain ⟨_, range, real, fine, sound', on, ticking, issued, lining, there⟩ := sync.valid
  have next := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have pending := fun {r : TransitionResult (family (Role Kept)) (descriptor n).kind}
      (same : r.supersededTimer = timer) => run.released (r := r) there ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
    (req := req) (by change shown.superseded_timers.val = _; rw [released, show x.superseded_timers.val = [] from sync.valid.1]; rfl)
    (same ▸ request)
  have makes := run.made there ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have cuts := run.cuts there ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .RemoteArrival := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  let mid : NodeDescriptor := ⟨id, .host, n.state_slot.val⟩
  let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
  let N := row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s'
  have old : (hosts sentBits x)[n.state_slot.val]? = some R := by
    rw [hosts, List.getElem?_mapIdx, F.host]; rfl
  have state : ∀ m ∈ image.nodes, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]?.map
      (decode (R := Role Kept) ((hostStorage sentBits).table x)) = some (before.localState m) := by
    intro m declared
    have := sync.arena m declared
    change (((hostStorage sentBits).rows x m.kind).map _)[m.stateSlot]? = _ at this
    rwa [List.getElem?_map] at this
  have here : before.localState mid = decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R := by
    have := state mid mem
    change (hosts sentBits x)[n.state_slot.val]?.map _ = _ at this
    rw [old] at this
    exact (Option.some.inj this).symm
  -- The copy that arrives is the stored packet.
  have wired : ∀ e, packets x a.payload.val = some e → image.wirePacket (project fix.marks a) = copyOf a.payload.val e.descriptor :=
    fun e stored => lining.2.physical stored (cuts.state.flying _ cuts.pending (.inl (by change kind a.kind = _; rw [kindA]; rfl)))
      (listed.packet (run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)))
  obtain ⟨m, drops, clear, enters⟩ := F.stock
  have came : Arrives (project fix.marks a) := .inl (by change kind a.kind = _; rw [kindA]; rfl)
  have gone := PacketEnd.ended (e := project fix.marks a) real state on live.1 came drops
  -- A new packet has a new id. So it was not stored, and it is not the packet that ends.
  let made := reply.toList ++ later
  have issue : ∀ r ∈ made, r.id.val % image.nodes.length = a.target.val ∧
      s.next_payload_seq.val ≤ r.id.val / image.nodes.length ∧
      r.id.val / image.nodes.length < s'.next_payload_seq.val := by
    intro r inside
    rcases List.mem_append.mp inside with inside | inside
    · exact minted r (by simpa using inside)
    · obtain ⟨home, low, high, _⟩ := starts r inside; exact ⟨home, low, high⟩
  have fresh : ∀ r ∈ made, packets x r.id.val = none ∧ r.id.val ≠ a.payload.val := by
    intro r inside
    obtain ⟨home, low, _⟩ := issue r inside
    have differs : r.id.val ≠ a.payload.val := fun eq => by
      have below : r.id.val / image.nodes.length < counters payloads (before.localState mid) :=
        issued.flying _ live.1 came mid mem (by rw [show mid.id = a.target.val from owner, ← home, eq]; rfl) |>
          (eq ▸ ·)
      rw [here] at below
      exact absurd below (Nat.not_lt.mpr low)
    refine ⟨?_, differs⟩
    refine (drop_other drops differs).symm.trans ?_
    rcases List.mem_append.mp inside with inside | inside
    · cases reply with
      | none => simp at inside
      | some q => obtain rfl : r = q := by simpa using inside
                  exact enters.1
    · exact clear r inside
  let new := reply.toList.map (·.id.val)
  let every := new ++ later.map (·.id.val)
  have mine : ∀ {p}, p ∈ new ↔ ∃ r ∈ reply, r.id.val = p := by intro p; cases reply <;> simp [new, eq_comm]
  have all : ∀ {p}, p ∈ every ↔ ∃ r ∈ made, r.id.val = p := by
    intro p; simp only [every, made, List.mem_append, List.mem_map, new]
    exact ⟨fun h => h.elim (fun ⟨r, is, eq⟩ => ⟨r, .inl is, eq⟩) fun ⟨r, is, eq⟩ => ⟨r, .inr is, eq⟩,
      fun ⟨r, is, eq⟩ => is.elim (fun is => .inl ⟨r, is, eq⟩) fun is => .inr ⟨r, is, eq⟩⟩
  -- An older packet has the entry that the end of the arriving packet left.
  have stay : ∀ p, p ∉ every → packets shown p = m p := by
    intro p other
    have aside : p ∉ later.map (·.id.val) := fun is => other (List.mem_append_right _ is)
    cases reply with
    | none => exact (congrFun enters p).trans (added_other aside)
    | some r =>
      rw [enters.2, added_other aside, StoreSpec.Map.put,
        if_neg fun eq => other (List.mem_append_left _ (mine.mpr ⟨r, rfl, eq.symm⟩))]
  have entry : ∀ r ∈ made, packets shown r.id.val = some ⟨r, some a.key.time_ns.val, ⟨0, false⟩⟩ := by
    intro r inside
    rcases List.mem_append.mp inside with isReply | isLater
    · cases reply with
      | none => simp at isReply
      | some q =>
        obtain rfl : r = q := by simpa using isReply
        rw [enters.2, added_other (once.2 r rfl), StoreSpec.Map.put, if_pos rfl]
    · cases reply with
      | none => exact (congrFun enters _).trans (added_new once.1 isLater)
      | some q => rw [enters.2, added_new once.1 isLater]
  -- A host answers with whole packets.
  have plain : ∀ r ∈ made, kindOf r.kind ≠ .roceTrimmed := by
    intro r inside cut
    rcases List.mem_append.mp inside with isReply | isLater
    · rw [(sound r (by simpa using isReply)).2.1] at cut; cases cut
    · obtain ⟨_, _, _, _, _, k | k, _⟩ := starts r isLater <;> rw [k] at cut <;> cases cut
  have waits : ∀ p ∈ R.queue, p ∉ every ∧ (packets shown p).map resident = (packets x p).map resident := by
    intro p inside
    have wired : p ∈ (before.localState mid).wireCopies := by rw [here]; exact List.mem_append_left _ inside
    have older : p ∉ every := fun isNew => by
      obtain ⟨r, is, rfl⟩ := all.mp isNew
      obtain ⟨home, low, _⟩ := issue r is
      have below : r.id.val / image.nodes.length < counters payloads (before.localState mid) :=
        issued.held mid mem _ wired mid mem (show mid.id = _ from owner.trans home.symm)
      rw [here] at below
      exact absurd below (Nat.not_lt.mpr low)
    refine ⟨older, ?_⟩
    rw [stay p older]
    exact (gone.moved p).resolve_right fun away => away mid mem wired
  let l := queueAfter (sentBits := sentBits) x n.state_slot.val a s reply
  have queue : N.queue = l.1 ∧ N.queue.map (fun p => ((hostStorage sentBits).table shown p).map Resident.seen) = l.2 := by
    have sees : ∀ (z : Rust) p, ((hostStorage sentBits).table z p).map Resident.seen = seesIn (packets z) p := by
      intro z p
      change ((packets z p).map resident).map _ = _
      unfold seesIn; rw [Option.map_map]; rfl
    have same : ∀ p ∈ s.queue.contents, seesIn (packets shown) p.val = seesIn (packets x) p.val := by
      intro p inside
      rw [← sees, ← sees]
      exact congrArg _ (waits p.val (List.mem_map_of_mem inside)).2
    have lined := F.queue
    cases reply with
    | none =>
      have lined : s'.queue.contents = s.queue.contents := lined
      refine ⟨congrArg (List.map _) lined, ?_⟩
      change (s'.queue.contents.map (·.val)).map _ = (s.queue.contents.map (·.val)).map _
      rw [lined]
      exact List.map_congr_left fun p inside => congrArg _ (waits p inside).2
    | some r =>
      have step := entered_line (m := packets x) (m' := packets shown) lined
        (fun p inside => by
          rw [← same p inside]
          unfold seesIn
          change _ = ((StoreProof.storeView shown.packets p.val).map StoreProof.entryOf).map _
          rw [Option.map_map]; rfl) same (by unfold seesIn; rw [entry r (by simp [made])]; rfl)
      have both : l = enter a.key.time_ns (s.queue.contents.map (·.val),
          (s.queue.contents.map (·.val)).map (seesIn (packets x))) r := by
        change enter _ (_, (s.queue.contents.map (·.val)).map _) r = _
        exact congrArg (fun w => enter _ (_, w) r) (List.map_congr_left fun p _ => sees x p)
      rw [both, ← step]
      exact ⟨rfl, List.map_congr_left fun p _ => sees shown p⟩
  let plan : Plan Kept :=
    { rest := N.rest, wake := N.wake, waiting := l.2
      join := ⟨false, new, later.map (·.id.val), if echoes then new else [], l.1⟩, ops := ops, ends := ends }
  have onlyFresh : ∀ p, p ∈ plan.join.fresh ++ plan.join.later ↔ p ∈ every := fun _ => Iff.rfl
  have E : Seats sentBits x shown n.state_slot.val R N plan.join (fix.marks a) s.next_origin_seq plan.ops.length :=
    { old := old
      own := by
        change hosts sentBits shown = (hosts sentBits x).set n.state_slot.val N
        exact hosts_put F.hosts F.slots F.ledger F.net
      switches := by
        change shown.switch_states.val.mapIdx (SwitchArm.row sentBits shown.switch_queue_bytes shown.switch_pfc_orders
          shown.image) = x.switch_states.val.mapIdx (SwitchArm.row sentBits x.switch_queue_bytes x.switch_pfc_orders x.image)
        rw [F.switches.1, F.switches.2.1, F.switches.2.2, F.net]
      same := by
        have busy : N.busy = R.busy := by simp only [N, R, row, Row.busy, Row.sent, F.busy, List.head?_cons, Option.bind_some, Option.any_some]
        have sent : N.sent = R.sent := by simp only [N, R, row, Row.busy, Row.sent, F.busy, List.head?_cons, Option.bind_some, Option.any_some]
        have departed : N.departed = R.departed := by simp only [N, R, row, F.departed]
        have cursor : N.cursor = s.next_origin_seq.val + ops.length := F.cursor
        change N = Row.one l.1 R.busy R.sent N.wake R.departed (s.next_origin_seq.val + ops.length) N.rest
        rw [← queue.1, ← cursor, ← busy, ← sent, ← departed]
        rfl
      start := rfl
      whole := F.whole.trans real.whole.symm
      single := by rw [F.switches.1, F.net]; exact real.single
      store := F.store
      net := F.net
      intact := fun p inside => by
        obtain ⟨r, is, rfl⟩ := all.mp ((onlyFresh p).mp inside)
        rintro ⟨e, stored, cut⟩
        obtain rfl := Option.some.inj ((entry r is).symm.trans stored)
        exact plain r is cut
      lengths := F.lengths
      absent := fun p inside => by
        obtain ⟨r, is, rfl⟩ := all.mp ((onlyFresh p).mp inside)
        exact (fresh r is).1
      enter := fun p inside => by
        obtain ⟨r, is, rfl⟩ := all.mp ((onlyFresh p).mp inside)
        refine ⟨_, entry r is, ?_, rfl, rfl⟩
        rcases List.mem_append.mp is with is | is
        · have is : r ∈ reply := by simpa using is
          refine (sound r is).1.trans ?_
          cases echoes <;> simp [plan, mine.mpr ⟨r, is, rfl⟩]
        · obtain ⟨_, _, _, unmarked, _⟩ := starts r is
          have aside : r.id.val ∉ new := fun back => by
            obtain ⟨q, isq, eq⟩ := mine.mp back
            exact once.2 q isq (eq ▸ List.mem_map_of_mem is)
          rw [unmarked]
          cases echoes <;> simp [plan, aside]
      kept := fun p other e' now => by
        rw [stay p fun inside => other ((onlyFresh p).mpr inside)] at now
        obtain ⟨e, was, same', _, transmitters, _⟩ := gone.kept p e' now
        exact ⟨e, was, same' ▸ .refl _, by rw [same'], transmitters⟩ }
  have even : R.queue.length = (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen).length := by simp
  have order : l.1.Perm (R.queue ++ new) := line_perm (ps := reply.toList) even
  have apart : Apart sentBits image x shown before plan.join :=
    { moved := fun p other => by
        change (packets shown p).map resident = _ ∨ _
        rw [stay p fun inside => other ((onlyFresh p).mpr inside)]
        exact gone.moved p
      ended := fun p e' other now done => by
        have older : p ∉ every := fun inside => other ((onlyFresh p).mpr inside)
        rw [stay p older] at now
        obtain ⟨e, was, _, _, _, final⟩ := gone.kept p e' now
        rcases final done with before' | ⟨rfl, stays⟩
        · exact .inl ⟨e, was, before'⟩
        · refine .inr ⟨fun waits => ?_, gone.away, stays⟩
          rcases List.mem_append.mp (order.mem_iff.mp waits) with waited | isNew
          · exact gone.away mid mem (by rw [here]; exact waited)
          · exact older (List.mem_append_left _ isNew)
      over := fun p other was => by
        have older : p ∉ every := fun inside => other ((onlyFresh p).mpr inside)
        by_contra alive
        obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp alive
        obtain ⟨e', stored, is⟩ := Option.bind_eq_some_iff.mp now
        rw [stay p older] at stored
        split at is
        · cases is
        · rename_i living
          obtain ⟨e, before', was', _⟩ := gone.lasts p e' stored (by simpa using living)
          exact content_alive before' was' was }
  have finished : content shown a.payload.val = none := by
    by_contra alive
    obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp alive
    obtain ⟨e', stored, is⟩ := Option.bind_eq_some_iff.mp now
    rw [stay _ fun isNew => by
      obtain ⟨r, is, eq⟩ := all.mp isNew
      exact (fresh r is).2 eq] at stored
    rw [gone.over e' stored] at is
    cases is
  have waiting : plan.waiting = plan.join.queue.map fun p => ((hostStorage sentBits).table shown p).map Resident.seen := by
    change l.2 = l.1.map _
    rw [← queue.1]; exact queue.2.symm
  have does : replies .host (before.localState mid) a plan timer := by rw [here]; exact does
  have single : (plan.join.fresh ++ plan.join.later).Nodup := by
    change (new ++ later.map (·.id.val)).Nodup
    refine List.nodup_append.mpr ⟨by cases reply <;> simp [new], once.1, fun p one q two eq => ?_⟩
    obtain ⟨r, is, rfl⟩ := mine.mp one
    exact once.2 r is (eq ▸ two)
  have unissued : ∀ r ∈ made, ¬Below image (counters payloads) before r.id.val := fun r is below => by
    obtain ⟨home, low, _⟩ := issue r is
    have := below mid mem (show mid.id = _ from owner.trans home.symm)
    rw [here] at this
    exact absurd this (Nat.not_lt.mpr low)
  refine E.answers (SPRAY := SPRAY) (net := net) (fits := fits) (rows := rows) (blank := blank) (req := req)
    apart (given.filled (run.still there)) owned ids distinct run.quiet buf held rest' sync wf live mem owner
    (by rw [shape, kindA]; rfl) (run.valid there _ live.1) kindA rfl ?soon ?order F.grows single ?counted
    ?echo ?brought ?own ?again ?starts (run.booked there) (run.carried there) empty batch wires does request
    (fun same call => pending same (.feedback (releases same call))) rfl rfl waiting released (run.still there) (.kept F.paths F.store)
    (fun p now => (noted_kept F.paths (run.still there).choosing now).imp_right fun ⟨id, eq, r, is, who⟩ =>
      order.mem_iff.mpr (List.mem_append_right _ (mine.mpr ⟨r, is, who.1 ▸ eq⟩))) renewed F.flag (congrArg Prod.snd F.slots)
    (F.ledger ▸ (run.still there).sent) ?shows ?fit ?laters ?queued ?records now finished
    (E.logs (ps := []) (fun p inside => by obtain ⟨r, is, rfl⟩ := all.mp ((onlyFresh p).mp inside); exact unissued r is)
      (by rw [F.ledger]; exact .refl _ _) fun _ none' => nomatch none') next cuts ?names ?trimmed ?silent run.mode ?books
  case names =>
    intro o inside wake
    refine (names o inside wake).imp_left fun waits' => ?_
    change _ ∈ l.1
    rw [← queue.1]; exact waits'
  case trimmed =>
    obtain ⟨e, stored, _⟩ := logged
    change ends = _ ↔ _
    rw [trimmed e stored, show image.wirePacket (wire a (fix.marks a)) = _ from wired e stored]; rfl
  case silent =>
    intro is
    change (if echoes then new else []) = []
    rw [silent is]; rfl
  case books =>
    have made' : ∀ r ∈ reply.toList, r ∈ made := fun r is => List.mem_append_left _ is
    refine Logged.books run listed there live.1 kindA E rfl rfl rfl (fun p isNew old => ?_) (fun r is => ?_)
      (fun r is => ⟨_, _, entry r (made' r is)⟩) real.store logged wired
      (.none F.paths (fun id ⟨r, is, who⟩ => ⟨r, Option.mem_toList.mpr is, who⟩) fun r is => (sound r (Option.mem_toList.mp is)).2.1)
    · obtain ⟨r, is, rfl⟩ := mine.mp isNew
      exact unissued r (made' r (by simpa using is)) (issued.held mid mem _ ((sync.valid.2.2.2.2.1.marks _ mem).2 _ old).1)
    · exact makes _ _
        (by change (packets shown r.id.val).map _ = _; rw [entry r (made' r is)]; exact congrArg some (Facts.intact (plain r (made' r is))))
        (unissued r (made' r is)) (sound r (by simpa using is)).2.2.1
  case soon =>
    intro row inside is
    obtain ⟨_, _, wake | ⟨timer, _⟩ | timer⟩ := rings row inside
    · rw [wake] at is; cases is
    · rw [timer] at is; cases is
    · rw [timer] at is; cases is
  case order => simpa [plan, Join.own] using order
  case counted =>
    intro p inside
    obtain ⟨r, is, rfl⟩ := all.mp ((onlyFresh p).mp inside)
    exact ⟨(issue r is).1.trans owner.symm, (issue r is).2⟩
  case echo =>
    intro p inside
    cases echoes with
    | false => simp [plan] at inside
    | true =>
      have inside : p ∈ new := by simpa [plan] using inside
      obtain ⟨r, is, rfl⟩ := mine.mp inside
      exact ⟨inside, echo rfl r is⟩
  case brought =>
    refine (List.filterMap_congr fun row inside => ?_).trans brings
    obtain ⟨_, _, wake | ⟨timer, _⟩ | timer⟩ := rings row inside
    · simp only [Join.brings, bringsOf, wake]
    all_goals simp only [Join.brings, bringsOf, timer, plan]
  case own =>
    intro row inside
    obtain ⟨target, plain, wake | ⟨timer, token⟩ | timer⟩ := rings row inside
    · exact ⟨target, plain, .inl wake⟩
    · exact ⟨target, plain, .inr (.inl ⟨timer, token.imp_right fun ⟨waits, new⟩ => ⟨waits, .inl new⟩⟩)⟩
    · exact ⟨target, plain, .inr (.inr (.inl timer))⟩
  case again =>
    intro row inside _ _ booked _ same _
    obtain ⟨_, _, wake | ⟨_, token | ⟨_, new⟩⟩ | timer⟩ := rings row inside
    · have := booked.1
      simp [Recorded.wire, EventProof.wire, wake, kind] at this
    · exact absurd booked.2 (not_deferred token)
    · obtain ⟨r, is, eq⟩ := List.mem_map.mp new
      exact absurd (eq.trans same) (fresh r (List.mem_append_right _ is)).2
    · have := booked.1
      simp [Recorded.wire, EventProof.wire, timer, kind] at this
  case starts =>
    intro p inside
    obtain ⟨r, is, rfl⟩ := all.mp ((onlyFresh p).mp inside)
    rcases List.mem_append.mp is with is | is
    · exact owner ▸ (sound r (by simpa using is)).2.2.2
    · obtain ⟨_, _, _, _, _, _, course⟩ := starts r is; exact owner ▸ course
  case fit =>
    intro p inside e stored
    obtain ⟨r, is, rfl⟩ := all.mp ((onlyFresh p).mp inside)
    obtain rfl := Option.some.inj ((entry r is).symm.trans stored)
    rcases List.mem_append.mp is with is | is
    · exact (sound _ (by simpa using is)).2.2.1
    · obtain ⟨_, _, _, _, fit, _⟩ := starts _ is; exact fit
  case laters =>
    intro row _ _ inside
    obtain ⟨r, is, eq⟩ := List.mem_map.mp (show row.event.payload.val ∈ later.map (·.id.val) from inside)
    have isNew : r ∈ made := List.mem_append_right _ is
    obtain ⟨_, _, _, _, fit, which, _⟩ := starts r is
    refine ⟨?_, fun e stored => ?_⟩
    · rw [← eq, listed.packet (makes _ (factsOf r) (by change (packets shown r.id.val).map _ = _; rw [entry r isNew]; exact congrArg some (Facts.intact (plain r isNew)))
        (unissued r isNew) fit)]
      change Deferred (kindOf r.kind)
      rcases which with k | k <;> rw [k]
      · exact .inl rfl
      · exact .inr rfl
    · rw [← eq] at stored
      obtain rfl := Option.some.inj ((entry r isNew).symm.trans stored)
      exact which
  case shows =>
    intro p old
    by_cases eq : p = a.payload.val
    · exact .inr (.inr (.inl ⟨came, eq.symm⟩))
    · refine .inl ?_
      unfold content
      rw [stay p fun inside => old ((onlyFresh p).mpr inside), drop_other drops eq]
  case queued =>
    intro p inside
    have inside : p ∈ new := by simpa [plan, Join.own] using inside
    obtain ⟨r, is, rfl⟩ := mine.mp inside
    have back := (sound r is).2.1
    have now := entry r (List.mem_append_left _ (by simpa using is))
    refine ⟨⟨_, now, by simp [Facts.travels, factsOf, back, PacketKind.deliveryLane]⟩, ?_⟩
    exact (paths r is).chosen F.net now
  case records =>
    intro m declared p
    rcases records m declared p with same | ⟨eq, waits | came⟩
    · exact .inl same
    · refine .inr ⟨eq, .inl ?_⟩
      change p ∈ l.1 ++ R.busy.toList
      rw [← queue.1]; exact waits
    · exact .inr ⟨eq, .inr came⟩

/-- **The run-level half of an arrival that queues no packet.** `does` is the protocol, on
    the host's row before the call. -/
theorem alone {image : SimulationImage (family (Role Kept))} {arm : model.TransitionHandler} {SPRAY : Bool}
    {A Y : Type} {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup) (listed : Listed image fix.identity)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {s s' : RustTime.image.HostState} {ops : List scalar.ChildEmission}
    {mark : Option stage_index.HostStageSlot} {rows : List Recorded} {cursor : U64} {req : Option scalar.SupersededTimer} {timer : Option ArmedTimer} {ends : Option scalar.ArrivalDisposition}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
      x before) (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (shape : handler arm = (.host, .remoteArrival))
    (role : handler arm = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n arm a old = ok (.Ok (), shown, children))
    (F : Alone sentBits x shown n.state_slot.val a s s' ops mark) (empty : blank.val = [])
    (batch : Batch a s.next_origin_seq blank rows cursor children)
    (wires : rows.map Recorded.wire = emits a s.next_origin_seq.val ops)
    (rings : ∀ row ∈ rows, row.event.target = a.target ∧ row.marked = false ∧
      (row.event.kind = .PacingTimer ∧ (image.packetIdentity row.event.payload.val).kind = .rocePacingTimer ∨
        row.event.kind = .RetransmissionTimeout))
    (renewed : Renewed (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest)
    (request : Request req (wire a (fix.marks a)) timer)
    (released : shown.superseded_timers.val = x.superseded_timers.val ++ req.toList)
    (releases : ∀ {seq rows req r}, r.supersededTimer = timer →
      Replied image replies arm (descriptor n) a (fix.marks a) (before.localState (descriptor n)) seq rows req r →
      FeedbackTimerEffect image (descriptor n) (project fix.marks a) (before.localState (descriptor n)) r)
    (does : let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s
      replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a
        { rest := (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest
          wake := R.wake, waiting := R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen
          join := ⟨false, [], [], [], R.queue⟩, ops := ops, ends := ends } timer)
    (logged : Logged x shown a ends [])
    (trimmed : ∀ e, packets x a.payload.val = some e → (ends = some .Trimmed ↔ kindOf e.descriptor.kind = .roceTrimmed)) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) arm a
      children seq rows req r := by
  have port : row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s' =
      { row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s with
        cursor := s.next_origin_seq.val + ops.length
        rest := (row sentBits (reindexed x.hosts n.state_slot.val mark) x.tcp_sent_segments x.image n.state_slot.val s').rest } := by
    obtain ⟨rest, eq⟩ := F.port x.tcp_sent_segments x.image
    rw [eq]
  refine answering (SPRAY := SPRAY) (reply := none) (echoes := false) (later := []) (ends := ends) owned ids distinct listed run given buf held rest'
    sync wf live mem owner shape role ran
    ⟨F.host, F.hosts, F.slots, F.switches, F.whole, F.net, F.ledger, F.flag, F.store, ⟨_, F.ends, by simp, rfl⟩, F.lengths, F.waits, F.paths.weaken fun _ => False.elim, F.grows,
      F.busy, F.departed, congrArg Row.cursor port⟩ empty batch wires
    (fun row inside => ⟨(rings row inside).1, (rings row inside).2.1, .inr ((rings row inside).2.2.imp_left fun ⟨timer, token⟩ => ⟨timer, .inl token⟩)⟩) renewed request released
    releases (by simp) (by simp) (by simp) (by simp)
    (fun m declared p => ?held) ?_ (logged := logged)
    (now := no_wakes wires fun row inside is => by rcases (rings row inside).2.2 with ⟨k, _⟩ | k <;> rw [is] at k <;> cases k)
    (names := fun o inside wake => absurd wake (wakeless wires (fun row inside is => by rcases (rings row inside).2.2 with ⟨k, _⟩ | k <;> rw [is] at k <;> cases k) o inside))
    (trimmed := trimmed) (silent := fun _ => rfl)
  case held =>
    by_cases eq : p = a.payload.val ∧ m = descriptor n
    · refine .inr ⟨eq.2, .inr ⟨.inl ?_, eq.1.symm⟩⟩
      change kind a.kind = _
      exact (congrArg Prod.snd (shape.symm.trans role)).symm
    · have different : m.kind = .host → m.stateSlot = n.state_slot.val → p ≠ a.payload.val :=
        fun k at' is => eq ⟨is, sole owned declared mem ⟨k.trans (congrArg Prod.fst (shape.symm.trans role)), at'⟩⟩
      exact .inl (held_host F.host F.hosts F.switches.1 (fun _ _ => by rw [F.records])
        (fun k sl => F.options p (different k sl)) (fun k sl => F.bitmaps p (different k sl)))
  intro R N l new
  have wake : N.wake = R.wake := by have := congrArg Row.wake port; exact this
  rw [wake]
  exact does

end DispatchProof.HostArm
