import Proof.Dispatch.HostReplies
import Proof.Dispatch.SwiftResume
import Proof.Dispatch.SwiftRoutes

/-! # A pause frame and a credit return at a host of a Swift run

The common handler takes the packet first (`pauseReplies`, `creditReplies`). Then the parked
Swift pairs may send again: after a frame that lifts the pause of a class, those of the class
(`classTest`), and after each credit return those whose next packet the credits pay for
(`creditTest`). `reopening` puts the second step after the first one. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The link of a host -/

/-- A controller pauses class `p` of the link. A host without link control has no paused class. -/
def shut (link : Option image.HostPfcState) (p : Nat) : Bool :=
  link.any fun l => !openAt l.paused_by_controller p

/-- The credits of the link, if it has any. -/
def creditOf (link : Option image.HostPfcState) : Option image.CreditEgressState :=
  link.bind fun l => match l.extra with
    | some (.Credit c) | some (.CreditHpcc c _) => some c
    | _ => none

theorem shut_unrecorded (link : Option image.HostPfcState) (p : Nat) : shut (unrecorded link) p = shut link p := by
  rcases link with _ | ⟨_, _, _ | _ | _ | _⟩ <;> rfl

theorem creditOf_unrecorded (link : Option image.HostPfcState) : creditOf (unrecorded link) = creditOf link := by
  rcases link with _ | ⟨_, _, _ | _ | _ | _⟩ <;> rfl

/-- The credits, on the shipped code. -/
theorem credit_state_read (link : image.HostPfcState) : link.credit_state = ok (creditOf (some link)) := by
  obtain ⟨_, _, _ | extra⟩ := link
  · rfl
  · cases extra <;> rfl

theorem hosted_by {n : image.NodeDescriptor} (kind : NodeKind.host = (descriptor n).kind) : n.kind = .Host := by
  change _ = role n.kind at kind
  cases k : n.kind with
  | Host => rfl
  | Switch => rw [k] at kind; cases kind

/-- **`host_state` reads the host of the node**, from any shape of the store. -/
theorem host_seen {x : Rust} {node : image.NodeDescriptor} {s : image.HostState} (whole : x.local_node = none)
    (host : (states x.hosts)[node.state_slot.val]? = some s) {r : core.result.Result image.HostState scalar.ExecutionError}
    (run : scalar.TransitionState.host_state x node = ok r) : r = .Ok s := by
  unfold scalar.TransitionState.host_state at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  rw [← at'] at host
  generalize UScalar.cast .Usize node.state_slot = slot at run host
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨o, read, run⟩ := bound run
  have eq : o = some s := by
    cases store : x.hosts <;> rw [store] at read host <;>
      simp only [scalar.HostStore.state, states] at read host
    · simp at host
    · split at read
      · rename_i zero; subst zero; cases same read; simpa using host
      · rename_i more
        have : slot.val ≠ 0 := fun zero => more (UScalar.eq_of_val_eq zero)
        obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero this
        rw [eq] at host; simp at host
    · simp only [core.slice.Slice.get, core.slice.index.Usize.get] at read
      rw [← same read, ← host]; simp
    · split at read
      · rename_i zero; subst zero; cases same read; simpa using host
      · rename_i more
        have : slot.val ≠ 0 := fun zero => more (UScalar.eq_of_val_eq zero)
        obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero this
        rw [eq] at host; simp at host
    · simp only [core.slice.Slice.get, core.slice.index.Usize.get] at read
      rw [← same read, ← host]; simp
  subst eq
  exact (same run).symm

/-- What an unchanged entry leaves of the store. -/
private theorem unwritten {store : scalar.HostStore} {slot : Usize} {s : image.HostState} {i : stage_index.HostStageSlot}
    {back : Option (image.HostState × stage_index.HostStageSlot) → scalar.HostStore}
    (run : scalar.HostStore.entry_mut store slot = ok (some (s, i), back)) : back (some (s, i)) = store := by
  have still : ∀ {T : Type} {v w : alloc.vec.Vec T} {t : T}, v.val[slot.val]? = some t → w.val = v.val.set slot.val t → w = v := by
    intro T v w t at' eq
    obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp at'
    exact (alloc.vec.Vec.eq_iff ..).mpr (eq.trans (here ▸ List.set_getElem_self inside))
  cases store with
  | Empty => simp [scalar.HostStore.entry_mut] at run
  | Local e =>
    simp only [scalar.HostStore.entry_mut] at run
    split at run
    · cases same run; rfl
    · simp at run
  | Table t =>
    simp only [scalar.HostStore.entry_mut] at run
    split at run
    · split at run
      · obtain ⟨⟨a, putA⟩, readA, run⟩ := bound run
        obtain ⟨⟨b, putB⟩, readB, run⟩ := bound run
        cases same run
        obtain ⟨atA, writeA⟩ := taken readA
        obtain ⟨atB, writeB⟩ := taken readB
        dsimp only
        rw [still atA (writeA _), still atB (writeB _)]
      · simp at run
    · simp at run
  | LocalSwift e =>
    simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at run
    split at run
    · cases same run; rfl
    · simp at run
  | TableSwift t =>
    simp only [scalar.HostStore.entry_mut, scalar.HostStore.swift_entry_mut] at run
    split at run
    · split at run
      · obtain ⟨⟨a, putA⟩, readA, run⟩ := bound run
        obtain ⟨⟨b, putB⟩, readB, run⟩ := bound run
        cases same run
        obtain ⟨atA, writeA⟩ := taken readA
        obtain ⟨atB, writeB⟩ := taken readB
        dsimp only
        rw [still atA (writeA _), still atB (writeB _)]
      · simp at run
    · simp at run

/-- **A borrow of a host that only reads** leaves the run as it was. -/
theorem lent_back {x : Rust} {node : image.NodeDescriptor} {v : scalar.HostView} {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    (run : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back)) : back (.Ok (v, index)) = x := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r0, slot, run⟩ := bound run
  cases r0 with
  | Err e => cases same run
  | Ok k =>
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have old := unwritten read
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
    image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at run
  cases same run
  exact congrArg (fun hs => ({ x with hosts := hs } : Rust)) old

/-- **`host_pfc_class_paused` reads whether a controller pauses the class.** -/
theorem class_paused {x : Rust} {node : image.NodeDescriptor} {s : image.HostState} {p : U8} {b : Bool}
    (whole : x.local_node = none) (host : (states x.hosts)[node.state_slot.val]? = some s)
    (run : scalar.host.TransitionState.host_pfc_class_paused x node p = ok (.Ok b)) : b = shut s.pfc p.val := by
  unfold scalar.host.TransitionState.host_pfc_class_paused at run
  obtain ⟨r, read, run⟩ := bound run
  obtain rfl := host_seen whole host read
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases link : s.pfc with
  | none => rw [link] at run; cases same run; rfl
  | some l =>
    rw [link] at run
    simp only [lift, bind_ok] at run
    obtain ⟨b', paused, run⟩ := bound run
    cases same run
    unfold image.HostPfcState.is_paused at paused
    obtain ⟨set, slot, paused⟩ := bound paused
    obtain ⟨n, count, paused⟩ := bound paused
    have small : (core.convert.num.FromUsizeU8.from p).val = p.val := by simp
    rw [Array.index_usize, Array.getElem?_Usize_eq, small] at slot
    have here : l.paused_by_controller.val[p.val]? = some set := by
      cases h : l.paused_by_controller.val[p.val]? <;> simp [h] at slot; rw [slot]
    unfold alloc.collections.btree.set.BTreeSet.len at count
    split at count
    · rename_i fits
      have value : n.val = set.entries.length := by
        rw [← same count]; simp only [UScalar.val, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have := Usize.max; scalar_tac)
      rw [← same paused]
      simp only [shut, Option.any_some, openAt, here, Option.all_some]
      cases entries : set.entries with
      | nil =>
        rw [entries] at value
        have : n = 0#usize := UScalar.eq_of_val_eq value
        simp [this]
      | cons _ _ =>
        rw [entries] at value
        have : n ≠ 0#usize := fun zero => by rw [zero] at value; simp at value
        simp [this]
    · simp at count

/-! ## The step of the protocol -/

/-- The test after a pause ends: the flow of the pair has this class. -/
abbrev classTest (net : image.SimulationImage) (priority : U8) : Test :=
  testOf scalar.host.TransitionState.host_swift_resume_pfc.closure.Insts.CoreOpsFunctionFnPairFlowIdShared4SwiftGeneratorResultBoolExecutionError
    (net, priority)

/-- The test after a credit return: the credits pay for the next packet of the pair. -/
abbrev creditTest (credit : image.CreditEgressState) : Test :=
  testOf scalar.host.TransitionState.host_swift_resume_credit.closure.Insts.CoreOpsFunctionFnPairFlowIdShared3SwiftGeneratorResultBoolExecutionError
    credit

/-- **Which parked Swift pairs get their turn after a packet.** `before` is the host before the
    packet, and `k` the host after the common handler. The senders become `left`. -/
def Reopens (kind : image.PacketKind) (before k : Kept) (now : U64) (left : List image.FlowGeneratorState)
    (ticks : List (event.PayloadId × U64)) : Prop :=
  let resumes := fun test => Revives test now k.net.stop_time_ns (swiftPlaces k.state.generators.val) k.state.generators.val left ticks
  let rests := left = k.state.generators.val ∧ ticks = []
  match kind with
  | .Pfc header => if shut before.state.pfc header.priority.val && !shut k.state.pfc header.priority.val
      then resumes (classTest k.net header.priority) else rests
  | .CreditReturn _ => match creditOf k.state.pfc with
    | some credit => resumes (creditTest credit)
    | none => rests
  | _ => rests

theorem Reopens.once {kind : image.PacketKind} {before k : Kept} {now : U64} {left left' : List image.FlowGeneratorState}
    {ticks ticks' : List (event.PayloadId × U64)} (one : Reopens kind before k now left ticks)
    (two : Reopens kind before k now left' ticks') : left = left' ∧ ticks = ticks' := by
  have rests : ∀ {l : List image.FlowGeneratorState}, left = l ∧ ticks = [] → left' = l ∧ ticks' = [] → left = left' ∧ ticks = ticks' := by
    rintro l ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  unfold Reopens at one two
  cases kind with
  | Pfc header =>
    dsimp only at one two
    split at one
    · rename_i yes; rw [ite_eq_left yes] at two; exact one.once two
    · rename_i no; rw [ite_eq_right no] at two; exact rests one two
  | CreditReturn _ =>
    dsimp only at one two
    split at one
    · rename_i has; rw [has] at two; exact one.once two
    · rename_i has; rw [has] at two; exact rests one two
  | _ => exact rests one two

/-- **An arrival in a Swift run**: the step `base` of the common handler, and then the turn of the
    parked Swift pairs. -/
def reopening (sent : Sent) (base : Replies (Role Kept)) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer => ∃ packet first gens ticks, Brings sent a packet ∧ base .host input a first timer ∧
      Reopens packet.kind input.privateState.rest first.rest a.key.time_ns gens.val ticks ∧
      plan = { first with
        rest := { first.rest with state := { first.rest.state with generators := gens } }
        ops := first.ops ++ restartOps a.target a.key.time_ns none ticks }

/-- **The state and the event fix the step**, if they fix the first one. -/
theorem reopening_once {sent : Sent} {base : Replies (Role Kept)}
    (first : ∀ {k input a plan plan' timer timer'}, base k input a plan timer → base k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    {k input a plan plan' timer timer'} (one : reopening sent base k input a plan timer)
    (two : reopening sent base k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, f, gens, ticks, came, step, opens, rfl⟩ := one
  obtain ⟨p', f', gens', ticks', came', step', opens', rfl⟩ := two
  obtain rfl := came.once came'
  obtain ⟨rfl, rfl⟩ := first step step'
  obtain ⟨same', rfl⟩ := opens.once opens'
  obtain rfl := (alloc.vec.Vec.eq_iff ..).mpr same'
  exact ⟨rfl, rfl⟩

/-! ## The change of the host -/

/-- **What a packet that sends no answer did to its host**: it wakes the transmitter, or starts
    senders again. `ready` is the packet of the wake, and `timers` are the ticks. -/
structure Half (x y : Rust) (slot : Nat) (a : Raw) (s s' : image.HostState) (ready : Option event.PayloadId)
    (timers : List (event.PayloadId × U64)) (rows : List Recorded) (blank out : Children) : Prop where
  host : (states x.hosts)[slot]? = some s
  hosts : states y.hosts = (states x.hosts).set slot s'
  slots : layout y.hosts = layout x.hosts
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = x.local_node
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  timers' : y.superseded_timers = x.superseded_timers
  flag : y.has_selective_roce = x.has_selective_roce
  spray : y.spray = x.spray
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) a.payload.val false = .ok (packets y)
  row : s' = { s with generators := s'.generators, tx_ready_pending := s'.tx_ready_pending
                      next_origin_seq := s'.next_origin_seq, pfc := s'.pfc }
  records : recordsOf s'.pfc = recordsOf s.pfc
  restarts : Restarts s.roce_selective s.generators.val s'.generators.val []
  tokens : ∀ t ∈ timers, ∃ g ∈ s.generators.val, tokenOf g = some t.1 ∨ swiftToken g = some t.1
  batch : Batch a s.next_origin_seq blank rows s'.next_origin_seq out
  wires : rows.map Recorded.wire = emits a s.next_origin_seq.val (restartOps a.target a.key.time_ns ready timers)
  rings : ∀ row ∈ rows, Resumes a timers row

/-- The turn of the parked Swift pairs, after a first change of the host. -/
theorem reopened_half {test : Test} {x z y : Rust} {slot : Nat} {a : Raw} {s m s' : image.HostState}
    {ready : Option event.PayloadId} {timers ticks : List (event.PayloadId × U64)} {rows rows' : List Recorded}
    {blank mid out : Children} (H : Half x z slot a s m ready timers rows blank mid)
    (R : Revived test z y slot a m s' ticks rows' mid out) :
    Half x y slot a s s' ready (timers ++ ticks) (rows ++ rows') blank out := by
  obtain ⟨hs, trace, rfl, slots, own⟩ := R.rest
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp H.host
  have now := R.host
  rw [H.hosts, List.getElem?_set_self inside] at now
  have sel : m.roce_selective = s.roce_selective := by rw [H.row]
  obtain ⟨more, new⟩ := R.step.keeps (sel := s.roce_selective) H.restarts.counted
  have count : m.next_origin_seq.val = s.next_origin_seq.val + (restartOps a.target a.key.time_ns ready timers).length := by
    have := congrArg List.length H.wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result H.batch).2.1, this]
  refine ⟨H.host, ?_, slots.trans H.slots, H.switches, H.whole, H.net, H.ledger, H.timers', H.flag, H.spray, H.store, H.ends,
    ?_, ?_, H.restarts.trans more, ?_, batch_append H.batch R.batch, ?_, ?_⟩
  · change states hs = _
    rw [own, H.hosts, List.set_set]
  · rw [R.row, H.row]
  · rw [R.row]; exact H.records
  · intro t mem
    rcases List.mem_append.mp mem with old | mem
    · exact H.tokens t old
    · obtain ⟨g, sender, token⟩ := new t mem
      have : fixedOf g ∈ s.generators.val.map fixedOf := H.restarts.fixed ▸ List.mem_map_of_mem sender
      obtain ⟨g0, there, eq⟩ := List.mem_map.mp this
      exact ⟨g0, there, .inr (by unfold swiftToken at token ⊢; rw [eq]; exact token)⟩
  · rw [List.map_append, H.wires, R.wires, count, ← emits_append]
    congr 1
    simp [restartOps]
  · intro row mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨target, plain, kind⟩ := H.rings row mem
      exact ⟨target, plain, kind.imp id fun ⟨k, t, inside, eq⟩ => ⟨k, t, List.mem_append_left _ inside, eq⟩⟩
    · obtain ⟨target, plain, kind⟩ := R.rings row mem
      exact ⟨target, plain, kind.imp id fun ⟨k, t, inside, eq⟩ => ⟨k, t, List.mem_append_right _ inside, eq⟩⟩

/-- The next step of a host after such a packet: it ends the packet and sends no answer. -/
def halfPlan (x : Rust) (slot : Nat) (a : Raw) (s s' : image.HostState) (ready : Option event.PayloadId)
    (timers : List (event.PayloadId × U64)) : Plan Kept :=
  { rest := (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s').rest
    wake := s'.tx_ready_pending
    waiting := (queueAfter (sentBits := sentBits) x slot a s none).2
    join := ⟨false, [], [], [], (queueAfter (sentBits := sentBits) x slot a s none).1⟩
    ops := restartOps a.target a.key.time_ns ready timers }

/-- The host before the call, as the protocol sees it. -/
abbrev seenHost (sentBits : SentBits) (x : Rust) (slot : Nat) (s : image.HostState) : RoleState (family (Role Kept)) .host :=
  decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s)

/-- **The turn of the Swift pairs as a step of the protocol.** -/
theorem half_does {sent : Sent} {base : Replies (Role Kept)} {x : Rust} {slot : Nat} {a : Raw} {s m s' : image.HostState}
    {packet : image.PacketDescriptor} {ready : Option event.PayloadId} {timers ticks : List (event.PayloadId × U64)}
    (brings : Brings sent a packet)
    (first : base .host (seenHost sentBits x slot s) a (halfPlan (sentBits := sentBits) x slot a s m ready timers) none)
    (opens : Reopens packet.kind (seenHost sentBits x slot s).privateState.rest
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot m).rest a.key.time_ns s'.generators.val ticks)
    (same' : s' = { m with generators := s'.generators, next_origin_seq := s'.next_origin_seq })
    (flows : ∀ id, (s'.generators.val.any fun g => decide (g.flow = id)) = m.generators.val.any fun g => decide (g.flow = id)) :
    reopening sent base .host (seenHost sentBits x slot s) a
      (halfPlan (sentBits := sentBits) x slot a s s' ready (timers ++ ticks)) none := by
  refine ⟨packet, _, s'.generators, ticks, brings, first, opens, ?_⟩
  have rest := rest_of (sentBits := sentBits) (indices := indices x.hosts) (ledger := x.tcp_sent_segments)
    (net := x.image) (slot := slot) (s := m) (s' := s') (by rw [same']) (by rw [same']) flows
  have state : erase s' = { erase m with generators := s'.generators } := by rw [same']; rfl
  have wake : s'.tx_ready_pending = m.tx_ready_pending := by rw [same']
  unfold halfPlan
  rw [rest, state, wake]
  simp only [restartOps, Option.map_none, Option.toList_none, List.nil_append, List.map_append, List.append_assoc]
  rfl

/-- The token of each Swift pair is the packet of a pacing timer in the image. The validator
    checks this (`Start.Tokens`). -/
def SwiftTokens (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ token, swiftToken g = some token →
    (image.packetIdentity token.val).kind = .rocePacingTimer

theorem SwiftTokens.here {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage} {x : Rust}
    (tokens : SwiftTokens image net) (still : Still net x) {h : RustTime.image.HostState} (host : h ∈ states x.hosts)
    {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) {token : event.PayloadId}
    (is : swiftToken g = some token) : (image.packetIdentity token.val).kind = .rocePacingTimer := by
  have here : h.generators.val.map fixedOf ∈ (senders x).map (·.map fixedOf) :=
    List.mem_map_of_mem (List.mem_map_of_mem (f := fun h : RustTime.image.HostState => h.generators.val) host)
  rw [still.fixed] at here
  obtain ⟨h0, first, same⟩ := List.mem_map.mp here
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := same ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  exact tokens h0 first g0 there token (by unfold swiftToken at is ⊢; rw [eq]; exact is)

/-! ## The first step -/

theorem Heard.half {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {header : image.PfcHeader}
    {s s' : image.HostState} {link change sets ready wake left after timers rows} {blank out : Children}
    (F : Heard x y node a header s s' link change sets ready wake left after timers rows blank out)
    (counted : ∀ g ∈ s.generators.val, Counted s.roce_selective g) :
    Half x y node.state_slot.val a s s' ready timers rows blank out := by
  have R : Restarts s.roce_selective s.generators.val s'.generators.val timers := by
    rw [F.row]
    have step := F.resumed
    unfold Resumed at step
    split at step
    · obtain ⟨_, _, _, _, _, _, _, _, _, restarts, rfl, _⟩ := step
      exact restarted_all restarts counted
    · obtain ⟨_, _, _, rfl, rfl⟩ := step
      exact .none counted
  obtain ⟨_, _, _, _, _, link'⟩ := link_bare F.pfc
  exact ⟨F.host, F.hosts, F.slots, F.switches, F.whole, F.net, F.ledger, F.timers', F.flag, F.spray, F.store, F.ends,
    by rw [F.row], by rw [F.row, F.port]; exact (link' sets left).2, ⟨R.length, R.each, by simp⟩,
    fun t mem => (R.tokens t mem).imp fun _ h => ⟨h.1, .inl h.2⟩, F.batch, F.wires, F.rings⟩

theorem Heard.pauses {sent : Sent} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {header : image.PfcHeader}
    {s s' : image.HostState} {link change sets ready wake left after timers rows} {blank out : Children}
    (F : Heard x y node a header s s' link change sets ready wake left after timers rows blank out)
    (H : Half x y node.state_slot.val a s s' ready timers rows blank out)
    {packet : image.PacketDescriptor} (brings : Brings sent a packet) (kind : packet.kind = .Pfc header) :
    pauseReplies sent .host (seenHost sentBits x node.state_slot.val s) a
      (halfPlan (sentBits := sentBits) x node.state_slot.val a s s' ready timers) none := by
  obtain ⟨bare, port, pfc, paused, parked, link'⟩ := link_bare F.pfc
  have rest := rest_of (sentBits := sentBits) (indices := indices x.hosts) (ledger := x.tcp_sent_segments)
    (net := x.image) (slot := node.state_slot.val) (s := s) (s' := s') (by rw [F.row]) H.records H.restarts.flows
  refine ⟨packet, header, bare, change, sets, s.in_service, ready, wake, left, after, timers, brings, kind, ?_, pfc,
    paused ▸ F.commands, ?_, ?_, ?_, rfl⟩
  · change unrecorded s.pfc = _; rw [F.port]; exact port
  · change _ = (s.in_service.map UScalar.val).toList.head?
    cases s.in_service <;> rfl
  · rw [parked]
    change Resumed a _ _ _ _ ((s.queue.contents.map UScalar.val).map _) _ _ _ _ _ _ _ _ _ _
    rw [List.map_map]; exact F.resumed
  · have state : erase s' = { erase s with
        generators := keptSenders after
        pfc := some { bare with paused_by_controller := sets, pause_parked := left } } := by
      rw [F.row]; simp only [erase]; rw [(link' sets left).1]
    have woke : s'.tx_ready_pending = wake := by rw [F.row]
    unfold halfPlan
    rw [rest, state, woke]
    rfl

theorem Repaid.half {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {header : image.CreditReturnHeader}
    {s s' : image.HostState} {link link1 credit candidate ready wake positions left after records timers cursor}
    {blank out : Children}
    (F : Repaid x y node a header s s' link link1 credit candidate ready wake positions left after records timers cursor blank out)
    (counted : ∀ g ∈ s.generators.val, Counted s.roce_selective g) :
    ∃ rows, Half x y node.state_slot.val a s s' ready timers.val rows blank out := by
  have R := restarted_all F.restarts counted
  obtain ⟨rows, batch, wires, rings⟩ := resumed F.sends
  have list : (alloc.vec.Vec.deref timers).val = timers.val := by simp [alloc.vec.Vec.deref]
  rw [list] at wires rings
  obtain ⟨_, _, _, _, _, _, sets⟩ := refund_bare F.refund
  have R : Restarts s.roce_selective s.generators.val s'.generators.val timers.val := by rw [F.row]; exact R
  exact ⟨rows, F.host, F.hosts, F.slots, F.switches, F.whole, F.net, F.ledger, F.timers', F.flag, F.spray, F.store, F.ends,
    by rw [F.row], by rw [F.row, F.port]; exact (sets left).2, ⟨R.length, R.each, by simp⟩,
    fun t mem => (R.tokens t mem).imp fun _ h => ⟨h.1, .inl h.2⟩, by rw [F.row]; exact batch, wires, rings⟩

theorem Repaid.pays {sent : Sent} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {header : image.CreditReturnHeader}
    {s s' : image.HostState} {link link1 credit candidate ready wake positions left after records timers cursor}
    {rows : List Recorded} {blank out : Children} (own : node.id = a.target)
    (F : Repaid x y node a header s s' link link1 credit candidate ready wake positions left after records timers cursor blank out)
    (H : Half x y node.state_slot.val a s s' ready timers.val rows blank out)
    {packet : image.PacketDescriptor} (brings : Brings sent a packet) (kind : packet.kind = .CreditReturn header) :
    creditReplies sent .host (seenHost sentBits x node.state_slot.val s) a
      (halfPlan (sentBits := sentBits) x node.state_slot.val a s s' ready timers.val) none := by
  obtain ⟨parked, bare, bare1, port, refund, parked1, sets⟩ := refund_bare F.refund
  have rest := rest_of (sentBits := sentBits) (indices := indices x.hosts) (ledger := x.tcp_sent_segments)
    (net := x.image) (slot := node.state_slot.val) (s := s) (s' := s') (by rw [F.row]) H.records H.restarts.flows
  refine ⟨packet, header, bare, credit, bare1, candidate, s.in_service, ready, wake, positions, left,
    after, records, timers, brings, kind, ?_, own ▸ refund, ?_, ?_, F.claim, ?_, F.restarts, ?_, rfl⟩
  · change unrecorded s.pfc = _; rw [F.port]; exact port
  · change _ = if (List.head? (((s.queue.contents.map UScalar.val).map _))).any _ then _ else _
    rw [List.map_map]; exact F.first
  · change _ = (s.in_service.map UScalar.val).toList.head?
    cases s.in_service <;> rfl
  · rw [parked1, ← parked]; exact own ▸ F.unparks
  · have state : erase s' = { erase s with
        generators := keptSenders after, pfc := some { bare1 with pause_parked := left } } := by
      rw [F.row]; simp only [erase]; rw [(sets left).1]
    have woke : s'.tx_ready_pending = wake := by rw [F.row]
    unfold halfPlan
    rw [rest, state, woke]
    rfl

/-! ## The cases -/

section Cases

variable {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
  {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
  {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
  {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- **The lists of Swift pairs in the store stay right** in an arrival at a host. -/
def Listing (reached : Reached Kept) : Prop :=
  ∀ {x s n a blank y out}, reached x s →
    scalar.host.TransitionState.host_remote_arrival false false x n a blank = ok (.Ok (), y, out) → Placed y

/-- The run-level half of a packet that sends no answer. -/
private theorem half_shown (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup) (listed : Listed image fix.identity)
    (run : InRun d image (reads false net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
    (given : Fits image net reached) (tokens : Tokens image net) (swifts : SwiftTokens image net)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
    {x shown : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {old children blank : Children} {s s' : RustTime.image.HostState} {ready : Option event.PayloadId}
    {timers : List (event.PayloadId × U64)} {rows : List Recorded} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    (sync : Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before)
    (wf : MachineWellFormed image before)
    (live : IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending)
    (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (role : handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind))
    (ran : d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), shown, children))
    (stored : packets x a.payload.val = some e) (other : kindOf e.descriptor.kind ≠ .feedback)
    (H : Half x shown n.state_slot.val a s s' ready timers rows blank children) (empty : blank.val = [])
    (does : replies .host (seenHost sentBits x n.state_slot.val s) a
      (halfPlan (sentBits := sentBits) x n.state_slot.val a s s' ready timers) none) :
    ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) .HostRemoteArrival a
      children seq rows req r := by
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have still := run.still there
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; exact other
  have count : s'.next_origin_seq.val = s.next_origin_seq.val + (restartOps a.target a.key.time_ns ready timers).length := by
    have := congrArg List.length H.wires
    simp only [List.length_map, emits, List.length_mapIdx] at this
    rw [(batch_result H.batch).2.1, this]
  refine answering (SPRAY := false) (mark := none) (reply := none) (later := []) (echoes := false)
    (ops := restartOps a.target a.key.time_ns ready timers) (rows := rows) (req := none) (timer := none)
    owned ids distinct run given buf held rest' sync wf live mem owner rfl role ran
    (s := s) (s' := s') ⟨H.host, H.hosts, H.slots, H.switches, H.whole.trans real.whole, H.net, H.ledger, H.flag, H.store,
      ⟨_, H.ends, by simp, rfl⟩, by rw [H.row]; rfl, (KeepsPaths.of H.net H.spray).weaken fun _ => False.elim, by rw [H.row], by rw [H.row], by rw [H.row], count⟩
    empty H.batch H.wires ?_
    (H.restarts.renewed (by rw [H.row]) (by rw [H.row]; rfl) (by rw [H.row])) trivial (by rw [H.timers']; simp)
    (fun silent _ => data_effect other silent) (by simp) (by simp) (by simp)
    (fun m _ p => .inl (held_host H.host H.hosts H.switches.1 fun _ _ => by rw [H.records])) does
  intro row inside
  obtain ⟨target, plain, kind'⟩ := H.rings row inside
  refine ⟨target, plain, kind'.imp id fun ⟨timer, t, mem', payload⟩ => .inl ⟨timer, .inl ?_⟩⟩
  obtain ⟨g, sender, token⟩ := H.tokens t mem'
  rcases token with token | token
  · exact payload ▸ tokens.here still (List.mem_of_getElem? H.host) sender token
  · exact payload ▸ swifts.here still (List.mem_of_getElem? H.host) sender token

variable {base : Replies (Role Kept)}
  (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
  (enters : Into.Enters d Into.swiftly) (keeps : Listing reached) (listed : Listed image fix.identity)
  (includes : ∀ {input a plan timer}, reopening fix.content base .host input a plan timer → replies .host input a plan timer)
  (run : InRun d image (reads false net fits payloads) course fix .HostRemoteArrival (Answers image replies) reached)
  (given : Fits image net reached) (tokens : Tokens image net) (swifts : SwiftTokens image net)
  (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
  (held : buf.held = (hostStorage sentBits).timers)
  (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached))
include owned ids distinct enters keeps listed includes run given tokens swifts held rest'

/-- **A pause frame at a host, in a run with Swift.** -/
theorem swift_pause_frame (first : ∀ {input a plan timer}, pauseReplies fix.content .host input a plan timer →
      base .host input a plan timer) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Pauses := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have hostly : n.kind = .Host := hosted_by (Prod.mk.inj role).1
  obtain ⟨e, header, stored, frame⟩ := case
  obtain ⟨was, z, mid, seen, common, second⟩ := Into.swift_pause enters hostly call real.store stored frame ran
  obtain ⟨s, m, link, change, sets, ready, wake, left, after, timers, rows, F⟩ :=
    pause_heard real.whole real.store (pause_routed real.store stored frame common)
  have H := F.half (at_host (run.still there).counted F.host)
  have brings := (brought run there live.1 call stored).1
  have step := first (F.pauses (sentBits := sentBits) H brings frame)
  have wholeZ : z.local_node = none := H.whole.trans real.whole
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp H.host
  have now : (states z.hosts)[n.state_slot.val]? = some m := by rw [H.hosts, List.getElem?_set_self inside]
  have was' := class_paused real.whole H.host seen
  have ordinary : kindOf e.descriptor.kind ≠ .feedback := by rw [frame]; simp [kindOf]
  have rests : (shut s.pfc header.priority.val && !shut m.pfc header.priority.val) = false → shown = z → children = mid →
      ∃ seq rows req r, Shown buf image (Answers image replies) fix.marks before x shown (descriptor n) .HostRemoteArrival a
        children seq rows req r := by
    rintro closed rfl rfl
    refine half_shown owned ids distinct listed run given tokens swifts buf held rest' sync wf live mem owner role ran stored
      ordinary H rfl (includes ?_)
    have := half_does (sentBits := sentBits) (base := base) (s' := m) (ticks := []) brings step ?_ rfl (fun _ => rfl)
    · rwa [List.append_nil] at this
    · unfold Reopens
      rw [frame]
      dsimp only
      rw [ite_eq_right]
      · exact ⟨rfl, rfl⟩
      · change ¬(shut (unrecorded s.pfc) _ && !shut (unrecorded m.pfc) _) = true
        rw [shut_unrecorded, shut_unrecorded, closed]; simp
  cases was with
  | false => exact rests (by rw [← was']; rfl) second.1 second.2
  | true =>
  obtain ⟨open', seen', second⟩ := second
  have now' := class_paused wholeZ now seen'
  cases open' with
  | true => exact rests (by rw [← now']; simp) second.1 second.2
  | false =>
  have second : scalar.host.TransitionState.host_swift_resume_pfc z n a header.priority mid = ok (.Ok (), shown, children) := second
  unfold scalar.host.TransitionState.host_swift_resume_pfc at second
  obtain ⟨s', ticks, rows', R⟩ := swift_resumed wholeZ now (keeps there common) second
  have all := reopened_half H R
  have flows := (R.step.keeps (sel := s.roce_selective) H.restarts.counted).1.flows
  refine half_shown owned ids distinct listed run given tokens swifts buf held rest' sync wf live mem owner role ran stored
    ordinary all rfl (includes (half_does (sentBits := sentBits) brings step ?_ R.row flows))
  unfold Reopens
  rw [frame]
  dsimp only
  rw [ite_eq_left]
  · have := R.step
    rw [H.net] at this
    exact this
  · change (shut (unrecorded s.pfc) _ && !shut (unrecorded m.pfc) _) = true
    rw [shut_unrecorded, shut_unrecorded, ← was', ← now']; rfl

/-- **A credit return at a host, in a run with Swift.** -/
theorem swift_credit_return (first : ∀ {input a plan timer}, creditReplies fix.content .host input a plan timer →
      base .host input a plan timer) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Repays := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have hostly : n.kind = .Host := hosted_by (Prod.mk.inj role).1
  obtain ⟨e, header, stored, credits⟩ := case
  obtain ⟨z, mid, common, second⟩ := Into.swift_credit enters hostly call real.store stored credits ran
  obtain ⟨s, m, link, link1, credit, candidate, ready, wake, positions, left, after, records, timers, cursor, F⟩ :=
    repaid real.whole real.store (credit_routed real.store stored credits common)
  obtain ⟨rows, H⟩ := F.half (at_host (run.still there).counted F.host)
  have brings := (brought run there live.1 call stored).1
  have step := first (F.pays (sentBits := sentBits) own H brings credits)
  have wholeZ : z.local_node = none := H.whole.trans real.whole
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp H.host
  have now : (states z.hosts)[n.state_slot.val]? = some m := by rw [H.hosts, List.getElem?_set_self inside]
  have ordinary : kindOf e.descriptor.kind ≠ .feedback := by rw [credits]; simp [kindOf]
  unfold scalar.host.TransitionState.host_swift_resume_credit at second
  obtain ⟨⟨r, back⟩, lend, second⟩ := bound second
  cases r with
  | Err e => cases same second
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨m', host', _, vpfc, _⟩ := senders_lent wholeZ lend
  obtain rfl := Option.some.inj (now.symm.trans host')
  simp only [uncurry, lent_back lend, vpfc] at second
  have turn : (creditOf m.pfc = none ∧ shown = z ∧ children = mid) ∨ ∃ c, creditOf m.pfc = some c ∧
      scalar.host.TransitionState.swift_resume
        scalar.host.TransitionState.host_swift_resume_credit.closure.Insts.CoreOpsFunctionFnPairFlowIdShared3SwiftGeneratorResultBoolExecutionError
        z n a c mid = ok (.Ok (), shown, children) := by
    cases link' : m.pfc with
    | none => rw [link'] at second; cases same second; exact .inl ⟨rfl, rfl, rfl⟩
    | some l =>
      rw [link'] at second
      simp only [credit_state_read, bind_ok] at second
      cases has : creditOf (some l) with
      | none => rw [has] at second; cases same second; exact .inl ⟨rfl, rfl, rfl⟩
      | some c => rw [has] at second; exact .inr ⟨c, rfl, second⟩
  rcases turn with ⟨no, rfl, rfl⟩ | ⟨c, has, second⟩
  · refine half_shown owned ids distinct listed run given tokens swifts buf held rest' sync wf live mem owner role ran stored
      ordinary H rfl (includes ?_)
    have := half_does (sentBits := sentBits) (base := base) (s' := m) (ticks := []) brings step ?_ rfl (fun _ => rfl)
    · rwa [List.append_nil] at this
    · unfold Reopens
      rw [credits]
      have : creditOf (unrecorded m.pfc) = none := by rw [creditOf_unrecorded, no]
      change match creditOf (unrecorded m.pfc) with | some credit => _ | none => _
      rw [this]
      exact ⟨rfl, rfl⟩
  · obtain ⟨s', ticks, rows', R⟩ := swift_resumed wholeZ now (keeps there common) second
    have all := reopened_half H R
    have flows := (R.step.keeps (sel := s.roce_selective) H.restarts.counted).1.flows
    refine half_shown owned ids distinct listed run given tokens swifts buf held rest' sync wf live mem owner role ran stored
      ordinary all rfl (includes (half_does (sentBits := sentBits) brings step ?_ R.row flows))
    unfold Reopens
    rw [credits]
    have eq : creditOf (unrecorded m.pfc) = some c := by rw [creditOf_unrecorded, has]
    change match creditOf (unrecorded m.pfc) with | some credit => _ | none => _
    rw [eq]
    have := R.step
    rw [H.net] at this
    exact this

end Cases

end DispatchProof.HostArm
