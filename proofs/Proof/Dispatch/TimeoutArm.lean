import Proof.Dispatch.Scope
import Proof.Dispatch.HostArm
import Proof.Dispatch.HpccTimeout
import Proof.Dispatch.SelectiveTimeout
import Proof.Dispatch.SwiftTimeout

/-! # The arm of the queue pairs' timeouts

One body covers four transports: Go-back-N, selective repeat, HPCC and Swift.
`anyQp` chooses by the pair's own kind and by whether the host holds a selective
record for the flow. The TCP timeout is not covered. `Ran` names the handler
that ran. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## One arm from one handler theorem -/

/-- The two timers of a pair, and their handlers. -/
def PairTimer (h : model.TransitionHandler) (k : event.EventKind) : Prop :=
  h = .HostPacingTimer ∧ k = .PacingTimer ∨ h = .HostRetransmissionTimeout ∧ k = .RetransmissionTimeout

/-- **A timer arm on the states reached by the run.** The handler supplies a row change and a local step. -/
theorem ring_handles {h : model.TransitionHandler} {timer : event.EventKind} (timed : PairTimer h timer) {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {rule : Step (Role Kept)} {scope : MachineState (family (Role Kept)) → Prop}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (distinct : ∀ p, (course p).Nodup)
    (does : ∀ {x y s node a old out}, scope s → reached x s →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) s.pending →
      a.kind = timer → Real (hostStorage sentBits) x → descriptor node ∈ image.nodes → (descriptor node).kind = .host →
      (∀ m ∈ image.nodes, ∀ r, ((hostStorage sentBits).rows x m.kind)[m.stateSlot]? = some r →
        s.localState m = decode (R := Role Kept) ((hostStorage sentBits).table x) r) →
      node.id = a.target → d.ops.dispatch_into x node h a old = ok (.Ok (), y, out) →
      ∃ blank, blank.val = [] ∧ (image.packetIdentity a.payload.val).kind = .rocePacingTimer ∧
        ∃ R N ops token seq, Rung sentBits x y node.state_slot.val a R N ops token seq blank out ∧
          rule .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a N.rest ops token ∧
          Renewed R.rest N.rest ∧
          ∀ p ∈ token.toList, p ∈ R.queue ∨ (image.packetIdentity p).kind = .rocePacingTimer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix h
      (Alarms image rule) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesFrom buf image (Alarms image rule) fix.marks h scope := by
  intro x shown before n arm a old children slot prior this _ sync wf live mem owner role call read ran
  subst this
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) there
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have point := run.cuts there ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have quiet : ∀ e : Raw, e.kind = .PacingTimer ∨ e.kind = .RetransmissionTimeout ∨ e.kind = .TxReady → fix.marks e = false := by
    rintro e (kind | kind | kind) <;> exact run.quiet e (by simp [kind]) (by simp [kind]) (by simp [kind])
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have shape : handler arm = (.host, kind timer) := by rcases timed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = timer := by
    have := (Prod.mk.inj role).2
    rcases timed with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases k : a.kind <;> simp [k, kind] at this ⊢
  obtain ⟨blank, empty, carries, R, N, ops, token, seq, E, step, again, names⟩ := does prior there live kindA sync.valid.2.2.1 mem kindN
    (fun m mem _ at' => input (sync.arena m mem) at') own ran
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have place : (descriptor n).stateSlot = n.state_slot.val := rfl
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN place owner
  subst kindN place
  rw [slotted] at read
  have here := input read E.old
  exact E.shown owned ids distinct quiet buf held rest' sync wf live mem owner (by rw [kindA]; exact shape)
    (by rcases timed with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [kindA])
    carries here empty (here ▸ step) again (run.still there) point.map point.state (by rw [here]; exact names) stays

/-- **The arm of a timer**, from the handler's row theorem. -/
theorem timer_arm {h : model.TransitionHandler} {timer : event.EventKind} (timed : PairTimer h timer) {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {flowOf : Raw → Nat} {qp : Qp}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup) (tokens : Tokens image net)
    (does : ∀ {x y s node a old out}, reached x s →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) s.pending →
      a.kind = timer → Real (hostStorage sentBits) x → (descriptor node).kind = .host →
      node.id = a.target → d.ops.dispatch_into x node h a old = ok (.Ok (), y, out) →
      ∃ blank, blank.val = [] ∧ (image.packetIdentity a.payload.val).kind = .rocePacingTimer ∧
        Does sentBits flowOf qp x y node a blank out)
    (renewed : ∀ {x} {slot : Nat} {R : Row Kept} {a : Raw} {after ops token}, Still net x →
      (hosts sentBits x)[slot]? = some R →
      Renews flowOf qp .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a after ops token →
      Renewed R.rest after)
    (run : InRun d image (reads SPRAY net fits payloads) course fix h
      (Alarms image (Renews flowOf qp)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Alarms image (Renews flowOf qp)) fix.marks h := by
  refine ⟨Alarms.protocol ids oracle, HandlesFrom.everywhere (ring_handles (scope := fun _ => True) timed owned ids distinct ?_ run buf held rest')⟩
  intro x y s node a old out _ there live kind real _ host _ own ran
  obtain ⟨blank, empty, carries, R, N, ops, token, seq, E, step⟩ := does there live kind real host own ran
  have again := renewed (run.still there) E.old step
  exact ⟨blank, empty, carries, R, N, ops, token, seq, E, step, again, Renews.wakes step tokens (run.still there) E.old again⟩

/-! ## The four transports together -/

/-- The host holds no selective record for the flow. -/
def plain (sel : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) : Prop :=
  ∀ state, sel = some state → scalar.flow_position
    roce_selective.RoceSelectiveSenderState.Insts.Days_executorScalarOfFlow state.senders flow = ok none

/-- **The timeout of a pair of any of the four transports.** -/
def anyQp : Qp := fun net flow sel position g a out =>
  (plain sel flow ∧ roceQp net flow sel position g a out) ∨
    selectiveQp net flow sel position g a out ∨ hpccQp net flow sel position g a out ∨
    swiftQp net flow sel position g a out

private theorem not_both {net : image.SimulationImage} {flow : event.FlowId}
    {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw} {out : Option Renewal}
    (none' : plain sel flow) (step : selectiveQp net flow sel position g a out) : False := by
  obtain ⟨_, _, _, _, found, _⟩ := step
  have look := found_of_mut found
  cases sel with
  | none => cases same look
  | some state =>
    have search := none' state rfl
    unfold roce_selective.HostSelectiveRoceState.senders at search
    simp only [scalar.selective.find_sender, SelectiveProof.deref_refines, bind_ok, search] at look
    cases same look

theorem anyQp_unique {net : image.SimulationImage} {flow : event.FlowId}
    {sel : Option roce_selective.HostSelectiveRoceState}
    {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {out out' : Option Renewal} (left : anyQp net flow sel position g a out)
    (right : anyQp net flow sel position g a out') : out = out' := by
  have kinds : ∀ {j k : image.FlowGeneratorKind}, g.kind = j → g.kind = k → j = k :=
    fun h1 h2 => h1.symm.trans h2
  rcases left with ⟨p, left⟩ | left | left | left <;> rcases right with ⟨p', right⟩ | right | right | right
  · exact roceQp_unique left right
  · exact (not_both p right).elim
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · exact (not_both p' left).elim
  · exact selectiveQp_unique left right
  · obtain ⟨_, _, _, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, _, _, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, _, _, k', _⟩ := right; cases kinds k k'
  · exact hpccQp_unique left right
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, _, _, k', _⟩ := right; cases kinds k k'
  · obtain ⟨_, k, _⟩ := left; obtain ⟨_, k', _⟩ := right; cases kinds k k'
  · exact swiftQp_unique left right

/-- None of the four is TCP. -/
theorem anyQp_pair {net : image.SimulationImage} {flow : event.FlowId}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState}
    {a : Raw} {out : Option Renewal} (step : anyQp net flow sel position g a out) :
    ∀ t, g.kind ≠ .Tcp t := by
  intro t is
  rcases step with ⟨_, _, kind, _⟩ | ⟨_, _, _, kind, _⟩ | ⟨_, kind, _⟩ | ⟨_, kind, _⟩ <;> cases kind.symm.trans is

/-! ## A sender that is done -/

/-- **A live timeout of a selective pair finds a packet in flight**, so a pair that is done takes none. -/
theorem selectiveQp_live {net : image.SimulationImage} {flow : event.FlowId}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {g : image.FlowGeneratorState}
    {a : Raw} {new : Renewal} (step : selectiveQp net flow sel position g a (some new)) (own : g.flow = flow)
    (counted : Counted sel g) : ¬Idle g := by
  intro idle
  subst own
  unfold Counted at counted
  obtain ⟨r, s, back, kind, found, live, _⟩ := step
  rw [kind] at counted
  obtain ⟨total, _, counts, _, _⟩ := counted.2 s back found
  have none := counts.within.trans (counts.all idle)
  unfold roce_selective.live_selective_timeout at live
  split at live <;> [simp at live; skip]
  split at live <;> [scalar_tac; simp at live]

/-- **What a timer keeps of the pair and of the host's selective records.** -/
structure Spares (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) (new : Renewal) : Prop where
  fixed : fixedOf new.generator = fixedOf g
  records : recorded new.selective = recorded sel
  others : ∀ other, Counted sel other → Counted new.selective other
  counted : Counted new.selective new.generator
  /-- A pair that was done is still done. -/
  rests : Idle g → Idle new.generator

/-- **What a step keeps in which the pair may send a packet**: like `Spares`, but it says nothing of a second sender with the
    flow of the pair. No host has one. -/
structure Advanced (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) (new : Renewal) : Prop where
  fixed : fixedOf new.generator = fixedOf g
  records : recorded new.selective = recorded sel
  others : ∀ other, other.flow ≠ g.flow → Counted sel other → Counted new.selective other
  counted : Counted new.selective new.generator
  rests : Idle g → Idle new.generator

theorem Spares.advanced {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState} {new : Renewal}
    (S : Spares sel g new) : Advanced sel g new := ⟨S.fixed, S.records, fun other _ => S.others other, S.counted, S.rests⟩

/-- **The card of the host stays in order**: the pair at `position` took its step, and `reseat` set its place. -/
theorem Placed.carded {kept after : Kept} {flow : event.FlowId} {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {new : Renewal} {ends : Option image.SwiftHostReceivers} (placed : Placed kept flow position g a new after ends)
    (here : kept.state.generators.val[position.val]? = some g) (own : g.flow = flow) (same : new.generator.flow = g.flow) :
    Carded kept after := by
  obtain ⟨class', waited, pfc, prio, was, run, rfl⟩ := placed
  intro old turns
  have card := Attended.reseat (net := kept.net) (port := kept.state.pfc) old here same (own ▸ prio) was run
  refine ⟨?_, ?_⟩
  · change Attended kept.net (kept.state.generators.set position new.generator).val (waitingOf pfc)
    rw [alloc.vec.Vec.set_val_eq]; exact card.1
  · change turnsOf (kept.state.generators.set position new.generator).val.length pfc = true
    rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact card.2 _ turns

/-- **A timer keeps what the run says of the senders**, if the step of the pair spares its record. -/
theorem renewed_step {flow : event.FlowId} {position : Usize} {g : image.FlowGeneratorState} {a : Raw} {new : Renewal}
    {kept after : Kept} {ends : Option image.SwiftHostReceivers} (placed : Placed kept flow position g a new after ends)
    (here : kept.state.generators.val[position.val]? = some g) (own : g.flow = flow)
    (spares : Spares kept.state.roce_selective g new)
    (pair : ∀ t, g.kind ≠ .Tcp t)
    (receivers : receiversOf { kept.state with swift_receivers := ends } = receiversOf kept.state := by rfl) : Renewed kept after := by
  obtain ⟨fixed, records, others, mine, rests⟩ := spares
  have card := placed.carded here own (congrArg Prod.fst fixed)
  obtain ⟨class', waited, pfc, prio, was, run, rfl⟩ := placed
  refine .sends (fun j g0 there idle => ?_) (fun all g0 mem => ?_) ?_ records rfl receivers
    (fun j g0 g1 there now ⟨t, kind⟩ => ?_) card
    (fun old => by simpa only [alloc.vec.Vec.set_val_eq] using Boarded.write old here fixed fun t kind => absurd kind (pair t))
  · by_cases same' : position.val = j
    · subst same'
      obtain rfl := Option.some.inj (here.symm.trans there)
      refine ⟨new.generator, ?_, congrArg Prod.fst fixed, rests idle⟩
      simp only [alloc.vec.Vec.set_val_eq]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1
    refine ⟨g0, ?_, rfl, idle⟩
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne same']
    exact there
  · simp only [alloc.vec.Vec.set_val_eq] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact others g0 (all g0 old)
    · exact mine
  · simp only [alloc.vec.Vec.set_val_eq]
    exact set_view here _ fixed
  · have away : position.val ≠ j := by
      rintro rfl
      obtain rfl := Option.some.inj (here.symm.trans there)
      exact pair t kind
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne away] at now
    obtain rfl := Option.some.inj (there.symm.trans now)
    exact .same

/-- **A timer of a pair keeps what the run says of the senders.** -/
theorem renewed_of {qp : Qp} {net : image.SimulationImage} {x : Rust} (still : Still net x)
    (spares : ∀ {net flow sel position g a new}, qp net flow sel position g a (some new) →
      g.flow = flow → Counted sel g → Spares sel g new)
    (pair : ∀ {net flow sel position g a out}, qp net flow sel position g a out → ∀ t, g.kind ≠ .Tcp t)
    {flowOf : Raw → Nat} {slot : Nat} {R : Row Kept} {a : Raw}
    {after : Kept} {ops : List (event.EventKind × U64)} {token : Option Nat} (at' : (hosts sentBits x)[slot]? = some R)
    (step : Renews flowOf qp .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a after ops token) :
    Renewed R.rest after := by
  obtain ⟨flow, position, i, g, out, _, index, first, here, step, result⟩ := step
  change R.rest.index = some i at index
  change R.rest.state.generators.val[position.val]? = some g at here
  cases out with
  | none =>
    rw [result.1]
    exact .receives rfl rfl rfl id rfl (.still rfl rfl fun _ round => round) rfl
  | some new =>
    have own : g.flow = flow :=
      still.finds.row at' (by unfold othersOf; rw [index]; rfl) (first_position_of first) here
    have counted := still.counted.row at' g (List.mem_of_getElem? here)
    exact renewed_step result.2.1 here own (spares step own counted) (pair step)

/-- **Which handler ran.** The dispatcher picks one of the four by the token's
    packet and, for RoCE, by the host's selective records. -/
inductive Ran (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (blank out : Children) : Prop
  | goBackN (alone : ∀ s e, (states x.hosts)[node.state_slot.val]? = some s →
        packets x a.payload.val = some e → plain s.roce_selective e.descriptor.flow)
      (run : scalar.host.timeout.TransitionState.host_roce_timeout x node a blank = ok (.Ok (), y, out))
  | selective (e : StoreSpec.Entry image.PacketDescriptor) (read : packets x a.payload.val = some e)
      (run : scalar.host.timeout.TransitionState.host_roce_selective_timeout x node a e.descriptor.flow
        blank = ok (.Ok (), y, out))
  | hpcc (run : scalar.host.timeout.TransitionState.host_hpcc_timeout x node a blank = ok (.Ok (), y, out))
  | swift (run : scalar.host.timeout.TransitionState.host_swift_timeout x node a blank = ok (.Ok (), y, out))

/-- The same run, up to the shape of its host store. A borrow of a pair that is
    only read gives this. -/
structure SameRun (sentBits : SentBits) (x z : Rust) : Prop where
  rows : hosts sentBits z = hosts sentBits x
  stored : states z.hosts = states x.hosts
  rest : ∃ store, z = { x with hosts := store } ∧ tabled store = tabled x.hosts

theorem SameRun.refl (x : Rust) : SameRun sentBits x x := ⟨rfl, rfl, x.hosts, rfl, rfl⟩

theorem SameRun.real {x z : Rust} (same : SameRun sentBits x z) (real : Real (hostStorage sentBits) x) :
    Real (hostStorage sentBits) z := by
  obtain ⟨rows, _, store, rfl, _⟩ := same
  have all : ∀ k, (hostStorage sentBits).rows { x with hosts := store } k = (hostStorage sentBits).rows x k := by
    intro k; cases k with
    | host => exact rows
    | switch => rfl
  refine ⟨real.whole, real.single, real.store, fun p e stored => ?_, fun p e stored gone k r mem => ?_, real.leaves⟩
  · have := real.counted p e stored
    simp only [serving, all] at this ⊢
    exact this
  · exact real.idle p e stored gone k r (all k ▸ mem)

theorem SameRun.still {net : image.SimulationImage} {x z : Rust} (same : SameRun sentBits x z) (still : Still net x) : Still net z := by
  obtain ⟨rows, stored, store, rfl, form⟩ := same
  exact still.quiet rfl (AddsPaths.of rfl rfl)
    ⟨by simp only [senders, stored], by rw [others_rows sentBits, rows, ← others_rows sentBits], rfl, ⟨rfl, rfl, form⟩⟩

/-- A call after such a borrow is a call of the first run. -/
theorem SameRun.does {flowOf : Raw → Nat} {qp : Qp} {x z y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (same : SameRun sentBits x z) (run : Does sentBits flowOf qp z y node a blank out) :
    Does sentBits flowOf qp x y node a blank out := by
  obtain ⟨rows, stored, store, rfl, form⟩ := same
  obtain ⟨R, N, ops, token, seq, E, step⟩ := run
  have rows' : (hostStorage sentBits).rows { x with hosts := store } .host = (hostStorage sentBits).rows x .host := rows
  exact ⟨R, N, ops, token, seq, ⟨rows' ▸ E.old, rows' ▸ E.own, E.switches, E.same, E.ids, E.start, E.sent,
    E.stored, E.whole, E.single, E.timers, E.net, E.choices, ⟨E.calm.1, E.calm.2, E.calm.3.trans form⟩,
    fun n p => (E.records n p).trans (by simp only [HostArm.held, stored]), E.silent⟩, step⟩

/-- A step of one protocol is a step of the four. -/
private theorem widen {flowOf : Raw → Nat} {qp : Qp} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (run : Does sentBits flowOf qp x y node a blank out)
    (into : ∀ {flow position g res} {s : image.HostState}, flow.val = flowOf a →
      (states x.hosts)[node.state_slot.val]? = some s →
      qp x.image flow s.roce_selective position g a res →
      anyQp x.image flow s.roce_selective position g a res) :
    Does sentBits flowOf anyQp x y node a blank out := by
  obtain ⟨R, N, ops, token, seq, E, flow, position, i, g, res, names, index, first, at', step, result⟩ := run
  refine ⟨R, N, ops, token, seq, E, flow, position, i, g, res, names, index, first, at', ?_, result⟩
  have old := E.old
  change (hosts sentBits x)[node.state_slot.val]? = some R at old
  rw [hosts, List.getElem?_mapIdx] at old
  cases here : (states x.hosts)[node.state_slot.val]? with
  | none => rw [here] at old; cases old
  | some s =>
    rw [here] at old
    obtain rfl := Option.some.inj old
    exact into (s := s) names here step

/-- **Every handler of the four takes the common step.** -/
theorem Ran.does {flowOf : Raw → Nat} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} (ran : Ran x y node a blank out) (real : Real (hostStorage sentBits) x)
    (still : Still x.image x) (owner : node.id = a.target)
    (known : ∀ e, packets x a.payload.val = some e → e.descriptor.flow.val = flowOf a) :
    Does sentBits flowOf anyQp x y node a blank out := by
  cases ran with
  | goBackN alone run =>
    obtain ⟨e, stored⟩ : ∃ e, packets x a.payload.val = some e := by
      unfold scalar.host.timeout.TransitionState.host_roce_timeout at run
      obtain ⟨⟨r, _, _, _⟩, expire, run⟩ := bound run
      cases r with
      | Err e => simp at run
      | Ok armed =>
      unfold scalar.host.timeout.TransitionState.roce_expire at expire
      obtain ⟨p, read, expire⟩ := bound expire
      cases p with
      | Ok p => obtain ⟨e, stored, _⟩ := packet_read real.store read; exact ⟨e, stored⟩
      | Err e => simp at expire
    refine widen (roce_rung real still owner known run) fun {flow _ _ _ _} token here step => .inl ⟨?_, step⟩
    obtain rfl : flow = e.descriptor.flow := UScalar.eq_of_val_eq (token.trans (known e stored).symm)
    exact alone _ e here stored
  | selective e read run =>
    exact widen (selective_rung real still owner (known e read) run) fun _ _ step => .inr (.inl step)
  | hpcc run => exact widen (hpcc_rung real still owner known run) fun _ _ step => .inr (.inr (.inl step))
  | swift run => exact widen (swift_rung real still owner known run) fun _ _ step => .inr (.inr (.inr step))

/-- The flow of the token, from the image's packet table. -/
def tokenFlow (image : SimulationImage (family (Role Kept))) (a : Raw) : Nat :=
  (image.packetIdentity a.payload.val).flow

/-- The timers with a queue pair's token, in the image. -/
def Ticks (image : SimulationImage (family (Role Kept))) (a : Raw) : Prop :=
  (image.packetIdentity a.payload.val).kind = .rocePacingTimer

/-- A timer identified by its immutable loaded packet. -/
def TimedBy (image : SimulationImage (family (Role Kept))) (loaded : Nat → Option Content)
    (kind : RustTime.image.PacketKind) (a : Raw) : Prop :=
  Ticks image a ∧ ∃ u, loaded a.payload.val = some u ∧ u.2.kind = kind

/-- The timers of queue pairs: the packet is a token, and not that of a departure event of a sender with BBR. -/
def PairTimed (image : SimulationImage (family (Role Kept))) (loaded : Nat → Option Content) (a : Raw) : Prop :=
  Ticks image a ∧ ¬TimedBy image loaded .TcpPacingTimer a

/-- The timer carries the token of a pair. -/
def Tokened (x : Rust) (a : Raw) : Prop :=
  ∃ e, packets x a.payload.val = some e ∧ kindOf e.descriptor.kind = .rocePacingTimer

/-- **The timeouts of the four transports.** `routed` is the only premise about
    the code in front of the handlers. `TimeoutRoute.lean` proves it for the
    shipped dispatcher. `listed` says
    that the image's packet table holds what the run fixed, so a stored token has
    the image's flow. `spares` is what the four handlers owe for the run. -/
theorem queue_pair_timeouts {image : SimulationImage (family (Role Kept))} {A Y : Type}
    {d : Driver A Rust Y}
    {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup) (tokens : Tokens image net)
    (routed : ∀ {x y s node a old out}, reached x s →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) s.pending →
      a.kind = .RetransmissionTimeout → Real (hostStorage sentBits) x → (descriptor node).kind = .host →
      d.ops.dispatch_into x node .HostRetransmissionTimeout a old = ok (.Ok (), y, out) →
      ∃ blank z, blank.val = [] ∧ Tokened x a ∧ SameRun sentBits x z ∧ Ran z y node a blank out)
    (listed : Listed image fix.identity)
    (spares : ∀ {net flow sel position g a new}, anyQp net flow sel position g a (some new) →
      g.flow = flow → Counted sel g → Spares sel g new)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRetransmissionTimeout
      (Alarms image (Renews (tokenFlow image) anyQp)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Alarms image (Renews (tokenFlow image) anyQp)) fix.marks .HostRetransmissionTimeout := by
  refine timer_arm (.inr ⟨rfl, rfl⟩) owned ids oracle distinct tokens (fun {x _ _ _ a _ _} there live due real host owner ran => ?_)
    (fun still => renewed_of still spares anyQp_pair) run buf held rest'
  obtain ⟨blank, z, empty, ⟨e, token, data⟩, same, ran⟩ := routed there live due real host ran
  have store : packets z = packets x := by obtain ⟨_, _, _, rfl, _⟩ := same; rfl
  have named : ∀ e, packets x a.payload.val = some e → image.packetIdentity a.payload.val =
      ⟨a.payload.val, e.descriptor.flow.val, e.descriptor.size_bytes.val, kindOf e.descriptor.kind⟩ :=
    fun v stored => by
      obtain rfl := Option.some.inj (stored.symm.trans token)
      have plain : (factsOf v.descriptor).kind ≠ .roceTrimmed := by
        change kindOf v.descriptor.kind ≠ _
        rw [data]; decide
      exact listed.packet (run.known there _ (factsOf v.descriptor) (by
        change (packets x _).map (fun e => (factsOf e.descriptor).original net) = _
        rw [stored, Option.map_some, Facts.intact plain]))
  have still' : SameRun sentBits _ z → Still z.image z := fun same => by
    have on := same.still (run.still there)
    exact on.image.symm ▸ on
  refine ⟨blank, empty, ?_, same.does (ran.does (same.real real) (still' same) owner fun e stored => ?_)⟩
  · rw [named e token]; exact data
  · unfold tokenFlow
    rw [named e (store ▸ stored)]

end DispatchProof.HostArm
