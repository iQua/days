import Proof.Dispatch.Reaction
import Proof.Dispatch.Scope
import Proof.Dispatch.StagePair
import Proof.Dispatch.StageStatic
import Proof.Dispatch.FeedbackArrival

/-! # Feedback at its sender, as a case of `host_remote_arrival`

`pairReplies` is the step of a host when feedback of a queue pair arrives. Its first part is the reaction of the pair, its new
place at the card, its next timers, and the question to the card. Its second part is the end of the pair for the stages that
wait for it. `pair_feedback` proves that the shipped engine takes this step, for each protocol whose handler does what
`Heard` says and whose reaction keeps what `Spared` says. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The step -/

/-- **What feedback of a queue pair does to its host.** The first pair of the packet's flow reacts. `after` is the host after
    that, and `token` the packet that the host's next token names, if the host gets one. No packet joins the queue. If the
    feedback ends the pair, the stages that were waiting for it start. -/
def pairReplies (sent : Sent) (carried : Carried) (hears : Hears) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet position i g out after token c ms first, Brings sent a packet ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      hears input.privateState.rest.net packet (carried a.payload.val a.target.val).1 input.privateState.rest.state.roce_selective
        input.privateState.rest.state.pfc position g a out ∧
      Placed { input.privateState.rest with state := { input.privateState.rest.state with pfc := out.link } } packet.flow position
        g a out.toRenewal after ∧
      token.map (·.val) = tokenAt input after ∧
      first = { rest := after, wake := input.privateState.wake || token.isSome, waiting := input.privateState.waiting
                join := ⟨false, [], [], [], input.serviceQueue⟩, ops := reactionOps a out token, ends := some .Feedback } ∧
      PairFollows input.privateState.rest.net a.target a.key.time_ns out.ended packet (boardAfter input first i) ms c ∧
      plan = withStarts first i c ms ∧
      timer = out.superseded.map fun t => ⟨.roce out.token.val, t.val⟩

/-- **The step has one result**, if the protocol's reaction has. -/
theorem pairReplies_once {sent : Sent} {carried : Carried} {hears : Hears}
    (unique : ∀ {net packet hops sel link position g a out out'}, hears net packet hops sel link position g a out →
      hears net packet hops sel link position g a out' → out = out') :
    ∀ {k input a plan plan' timer timer'}, pairReplies sent carried hears k input a plan timer →
      pairReplies sent carried hears k input a plan' timer' → plan = plan' ∧ timer = timer' := by
  intro k input a plan plan' timer timer' one two
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨packet, position, i, g, out, after, token, c, ms, first, brings, index, find, at', step, placed, named, rfl, follows, rfl, rfl⟩ := one
  obtain ⟨packet', position', i', g', out', after', token', c', ms', first', brings', index', find', at'', step', placed', named',
    rfl, follows', rfl, rfl⟩ := two
  obtain rfl := brings.once brings'
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain rfl := Option.some.inj (Prod.mk.inj (same (find.symm.trans find'))).1
  obtain rfl := Option.some.inj (at'.symm.trans at'')
  obtain rfl := unique step step'
  obtain rfl := placed.once placed'
  obtain rfl : token = token' := by
    have := named.trans named'.symm
    cases token <;> cases token' <;> simp at this ⊢
    exact UScalar.eq_of_val_eq this
  obtain ⟨rfl, rfl⟩ := follows.once follows'
  exact ⟨rfl, rfl⟩

/-- A packet can also bring a bitmap and the sender can occupy a private table. -/
abbrev Listener := Option image.SackReply → Option image.SwiftHostReceivers → Option image.SwiftHostReceivers → Hears

def unchangedEnds (hears : Hears) : Listener := fun _ was after net packet hops sel link position g a out =>
  after = was ∧ hears net packet hops sel link position g a out

def heardBy (sent : Sent) (carried : Carried) (hears : Listener) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ packet position i g out ends after token c ms first, Brings sent a packet ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      hears (carried a.payload.val a.target.val).3 input.privateState.rest.state.swift_receivers ends
        input.privateState.rest.net packet (carried a.payload.val a.target.val).1 input.privateState.rest.state.roce_selective
        input.privateState.rest.state.pfc position g a out ∧
      Placed { input.privateState.rest with state := { input.privateState.rest.state with pfc := out.link } } packet.flow position
        g a out.toRenewal after ends ∧
      token.map (·.val) = tokenAt input after ∧
      first = { rest := after, wake := input.privateState.wake || token.isSome, waiting := input.privateState.waiting
                join := ⟨false, [], [], [], input.serviceQueue⟩, ops := reactionOps a out token, ends := some .Feedback } ∧
      PairFollows input.privateState.rest.net a.target a.key.time_ns out.ended packet (boardAfter input first i) ms c ∧
      plan = withStarts first i c ms ∧
      timer = out.superseded.map fun t => ⟨.roce out.token.val, t.val⟩

/-- **The step has one result**, if the protocol's reaction has. -/
theorem heardBy_once {sent : Sent} {carried : Carried} {hears : Listener}
    (unique : ∀ {bits was ends ends' net packet hops sel link position g a out out'},
      hears bits was ends net packet hops sel link position g a out →
      hears bits was ends' net packet hops sel link position g a out' → out = out' ∧ ends = ends') :
    ∀ {k input a plan plan' timer timer'}, heardBy sent carried hears k input a plan timer →
      heardBy sent carried hears k input a plan' timer' → plan = plan' ∧ timer = timer' := by
  intro k input a plan plan' timer timer' one two
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨packet, position, i, g, out, ends, after, token, c, ms, first, brings, index, find, at', step, placed, named, rfl, follows, rfl, rfl⟩ := one
  obtain ⟨packet', position', i', g', out', ends', after', token', c', ms', first', brings', index', find', at'', step', placed', named',
    rfl, follows', rfl, rfl⟩ := two
  obtain rfl := brings.once brings'
  obtain rfl := Option.some.inj (index.symm.trans index')
  obtain rfl := Option.some.inj (Prod.mk.inj (same (find.symm.trans find'))).1
  obtain rfl := Option.some.inj (at'.symm.trans at'')
  obtain ⟨rfl, rfl⟩ := unique step step'
  obtain rfl := placed.once placed'
  obtain rfl : token = token' := by
    have := named.trans named'.symm
    cases token <;> cases token' <;> simp at this ⊢
    exact UScalar.eq_of_val_eq this
  obtain ⟨rfl, rfl⟩ := follows.once follows'
  exact ⟨rfl, rfl⟩

/-! ## What a protocol owes -/

/-- **What one protocol's reaction keeps of its pair and of the selective records of the host**, and what becomes of the
    timeout of the pair. -/
structure Preserved (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) (out : Reaction) :
    Prop where
  fixed : fixedOf out.generator = fixedOf g
  over : Idle g → Idle out.generator
  pair : ∀ t, g.kind ≠ .Tcp t
  token : tokenIn (fixedOf g) = some out.token
  records : recorded out.selective = recorded sel
  kept : ∀ f, f ≠ g.flow → recordFor out.selective f = recordFor sel f
  others : ∀ h, Counted sel h → Counted out.selective h
  counted : Counted out.selective out.generator
  quits : out.ended ≠ none → Idle out.generator ∧ armedOf out.selective out.generator = none

structure Spared (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) (a : Raw) (out : Reaction) extends
    Preserved sel g out where
  ordinary : (fixedOf g).2.isFalcon = false
  swap : ∀ seq, Swap a.target.val a.key.time_ns.val (armedOf sel g) (armedOf out.selective out.generator)
    (out.superseded.map fun t => ⟨.roce out.token.val, t.val⟩)
    ((emits a seq (asks a.target out.token out.tick out.deadline)).filter fun child => child.kind == .retransmissionTimeout)
/-- **What the shipped handler of one protocol did**: the reaction, the question to the card, and the end of the pair. -/
def Heard (SPRAY : Bool) (hears : Hears) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (blank children : Children) : Prop :=
  ∃ (e : StoreSpec.Entry image.PacketDescriptor) (z w : Rust) (after mid : Children) (s : image.HostState)
    (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState) (position : Usize) (out : Reaction)
    (link : Option image.HostPfcState) (cursor : U64), packets x a.payload.val = some e ∧
    kindOf e.descriptor.kind = .feedback ∧
    Reacted hears x z node a e.descriptor blank after s i g position out link cursor ∧
    scalar.host.TransitionState.ask_card z node a after = ok (.Ok (), w, mid) ∧
    AfterPair SPRAY w y node a e.descriptor out.ended mid children

/-- The contract of the handler before the queue owner sees the request. -/
structure Reacts (image : SimulationImage HostRoles) (s : RustTime.image.HostState)
    (g : RustTime.image.FlowGeneratorState) (a : Raw) (out : Reaction)
    (ends : Option RustTime.image.SwiftHostReceivers) extends Preserved s.roce_selective g out where
  receivers : receiversOf { s with swift_receivers := ends } = receiversOf s
  bitmaps : ∀ p, p ≠ a.payload.val → replyIn (bitmapsOf ends) p = replyIn (bitmapsOf s.swift_receivers) p
  swap : ∀ seq, HostExchange image a.target.val g.flow.val a.key.time_ns.val
    (withoutBitmaps s.swift_receivers) (withoutBitmaps ends) (armedOf s.roce_selective g) (armedOf out.selective out.generator)
    (out.superseded.map fun t => ⟨.roce out.token.val, t.val⟩)
    ((emits a seq (asks a.target out.token out.tick out.deadline)).filter fun child => child.kind == .retransmissionTimeout)

def ReactionAt (model : SimulationImage HostRoles) (SPRAY : Bool) (hears : Listener) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (blank children : Children) : Prop :=
  ∃ (e : StoreSpec.Entry image.PacketDescriptor) (z w : Rust) (after mid : Children) (s : image.HostState)
    (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState) (position : Usize) (out : Reaction)
    (link : Option image.HostPfcState) (cursor : U64) (ends : Option image.SwiftHostReceivers), packets x a.payload.val = some e ∧
    kindOf e.descriptor.kind = .feedback ∧
    Reacted (hears (replyIn (bitmapsOf s.swift_receivers) a.payload.val) (withoutBitmaps s.swift_receivers)
      (withoutBitmaps ends)) x z node a e.descriptor blank after s i g position out link cursor ends ∧
    scalar.host.TransitionState.ask_card z node a after = ok (.Ok (), w, mid) ∧
    AfterPair SPRAY w y node a e.descriptor out.ended mid children ∧
    (a.key.time_ns.val ≤ model.stopTimeNs → g.flow = e.descriptor.flow → Counted s.roce_selective g →
      (∀ n size total, (factsOf e.descriptor).edge = some n → grid g = some (size, total) → Edge size total n) →
      Reacts model s g a out ends)

/-! ## From the call to the step -/

/-- The token of the card is no timer. -/
private theorem no_timer {a : Raw} {seq : Nat} {out : Reaction} {token : Option event.PayloadId} :
    ((emits a seq (reactionOps a out token)).filter fun child => child.kind == .retransmissionTimeout) =
      (emits a seq (asks a.target out.token out.tick out.deadline)).filter fun child => child.kind == .retransmissionTimeout := by
  unfold reactionOps
  rw [emits_append, List.filter_append]
  have : (emits a (seq + (asks a.target out.token out.tick out.deadline).length)
      (token.toList.map fun p => (⟨a.target, .TxReady, p, a.key.time_ns⟩ : scalar.ChildEmission))).filter
        (fun child => child.kind == .retransmissionTimeout) = [] := by
    cases token <;> rfl
  rw [this, List.append_nil]

/-- **What the reaction keeps for the run**: it writes one sender, its record, and the card. -/
private theorem Preserved.renewed {indices : List stage_index.HostStageSlot} {ledger ledger' : Ledger}
    {net net' : RustTime.image.SimulationImage} {slot : Nat} {s s' : RustTime.image.HostState} {position : Usize}
    {g : RustTime.image.FlowGeneratorState} {out : Reaction} (at' : s.generators.val[position.val]? = some g)
    (write : s'.generators = s.generators.set position out.generator) (sel : s'.roce_selective = out.selective)
    (P : Preserved s.roce_selective g out) (receivers : receiversOf s' = receiversOf s) (stages : s'.stages = s.stages)
    (table : scores s'.tcp_receivers = scores s.tcp_receivers)
    (card : Carded (row sentBits indices ledger net slot s).rest (row sentBits indices ledger' net' slot s').rest) :
    Renewed (row sentBits indices ledger net slot s).rest (row sentBits indices ledger' net' slot s').rest := by
  have list : s'.generators.val = s.generators.val.set position.val out.generator := by rw [write]; simp
  obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp at'
  refine .sends (fun i g0 old done => ?_) (fun all g0 mem => ?_) ?_ ((congrArg recorded sel).trans P.records) rfl
    ((receivers_erased s').trans (receivers.trans (receivers_erased s).symm))
    (fun i g0 g1 old now tcp => ?_) card
    (fun old => by
      simp only [row, erase, scores_withoutOptions, list, table] at old ⊢
      exact Boarded.write old at' P.fixed fun t kind => absurd kind (P.pair t)) (.of stages) (.still (congrArg (·.val) stages) rfl)
    (by simp only [row, erase, scores_withoutOptions, table])
    (by simp only [row, erase, scores_withoutOptions, table])
  · change s.generators.val[i]? = some g0 at old
    change ∃ g1 : RustTime.image.FlowGeneratorState, s'.generators.val[i]? = some g1 ∧ _
    rw [list]
    by_cases eq : position.val = i
    · subst eq
      obtain rfl := Option.some.inj (at'.symm.trans old)
      exact ⟨out.generator, List.getElem?_set_self inside, congrArg Prod.fst P.fixed, P.over done⟩
    · exact ⟨g0, by rw [List.getElem?_set_ne eq]; exact old, rfl, done⟩
  · change g0 ∈ s'.generators.val at mem
    change Counted s'.roce_selective g0
    rw [list] at mem
    rw [sel]
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact P.others g0 (all g0 old)
    · exact P.counted
  · change s'.generators.val.map fixedOf = s.generators.val.map fixedOf
    rw [list]; exact set_view at' fixedOf P.fixed
  · change s.generators.val[i]? = some g0 at old
    change s'.generators.val[i]? = some g1 at now
    rw [list] at now
    by_cases eq : position.val = i
    · subst eq
      obtain rfl := Option.some.inj (at'.symm.trans old)
      exact tcp.elim fun t kind => (P.pair t kind).elim
    · rw [List.getElem?_set_ne eq] at now
      obtain rfl := Option.some.inj (old.symm.trans now)
      exact .same

/-- The record that a packet brings to a host is the one that the model names. -/
private theorem carried_here {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {body : Body (family (Role Kept))}
    {arm : model.TransitionHandler} {course : Course} {reached : Reached Kept}
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm body reached)
    {x : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
    {s : RustTime.image.HostState} (there : reached x before) (pending : project fix.marks a ∈ before.pending)
    (call : a.kind = .RemoteArrival) (mem : descriptor n ∈ image.nodes) (owner : (descriptor n).id = a.target.val)
    (kindN : (descriptor n).kind = .host) (host : (states x.hosts)[n.state_slot.val]? = some s) :
    (fix.carried a.payload.val a.target.val).1 = recordIn (recordsOf s.pfc) a.payload.val ∧
    (fix.carried a.payload.val a.target.val).3 = replyIn (bitmapsOf s.swift_receivers) a.payload.val := by
  have flying := run.flying there _ pending (.inl (by change kind a.kind = _; rw [call]; rfl)) _ mem owner
  change HostArm.held x (descriptor n) a.payload.val = fix.carried a.payload.val (descriptor n).id at flying
  rw [← owner, ← flying]
  unfold HostArm.held
  rw [kindN]
  dsimp only
  rw [show (states x.hosts)[(descriptor n).stateSlot]? = some s from host]
  exact ⟨rfl, rfl⟩

/-- The common feedback arm, including reactions that write an endpoint map. -/
theorem reactions {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept} {hears : Listener}
    {scope : MachineState HostRoles → Prop}
    {case : Rust → RustTime.image.NodeDescriptor → Raw → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (includes : ∀ {input a plan timer}, heardBy fix.content fix.carried hears .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (heard : ∀ {x y : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
      {old children : Children}, scope before → reached x before → Synced image (view (hostStorage sentBits)
        image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before →
      IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project fix.marks a) before.pending →
      descriptor n ∈ image.nodes → case x n a →
      n.id = a.target → handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind) → d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), y, children) →
      ∃ S blank, Releasing S SPRAY net ∧ blank.val = [] ∧ ReactionAt image S hears x y n a blank children)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesFrom buf image (Answers image replies) fix.marks .HostRemoteArrival scope case := by
  intro x shown before n h a old children slot prior this is sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  obtain ⟨S, blank, how, empty, e, z, w, after, mid, s, i, g, position, out, link, cursor, newEnds, stored, back, R, asks', follow, spares⟩ :=
    heard prior there sync live mem is own role ran
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have still := run.still there
  have still' : Still x.image x := by rw [still.image]; exact still
  have inside := List.mem_of_getElem? R.host
  have sender := List.mem_of_getElem? R.generator
  have flows : g.flow = e.descriptor.flow := R.owns still
  have counted0 : ∀ g ∈ s.generators.val, Counted s.roce_selective g := at_host still.counted R.host
  have P := spares live.2.1.1 flows (counted0 g sender) fun k size total ends grid => edge_here still inside sender (n := k)
    (by rw [flows]; exact edged_here run (fun t is => Edges.bounded t ((sized t).1 is)) there stored (by rw [back]; simp) ends) grid
  have flow : out.generator.flow = g.flow := congrArg Prod.fst P.fixed
  have other : (image.packetIdentity out.token.val).kind = .rocePacingTimer := begin'.tokens.here still inside sender P.token
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  obtain ⟨token, last, rows, told, Q⟩ := R.answers real.whole still' own named flow asks'
  let ops := reactionOps a out token
  have host1 : (states w.hosts)[n.state_slot.val]? = some (tokenedAt (reactedAt s position out link cursor newEnds) token last) := by
    rw [Q.call.hosts, List.getElem?_set_self (List.getElem?_eq_some_iff.mp R.host).1]
  have index1 : (indices w.hosts)[n.state_slot.val]? = some i := by
    rw [show indices w.hosts = indices x.hosts from congrArg Prod.fst Q.call.slots]; exact R.index
  have away := not_waiting mem kindN sync R.host live.1 (by change kind a.kind = _; rw [call]; rfl)
  -- The card takes the pair at its place, and keeps the records of the packets that wait.
  obtain ⟨class', waited, prio, was, seat⟩ := R.placed
  obtain ⟨seat', records0⟩ := reseat_unrecorded seat
  have records : DispatchProof.SwitchArm.shown (s.queue.contents.map (·.val)) (recordsOf link) =
      DispatchProof.SwitchArm.shown (s.queue.contents.map (·.val)) (recordsOf s.pfc) := by
    funext p
    unfold DispatchProof.SwitchArm.shown
    split
    · rename_i waits
      rw [records0]
      exact R.linked.records p fun eq => away (by rw [named] at eq; exact eq ▸ waits)
    · rfl
  generalize same : tokenedAt (reactedAt s position out link cursor newEnds) token last = s' at *
  have gens : s'.generators = s.generators.set position out.generator := by rw [← same]; rfl
  have senders : s'.generators.val.map fixedOf = s.generators.val.map fixedOf := by
    rw [gens, alloc.vec.Vec.set_val_eq]; exact set_view R.generator fixedOf P.fixed
  have sel : s'.roce_selective = out.selective := by rw [← same]; rfl
  have port : s'.pfc = link := by rw [← same]; rfl
  have line : s'.queue = s.queue := by rw [← same]; rfl
  have table : s'.tcp_receivers = s.tcp_receivers := by rw [← same]; rfl
  have ends : s'.swift_receivers = newEnds := by rw [← same]; rfl
  have bits : visible (s.queue.contents.map (·.val)) (bitmapsOf newEnds) =
      visible (s.queue.contents.map (·.val)) (bitmapsOf s.swift_receivers) := by
    funext p
    unfold visible
    split
    · rename_i waits
      exact P.bitmaps p fun eq => away (eq ▸ waits)
    · rfl
  have carded : Carded (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s').rest := by
    intro _ _
    obtain ⟨old, turns⟩ := at_host still'.attended R.host
    have card := Attended.reseat (net := x.image) (l := s.generators.val) (port := out.link)
      (by rw [R.linked.waiting]; exact old) R.generator flow (by rw [flows]; exact prio) was seat
    have list : s'.generators.val = s.generators.val.set position.val out.generator := by rw [gens, alloc.vec.Vec.set_val_eq]
    refine ⟨?_, ?_⟩
    · change Attended x.image s'.generators.val (waitingOf (unrecorded s'.pfc))
      rw [waiting_unrecorded, port, list]; exact card.1
    · change turnsOf s'.generators.val.length (unrecorded s'.pfc) = true
      rw [turns_unrecorded, port, list, List.length_set]
      exact card.2 _ ((R.linked.turns _).trans turns)
  have renewed := P.toPreserved.renewed (sentBits := sentBits) R.generator gens sel (by rw [← same]; exact P.receivers) (by rw [← same]; rfl) (by rw [← same]; rfl) carded
  have counted1 : ∀ g ∈ s'.generators.val, Counted s'.roce_selective g := renewed.counted counted0
  have unreleased1 : Unreleased (scores s'.tcp_receivers) s'.generators.val s'.stages.val := by
    have := renewed.unreleased
    simp only [row, erase, scores_withoutOptions] at this
    exact this (at_host still.unreleased R.host)
  have agrees1 : Boarded s'.generators.val (scores s'.tcp_receivers) := by
    have := renewed.boarded
    simp only [row, erase, scores_withoutOptions] at this
    exact this (at_host still.boarded R.host)
  -- The stages that start after the reaction.
  obtain ⟨c, ms, q, last', step, T⟩ := followed
    (Q.call.supplied (supplied_start mem kindN begin'.nodes begin'.small begin'.lone sync still R.host R.index) index1 senders rfl
      counted1 unreleased1 agrees1 keyed_none
      (by simp)) own host1 index1 follow
  replace T := T.released how still R.host senders (Q.call.paths.choosing still.choosing) Q.call.net
  have rest : (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s').rest =
      { (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s).rest with state := erase s' } :=
    by simp only [row, line, port, records, table, ends, bits, flows_of R.generator gens flow]
  let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
    (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)
  let first : Plan Kept :=
    { rest := { input.privateState.rest with state := erase s' }
      wake := input.privateState.wake || token.isSome, waiting := input.privateState.waiting
      join := ⟨false, [], [], [], input.serviceQueue⟩, ops := ops, ends := some .Feedback }
  have wakes : s'.tx_ready_pending = (s.tx_ready_pending || token.isSome) := by rw [← same]; rfl
  have board := Q.call.board (sentBits := sentBits) (marks := indices x.hosts) (first := first) (i := i) (causes := noCauses)
    (answered_line Q.call mem kindN owner sync live.1 call (by simp)) senders rfl wakes.symm rfl rfl
  rw [Q.call.net, own, ← board] at step
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (identity_whole stored (by rw [back]; simp))
  -- The token of the card, from what waits in the queue of the model.
  have wakesFor : token.map (·.val) = tokenAt input first.rest := by
    obtain ⟨m, drops, _, left⟩ := Q.call.stock
    have waits := waits_seen mem kindN sync R.host live.1 call drops
    have seen : seenOf w s.queue.contents = input.privateState.waiting := by
      change _ = (s.queue.contents.map (·.val)).map fun p => ((hostStorage sentBits).table x p).map Resident.seen
      rw [seenOf, List.map_map]
      refine List.map_congr_left fun o waiting => ?_
      refine (seesIn_table sentBits w o.val).trans ?_
      rw [show packets w = m from left, waits o waiting]
      exact (seesIn_table sentBits x o.val).symm
    rw [told, seen, tokenAt, tokenOf_erase, ← same]
    change _ = tokenOf ((s.in_service.map (·.val)).toList.head?) _ _ _ _ _
    rw [Option.head?_toList]
    rfl
  have placed : Placed { input.privateState.rest with state := { input.privateState.rest.state with pfc := unrecorded out.link } }
      e.descriptor.flow position g a out.toRenewal first.rest (withoutBitmaps newEnds) :=
    ⟨class', waited, unrecorded link, prio, was, own ▸ seat', by change ({ input.privateState.rest with state := erase s' } : Kept) = _; rw [← same]; rfl⟩
  obtain ⟨hops, bitmap⟩ := carried_here run there live.1 call mem owner kindN R.host
  have does : replies .host input a (withStarts first i c ms) _ :=
    includes ⟨e.descriptor, position, i, g, out.bare, withoutBitmaps newEnds, first.rest, token, c, ms, first,
      (brought run there live.1 call stored).1, R.index, R.first, R.generator,
      by rw [hops, bitmap]; have step' := R.step; rw [named] at step'; exact step', placed, wakesFor, rfl, step, rfl, rfl⟩
  have distinct' := given.distinct still inside
  have distinct1 := flows_apart senders distinct'
  have mine : out.generator ∈ s'.generators.val := written_here R.generator gens
  have quits : ms ≠ [] → Idle out.generator ∧ armedOf out.selective out.generator = none := fun some' => P.quits (step.ended some')
  have at'' := (List.getElem?_eq_some_iff.mp R.generator).1
  have written : s'.generators.val = s.generators.val.set position.val out.generator := by rw [gens, alloc.vec.Vec.set_val_eq]
  have others : besides g.flow.val (armedIn s'.roce_selective s'.generators.val) =
      besides g.flow.val (armedIn s.roce_selective s.generators.val) := by
    rw [written, sel]; exact armed_others flow P.kept R.generator
  have new : (armedIn s'.roce_selective s'.generators.val).lookup g.flow.val = armedOf out.selective out.generator := by
    rw [written, sel, ← flow]
    refine armed_lookup (i := position.val) ?_ (by rw [List.getElem?_set_self at''])
    rwa [set_view R.generator (·.flow) flow]
  refine staging (SPRAY := SPRAY) (ends := some .Feedback) (reply := none) (echoes := false) (mark := none) (ops := ops) (rows := rows)
    (logged := by exact ⟨e, stored, Q.wrote⟩)
    (now := fun o mem is => ?now) (names := fun o mem is => ?names)
    (trimmed := fun e' stored' => ⟨nofun, fun is => by
      obtain rfl := Option.some.inj (stored'.symm.trans stored)
      rw [back] at is; cases is⟩) (silenced := by simp)
    (req := out.superseded.map fun t => ⟨n.id, out.token, t⟩)
    (timer := out.superseded.map fun t => ⟨.roce out.token.val, t.val⟩)
    owned ids distinct listed begin' (fun t => (sized t).2) run given buf held rest' sync wf live mem owner rfl role ran Q.call T index1 senders
    empty Q.batch Q.wires ?rings renewed ?request
    Q.released (fun news {_ _ _ _} _ => feedback_starts once armed kindN owner call (flow := g.flow.val)
      (by rw [listed.packet identity]; exact back) (by rw [listed.packet identity, flows]; rfl)
      (host_state mem kindN sync R.host) does (own ▸ T.begins) T.recovery T.timers (by rw [T.port]; exact news)
      (T.sole distinct1) (fun entry inside => flow ▸ T.apart distinct1 mine (fun some' => (quits some').1) entry inside)
      others (fun seq => ?swap) fun some' => new.trans (quits some').2)
    (by simp) (by simp) (by simp) (by simp)
    (fun m declared p => ?records) ?does
  case now =>
    rcases List.mem_append.mp mem with there | there
    · unfold asks at there
      rcases List.mem_append.mp there with there | there <;>
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp there)
        cases is
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp there
      rfl
  case names =>
    rcases List.mem_append.mp mem with there' | there'
    · unfold asks at there'
      rcases List.mem_append.mp there' with there' | there' <;>
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp there')
        cases is
    · obtain ⟨p, inside', rfl⟩ := List.mem_map.mp there'
      have hostRow : (hosts sentBits x)[n.state_slot.val]? =
          some (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s) := by
        unfold hosts; rw [List.getElem?_mapIdx, R.host]; rfl
      have := begin'.tokens.wake (sentBits := sentBits) (input := input) (after := first.rest) still hostRow senders p.val
        (by rw [← wakesFor, Option.mem_toList.mp inside']; rfl)
      exact this.imp (fun waits => by rw [line]; exact waits) (fun token' data => by rw [token'] at data; cases data)
  case rings =>
    intro row inside
    obtain ⟨target, plain, is | ⟨timer, token'⟩⟩ := Q.rings row inside
    · exact ⟨target, plain, .inl is⟩
    · exact ⟨target, plain, .inr (timer.imp_left fun is => ⟨is, token' ▸ other⟩)⟩
  case request =>
    cases out.superseded with
    | none => trivial
    | some t => exact ⟨congrArg UScalar.val own.symm, rfl, rfl⟩
  case swap =>
    rw [armed_row]
    change HostExchange _ _ _ _ _ _ _ _ _ ((emits a seq (reactionOps a out token)).filter _)
    rw [no_timer]
    change HostExchange image _ _ _ _ (withoutBitmaps s'.swift_receivers)
      ((armedIn s.roce_selective s.generators.val).lookup g.flow.val)
      ((armedIn s'.roce_selective s'.generators.val).lookup g.flow.val) _ _
    rw [ends, armed_lookup distinct' R.generator, new]
    exact P.swap seq
  case records =>
    by_cases here : m.kind = .host ∧ m.stateSlot = n.state_slot.val ∧ a.payload.val = p
    · exact .inr ⟨private_slot owned declared mem (here.1.trans kindN.symm) here.2.1,
        .inr ⟨.inl (by change kind a.kind = _; rw [call]; rfl), here.2.2⟩⟩
    · refine .inl (held_host R.host Q.call.hosts Q.call.switches.1 (fun kind' slot => ?_) (fun _ _ => by rw [table]) (fun kind' slot => ?_))
      · rw [port, records0]
        exact R.linked.records p fun eq => here ⟨kind', slot, by rw [← named]; exact eq.symm⟩
      · rw [ends]
        exact P.bitmaps p fun eq => here ⟨kind', slot, eq.symm⟩
  case does =>
    intro R' N l new'
    rw [show N.wake = first.wake from wakes, show N.rest = first.rest from rest]
    exact does

/-- **Feedback at the host of its pair** is the step `pairReplies`, on the shipped `host_remote_arrival`. `heard` is what the
    protocol's handler does, and `spares` what the protocol's reaction keeps, for an acknowledgment at a packet edge. -/
theorem pair_feedback {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept} {hears : Hears}
    {case : Rust → RustTime.image.NodeDescriptor → Raw → Prop}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (includes : ∀ {input a plan timer}, pairReplies fix.content fix.carried hears .host input a plan timer →
      replies .host input a plan timer)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (heard : ∀ {x y : Rust} {before : MachineState (family (Role Kept))} {n : RustTime.image.NodeDescriptor} {a : Raw}
      {old children : Children},
      Synced image (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) x before →
      descriptor n ∈ image.nodes → case x n a →
      n.id = a.target → handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind) → d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), y, children) →
      ∃ S blank, Releasing S SPRAY net ∧ blank.val = [] ∧ Heard S hears x y n a blank children)
    (spares : ∀ {net packet hops sel link position g a out}, hears net packet hops sel link position g a out →
      a.key.time_ns.val ≤ image.stopTimeNs →
      g.flow = packet.flow → Counted sel g →
      (∀ n size total, (factsOf packet).edge = some n → grid g = some (size, total) → Edge size total n) → Spared sel g a out)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival case := by
  intro x₀ shown machine node h a₀ old₀ out₀ slot at' applicable
  refine reactions (hears := unchangedEnds hears) (scope := fun _ => True) (case := case)
    owned ids distinct ?_ once listed armed run given begin' sized ?_ buf held rest' trivial at' applicable
  · rintro input a plan timer ⟨packet, position, i, g, out, ends, after, token, c, ms, first, brings, index,
      find, at', ⟨rfl, step⟩, placed, named, eq, follows, plan', timer'⟩
    exact includes ⟨packet, position, i, g, out, after, token, c, ms, first, brings, index, find, at', step, placed, named,
      eq, follows, plan', timer'⟩
  · intro x y before n a old children _ there sync live mem is own role ran
    obtain ⟨S, blank, how, empty, e, z, w, after, mid, s, i, g, position, out, link, cursor, stored, back, R, asks', follow⟩ :=
      heard sync mem is own role ran
    refine ⟨S, blank, how, empty, e, z, w, after, mid, s, i, g, position, out, link, cursor, s.swift_receivers,
      stored, back, ⟨R.host, R.index, R.first, R.generator, ⟨rfl, R.step⟩, R.linked, R.placed, R.hosts, R.slots, R.rest,
        R.sent, R.released⟩, asks', follow, ?_⟩
    intro time flow counted edge
    have P := spares R.step time flow counted edge
    have other := begin'.ordinary.here (run.still there) (List.mem_of_getElem? R.host)
      (List.mem_of_getElem? R.generator) P.ordinary
    refine ⟨?_, rfl, fun _ _ => rfl, fun seq => HostExchange.ordinary other (P.swap seq)⟩
    exact ⟨P.fixed, P.over, P.pair, P.token, P.records, P.kept, P.others, P.counted, P.quits⟩

end DispatchProof.HostArm
