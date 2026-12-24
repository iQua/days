import Proof.Dispatch.Reaction
import Proof.Dispatch.StagePair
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
      hears input.privateState.rest.net packet (carried a.payload.val a.target.val) input.privateState.rest.state.roce_selective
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

/-! ## What a protocol owes -/

/-- **What one protocol's reaction keeps of its pair and of the selective records of the host**, and what becomes of the
    timeout of the pair. -/
structure Spared (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) (a : Raw) (out : Reaction) :
    Prop where
  fixed : fixedOf out.generator = fixedOf g
  over : Idle g → Idle out.generator
  pair : ∀ t, g.kind ≠ .Tcp t
  token : tokenIn (fixedOf g) = some out.token
  records : recorded out.selective = recorded sel
  kept : ∀ f, f ≠ g.flow → recordFor out.selective f = recordFor sel f
  others : ∀ h, Counted sel h → Counted out.selective h
  counted : Counted out.selective out.generator
  swap : ∀ seq, Swap a.target.val a.key.time_ns.val (armedOf sel g) (armedOf out.selective out.generator)
    (out.superseded.map fun t => ⟨.roce out.token.val, t.val⟩)
    ((emits a seq (asks a.target out.token out.tick out.deadline)).filter fun child => child.kind == .retransmissionTimeout)
  quits : out.ended ≠ none → Idle out.generator ∧ armedOf out.selective out.generator = none

/-- **What the shipped handler of one protocol did**: the reaction, the question to the card, and the end of the pair. -/
def Heard (SPRAY : Bool) (hears : Hears) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (blank children : Children) : Prop :=
  ∃ (e : StoreSpec.Entry image.PacketDescriptor) (z w : Rust) (after mid : Children) (s : image.HostState)
    (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState) (position : Usize) (out : Reaction)
    (link : Option image.HostPfcState) (cursor : U64), packets x a.payload.val = some e ∧
    kindOf e.descriptor.kind = .feedback ∧
    Reacted hears x z node a e.descriptor blank after s i g position out link cursor ∧
    scalar.host.TransitionState.ask_card z node a after = ok (.Ok (), w, mid) ∧
    AfterPair SPRAY w y node a e.descriptor out.ended mid children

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
private theorem Spared.renewed {indices : List stage_index.HostStageSlot} {ledger ledger' : Ledger}
    {net net' : RustTime.image.SimulationImage} {slot : Nat} {s s' : RustTime.image.HostState} {position : Usize}
    {g : RustTime.image.FlowGeneratorState} {a : Raw} {out : Reaction} (at' : s.generators.val[position.val]? = some g)
    (write : s'.generators = s.generators.set position out.generator) (sel : s'.roce_selective = out.selective)
    (P : Spared s.roce_selective g a out) (receivers : receiversOf s' = receiversOf s) (stages : s'.stages = s.stages)
    (card : Carded (row sentBits indices ledger net slot s).rest (row sentBits indices ledger' net' slot s').rest) :
    Renewed (row sentBits indices ledger net slot s).rest (row sentBits indices ledger' net' slot s').rest := by
  have list : s'.generators.val = s.generators.val.set position.val out.generator := by rw [write]; simp
  obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp at'
  refine .sends (fun i g0 old done => ?_) (fun all g0 mem => ?_) ?_ ((congrArg recorded sel).trans P.records) rfl receivers
    (fun i g0 g1 old now tcp => ?_) card (.of stages) (.still (congrArg (·.val) stages) rfl)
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

end DispatchProof.HostArm
