import Proof.Dispatch.HostAlarm
import Proof.Dispatch.HostBorrow
import Proof.Dispatch.HostChoice
import Proof.Dispatch.Reseat
import Proof.Dispatch.SourceTick

/-! # The timers of the queue pairs on the shipped code

Each handler of a tick or a timeout reads the flow of the token, borrows the first pair of this flow from its host, runs
the protocol's own step on it, sets its place at the card, sends the next timers, and asks the card. `lent` says what the
borrow reads and writes, for every shape of the host store. `Renews` is the step of the arm, and the protocol part `Qp`
is a parameter. `Lent.live` proves everything after the protocol's own step, once for all protocols. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

/-! ## The step of the arm -/

/-- What becomes of a pair whose timer was live, and its next timers. -/
structure Renewal where
  generator : image.FlowGeneratorState
  selective : Option roce_selective.HostSelectiveRoceState
  tick : Option U64
  deadline : Option U64

/-- One protocol's timer of the pair at a position. `none` is a stale timeout. -/
abbrev Qp := image.SimulationImage → event.FlowId → Option roce_selective.HostSelectiveRoceState →
  Usize → image.FlowGeneratorState → Raw → Option Renewal → Prop

/-- **What the host does after the pair's own step**: the pair waits at the card if it has a packet to send now, and
    waits there no longer if it has none. -/
def Placed (kept : Kept) (flow : event.FlowId) (position : Usize) (g : image.FlowGeneratorState) (a : Raw) (new : Renewal)
    (after : Kept) (ends : Option image.SwiftHostReceivers := kept.state.swift_receivers) : Prop :=
  ∃ class' waited pfc, scalar.image_flow_priority kept.net flow = ok (.Ok class') ∧ scalar.card.waits g = ok waited ∧
    scalar.host.reseat a.target kept.state.pfc class' position waited new.generator = ok (.Ok (), pfc) ∧
    after = { kept with state := { kept.state with
      generators := kept.state.generators.set position new.generator, pfc := pfc, roce_selective := new.selective, swift_receivers := ends } }

/-- **The step of a queue pair's timer.** `flowOf` is the image's flow of the token. The flow's first pair on this host
    takes the step. Then the host asks the card, which may send the host a token. A stale timeout does nothing. -/
def Renews (flowOf : Raw → Nat) (qp : Qp) : Step (Role Kept)
  | .switch, _, _, _, _, _ => False
  | .host, input, a, after, ops, token =>
    ∃ (flow : event.FlowId) (position : Usize) (i : stage_index.HostStageSlot)
      (g : image.FlowGeneratorState) (out : Option Renewal),
      flow.val = flowOf a ∧ input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      qp input.privateState.rest.net flow input.privateState.rest.state.roce_selective position g a out ∧
      match out with
      | none => after = input.privateState.rest ∧ ops = [] ∧ token = none
      | some new => ops = Alarm.timers new.tick new.deadline ∧
          Placed input.privateState.rest flow position g a new after ∧ token = tokenAt input after

theorem Renews.wakes {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
    {x : Rust} {slot : Nat} {R : Row Kept} {flowOf : Raw → Nat} {qp : Qp}
    {input : RoleState (family (Role Kept)) .host} {a : Raw} {after : Kept} {ops token}
    (step : Renews flowOf qp .host input a after ops token)
    (tokens : Tokens image net) (still : Still net x) (old : (hosts sentBits x)[slot]? = some R)
    (renewed : Renewed R.rest after) :
    ∀ p ∈ token.toList, p ∈ input.serviceQueue ∨ (image.packetIdentity p).kind = .rocePacingTimer := by
  obtain ⟨_, _, _, _, _ | new, _, _, _, _, _, last⟩ := step
  · rw [last.2.2]; exact fun _ mem => nomatch mem
  intro p named
  apply tokens.wake still old renewed.fixed p
  rw [← last.2.2]
  exact Option.mem_toList.mp named

theorem Placed.once {kept : Kept} {flow : event.FlowId} {position : Usize} {g : image.FlowGeneratorState} {a : Raw}
    {new : Renewal} {after after' : Kept} {ends : Option image.SwiftHostReceivers}
    (one : Placed kept flow position g a new after ends)
    (two : Placed kept flow position g a new after' ends) : after = after' := by
  obtain ⟨_, _, _, prio, was, run, rfl⟩ := one
  obtain ⟨_, _, _, prio', was', run', rfl⟩ := two
  cases same (prio.symm.trans prio')
  cases same (was.symm.trans was')
  cases same (run.symm.trans run')
  rfl

/-- The result of the step is unique, if the protocol's is. -/
theorem Renews.once {flowOf : Raw → Nat} {qp : Qp}
    (unique : ∀ {net flow sel position g a out out'}, qp net flow sel position g a out →
      qp net flow sel position g a out' → out = out') :
    ∀ {k input a rest1 rest2 ops1 ops2 token1 token2}, Renews flowOf qp k input a rest1 ops1 token1 →
      Renews flowOf qp k input a rest2 ops2 token2 → rest1 = rest2 ∧ ops1 = ops2 ∧ token1 = token2 := by
  intro k input a rest1 rest2 ops1 ops2 token1 token2 left right
  cases k with
  | switch => exact left.elim
  | host =>
    obtain ⟨flow, position, i, g, out, names, index, first, at', step, result⟩ := left
    obtain ⟨flow', position', i', g', out', names', index', first', at'', step', result'⟩ := right
    obtain rfl : flow = flow' := UScalar.eq_of_val_eq (names.trans names'.symm)
    obtain rfl := Option.some.inj (index.symm.trans index')
    obtain rfl := Option.some.inj (Prod.mk.inj (same (first.symm.trans first'))).1
    obtain rfl := Option.some.inj (at'.symm.trans at'')
    obtain rfl := unique step step'
    cases out with
    | none => exact ⟨result.1.trans result'.1.symm, result.2.1.trans result'.2.1.symm, result.2.2.trans result'.2.2.symm⟩
    | some new =>
      obtain ⟨ops, placed, token⟩ := result
      obtain ⟨ops', placed', token'⟩ := result'
      obtain rfl := placed.once placed'
      exact ⟨rfl, ops.trans ops'.symm, token.trans token'.symm⟩

/-! ## From the borrow to the rows -/

/-- A pair keeps its flow, so the host keeps its part of the TCP ledger. -/
private theorem flows_kept {gens : List image.FlowGeneratorState} {position : Nat}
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

variable {x y : Rust} {slot : Nat} {flow : event.FlowId} {position : Usize} {s : image.HostState}
  {i : stage_index.HostStageSlot} {g : image.FlowGeneratorState}
  {back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust}
  {a : Raw} {blank out : Children}

/-- A borrow that is only read leaves every host as it was. -/
theorem Lent.untouched (L : Lent x slot flow position s i g back) :
    ∃ hs, back (.Ok (some (position, SourceTick.view s g x.packets))) = { x with hosts := hs } ∧
      hosts sentBits { x with hosts := hs } = hosts sentBits x ∧ states hs = states x.hosts ∧ tabled hs = tabled x.hosts := by
  obtain ⟨hs, eq, index, state⟩ := L.back (SourceTick.view s g x.packets)
  have self : written s position (SourceTick.view s g x.packets) = s := by
    have gens : s.generators.set position g = s.generators := by
      apply alloc.vec.Vec.ext
      obtain ⟨fits, rfl⟩ := List.getElem?_eq_some_iff.mp L.generator
      simp
    simp only [written, SourceTick.view, gens]
  have stay : (states x.hosts).set slot (written s position (SourceTick.view s g x.packets)) =
      states x.hosts := by
    rw [self]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp L.state
    exact (congrArg _ eq.symm).trans (List.set_getElem_self fits)
  exact ⟨hs, eq, by simp only [hosts, state, stay, layout_indices index], state.trans stay, congrArg Prod.snd index⟩

/-- **A stale timeout changes nothing.** -/
theorem Lent.stale (L : Lent x slot flow position s i g back) (real : Real (hostStorage sentBits) x) :
    Rung sentBits x (back (.Ok (some (position, SourceTick.view s g x.packets)))) slot a (lender sentBits x slot s)
      (lender sentBits x slot s) [] none s.next_origin_seq blank blank := by
  obtain ⟨hs, eq, all, same, form⟩ := L.untouched
  have here : (hosts sentBits x)[slot]? = some (lender sentBits x slot s) := by
    rw [hosts, List.getElem?_mapIdx, L.state]; rfl
  rw [eq]
  refine ⟨here, ?_, rfl, ?_, rfl, rfl, ⟨[], _, .nil .., rfl, by simp, by simp⟩, rfl, rfl, real.single, rfl, rfl, rfl, ⟨rfl, rfl, form⟩, ?_, rfl⟩
  · change hosts sentBits _ = (hosts sentBits x).set slot _
    rw [all]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp here
    exact ((congrArg _ eq.symm).trans (List.set_getElem_self fits)).symm
  · simp only [Option.isSome_none, Bool.or_false]; rfl
  · intro n p
    simp only [HostArm.held, same]

/-- The records of the run are not part of any row. -/
theorem Rung.logged {R N : Row Kept} {ops : List (event.EventKind × U64)} {token : Option Nat} {seq : U64}
    (E : Rung sentBits x y slot a R N ops token seq blank out)
    {transitions : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} :
    Rung sentBits x { y with mechanism_transitions := transitions } slot a R N ops token seq blank out :=
  ⟨E.old, E.own, E.switches, E.same, E.ids, E.start, E.sent, E.stored, E.whole, E.single, E.timers, E.net, E.choices, ⟨E.calm.1, E.calm.2, E.calm.3⟩, E.records, E.silent⟩

/-- The host after the pair's own step, `reseat` and the timers: it has the pair `g'`, and its card the sets of `pfc`. -/
private theorem Lent.steps (L : Lent x slot flow position s i g back) (real : Real (hostStorage sentBits) x)
    {g' : image.FlowGeneratorState} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {tick deadline : Option U64}
    {cursor : U64} {transitions : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    (kept : g'.flow = g.flow) (records : recordsOf pfc = recordsOf s.pfc)
    {ends : Option image.SwiftHostReceivers} (bits : bitmapsOf ends = bitmapsOf s.swift_receivers)
    (sent : scalar.qp.timers a.target a a.payload tick deadline s.next_origin_seq blank =
      ok (.Ok (), cursor, out))
    (eq : y = { back (.Ok (some (position, { SourceTick.view s g x.packets with
        generator := g', pfc := pfc, selective := sel, swift_receivers := ends
        port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }))) with
      mechanism_transitions := transitions }) :
    (states y.hosts)[slot]? = some { s with
        generators := s.generators.set position g', pfc := pfc, roce_selective := sel, swift_receivers := ends, next_origin_seq := cursor } ∧
    ∃ N, Rung sentBits x y slot a (lender sentBits x slot s) N (Alarm.timers tick deadline) none s.next_origin_seq blank out ∧
      N.rest = { (lender sentBits x slot s).rest with state := { erase s with
        generators := s.generators.set position g', pfc := unrecorded pfc, roce_selective := sel, swift_receivers := withoutBitmaps ends } } := by
  obtain ⟨rows, S⟩ := timed sent
  obtain ⟨hs, put, index, state⟩ := L.back { SourceTick.view s g x.packets with
    generator := g', pfc := pfc, selective := sel, swift_receivers := ends
    port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }
  let s' : image.HostState := { s with
    generators := s.generators.set position g', pfc := pfc, roce_selective := sel, swift_receivers := ends, next_origin_seq := cursor }
  have made : written s position { SourceTick.view s g x.packets with
      generator := g', pfc := pfc, selective := sel, swift_receivers := ends
      port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } } = s' := rfl
  rw [made] at state
  rw [put] at eq
  have count : cursor.val = s.next_origin_seq.val + (Alarm.timers tick deadline).length := by
    have := congrArg List.length S.wires
    simp only [List.length_map, sends, ready, List.length_append, List.length_mapIdx, Option.toList_none, List.length_nil,
      Nat.add_zero] at this
    rw [(batch_result S.batch).2.1, this]
  have ledger : ∀ id, (s'.generators.val.any fun g => decide (g.flow = id)) =
      s.generators.val.any fun g => decide (g.flow = id) := by
    intro id
    have := flows_kept L.generator kept id
    simpa [s'] using this
  have here : (hosts sentBits x)[slot]? = some (lender sentBits x slot s) := by
    rw [hosts, List.getElem?_mapIdx, L.state]; rfl
  subst eq
  refine ⟨?_, lender sentBits x slot s', ⟨here, ?_, rfl, ?_, rfl, rfl, ⟨rows, cursor, S⟩, rfl, rfl, real.single, rfl, rfl, rfl, ⟨rfl, rfl, congrArg Prod.snd index⟩, ?_, rfl⟩, ?_⟩
  · change (states hs)[slot]? = _
    rw [state, List.getElem?_set_self (List.getElem?_eq_some_iff.mp L.state).1]
  · change hosts sentBits _ = (hosts sentBits x).set slot _
    simp only [hosts, state, layout_indices index]
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    by_cases at' : slot = j
    · subst at'
      by_cases fits : slot < (states x.hosts).length <;> simp [fits]
    · simp [at']
  · simp only [lender, row, ← count, Option.isSome_none, Bool.or_false, Option.toList_none, List.length_nil, Nat.add_zero]; rfl
  · exact fun n p => held_host L.state state rfl
      (fun _ _ => by rw [show recordsOf s'.pfc = _ from records]) (fun _ _ => rfl)
      (fun _ _ => by rw [show bitmapsOf s'.swift_receivers = _ from bits])
  · have records' : recordsOf s'.pfc = recordsOf s.pfc := records
    simp only [lender, row, ledger, records', show bitmapsOf s'.swift_receivers = _ from bits]; rfl

/-- The pair that the borrow finds is one of the flow. -/
theorem Lent.owns (L : Lent x slot flow position s i g back) (still : Still x.image x) : g.flow = flow := by
  have here : (hosts (fun _ _ _ => false) x)[slot]? = some (lender (fun _ _ _ => false) x slot s) := by
    rw [hosts, List.getElem?_mapIdx, L.state]; rfl
  refine still.finds.row here ?_ (first_position_of L.first) L.generator
  unfold othersOf
  rw [show (lender (fun _ _ _ => false) x slot s).rest.index = some i from L.index]; rfl

/-- The rows of the trace are the only thing that `publish_rows` writes. -/
theorem published {z : Rust} {rows : scalar.host.RoceRows} (run : scalar.host.pair.TransitionState.publish_rows z rows = ok y) :
    ∃ transitions, y = { z with mechanism_transitions := transitions } := by
  unfold scalar.host.pair.TransitionState.publish_rows at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨v, _, run⟩ := bound run
  exact ⟨v, (same run).symm⟩

/-- **A live timer of a pair**, after the protocol's own step: `reseat`, the timers, and the question to the card.
    The records of the run may grow. -/
theorem Lent.live {node : image.NodeDescriptor} {middle : Children}
    (L : Lent x node.state_slot.val flow position s i g back) (real : Real (hostStorage sentBits) x)
    (still : Still x.image x) (owner : node.id = a.target)
    {class' : U8} {waited : Bool} {pfc : Option image.HostPfcState} {new : Renewal}
    {cursor : U64} {transitions : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    (prio : scalar.image_flow_priority x.image flow = ok (.Ok class')) (was : scalar.card.waits g = ok waited)
    (kept : new.generator.flow = g.flow)
    (seat : scalar.host.reseat node.id s.pfc class' position waited new.generator = ok (.Ok (), pfc))
    (sent : scalar.qp.timers node.id a a.payload new.tick new.deadline s.next_origin_seq blank =
      ok (.Ok (), cursor, middle))
    {ends : Option image.SwiftHostReceivers} (bits : bitmapsOf ends = bitmapsOf s.swift_receivers)
    (ask : scalar.host.TransitionState.ask_card { back (.Ok (some (position, { SourceTick.view s g x.packets with
        generator := new.generator, pfc := pfc, selective := new.selective, swift_receivers := ends
        port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }))) with
      mechanism_transitions := transitions } node a middle = ok (.Ok (), y, out)) :
    ∃ N token, Rung sentBits x y node.state_slot.val a (lender sentBits x node.state_slot.val s) N
        (Alarm.timers new.tick new.deadline) token s.next_origin_seq blank out ∧
      Placed (lender sentBits x node.state_slot.val s).rest flow position g a new N.rest (withoutBitmaps ends) ∧
      token = tokenAt (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (lender sentBits x node.state_slot.val s)) N.rest := by
  have own := L.owns still
  obtain ⟨seat', records⟩ := reseat_unrecorded seat
  rw [owner] at sent seat'
  obtain ⟨now, M, E, rest⟩ := L.steps real kept records bits sent rfl
  obtain ⟨old, turns⟩ := still.attended.at' (slot := node.state_slot.val) (l := s.generators.val)
    (by rw [senders, List.getElem?_map, L.state]; rfl) (by rw [others, List.getElem?_mapIdx, L.state]; rfl)
  obtain ⟨fits, _⟩ := List.getElem?_eq_some_iff.mp L.generator
  have card := Attended.reseat (net := x.image) (l := s.generators.val) (port := s.pfc)
    (by simpa [waiting_unrecorded] using old) L.generator kept (own ▸ prio) was seat
  obtain ⟨N, E, same⟩ := E.ask rfl real.whole real.store owner (fun t here => by
    obtain rfl := Option.some.inj (now.symm.trans here)
    rw [E.net]
    refine ⟨?_, ?_⟩
    · simpa [alloc.vec.Vec.set_val_eq] using card.1
    · simpa [alloc.vec.Vec.set_val_eq] using card.2 _ (by simpa [turns_unrecorded] using turns)) ask
  refine ⟨N, _, E, ?_, by rw [same]⟩
  exact ⟨class', waited, unrecorded pfc, prio, was, seat', by rw [same, rest]; rfl⟩

/-- What a handler theorem gives: the call in rows, with its step. -/
abbrev Does (sentBits : SentBits) (flowOf : Raw → Nat) (qp : Qp) (x y : Rust) (node : image.NodeDescriptor) (a : Raw)
    (blank out : Children) : Prop :=
  ∃ R N ops token seq, Rung sentBits x y node.state_slot.val a R N ops token seq blank out ∧
    Renews flowOf qp .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a N.rest ops token

/-- A stale timeout, from the test of the protocol. -/
theorem Lent.idle {node : image.NodeDescriptor} {flowOf : Raw → Nat} {qp : Qp}
    {transitions : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    (L : Lent x node.state_slot.val flow position s i g back) (real : Real (hostStorage sentBits) x)
    (names : flow.val = flowOf a) (step : qp x.image flow s.roce_selective position g a none) :
    Does sentBits flowOf qp x { back (.Ok (some (position, SourceTick.view s g x.packets))) with
      mechanism_transitions := transitions } node a blank blank :=
  ⟨_, _, _, _, _, (L.stale real).logged, flow, position, i, g, none, names, L.index, L.first, L.generator, step, rfl, rfl, rfl⟩

/-- **A live timer, from the protocol's own step**: `Lent.live` with the step of the arm. -/
theorem Lent.does {node : image.NodeDescriptor} {middle : Children} {flowOf : Raw → Nat} {qp : Qp}
    (L : Lent x node.state_slot.val flow position s i g back) (real : Real (hostStorage sentBits) x)
    (still : Still x.image x) (owner : node.id = a.target) (names : flow.val = flowOf a)
    {class' : U8} {waited : Bool} {pfc : Option image.HostPfcState} {new : Renewal}
    {cursor : U64} {transitions : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    (step : qp x.image flow s.roce_selective position g a (some new))
    (prio : scalar.image_flow_priority x.image flow = ok (.Ok class')) (was : scalar.card.waits g = ok waited)
    (kept : new.generator.flow = g.flow)
    (seat : scalar.host.reseat node.id s.pfc class' position waited new.generator = ok (.Ok (), pfc))
    (sent : scalar.qp.timers node.id a a.payload new.tick new.deadline s.next_origin_seq blank =
      ok (.Ok (), cursor, middle))
    (ask : scalar.host.TransitionState.ask_card { back (.Ok (some (position, { SourceTick.view s g x.packets with
        generator := new.generator, pfc := pfc, selective := new.selective
        port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }))) with
      mechanism_transitions := transitions } node a middle = ok (.Ok (), y, out)) :
    Does sentBits flowOf qp x y node a blank out := by
  obtain ⟨N, token, E, placed, told⟩ := L.live real still owner prio was kept seat sent (ends := s.swift_receivers) rfl ask
  exact ⟨_, N, _, token, _, E, flow, position, i, g, some new, names, L.index, L.first, L.generator, step, rfl, placed, told⟩

end DispatchProof.HostArm
