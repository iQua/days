import Proof.Dispatch.HostAlarm
import Proof.Dispatch.HostChoice
import Proof.Dispatch.SourceTick

/-! # The queue pairs' timeouts on the shipped code

Each handler reads the token's flow, borrows that flow's first pair from its
host, runs the protocol's own timeout on it, and sends the timers. `lent` says
what the borrow reads and writes, for every shape of the host store. `Renews`
is the step of the arm: the protocol part `Qp` is a parameter. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

/-! ## The borrow of one pair -/

/-- The host after the view `w` is written back at `position`. -/
def written (s : image.HostState) (position : Usize) (w : scalar.SourceView) : image.HostState :=
  { s with
    generators := s.generators.set position w.generator, next_payload_seq := w.next_payload_seq
    sourced_packets := w.sourced_packets, pfc := w.pfc, roce_selective := w.selective
    queue := w.port.queue
    tx_ready_pending := w.port.tx_ready_pending, next_origin_seq := w.port.next_origin_seq }

/-- What `flow_source_mut` lends, and what its write-back leaves. -/
structure Lent (x : Rust) (slot : Nat) (flow : event.FlowId) (position : Usize) (s : image.HostState)
    (i : stage_index.HostStageSlot) (g : image.FlowGeneratorState)
    (back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust) :
    Prop where
  state : (states x.hosts)[slot]? = some s
  index : (indices x.hosts)[slot]? = some i
  first : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)
  generator : s.generators.val[position.val]? = some g
  back : ∀ w, ∃ hs, back (.Ok (some (position, w))) = { x with hosts := hs } ∧
    indices hs = indices x.hosts ∧ states hs = (states x.hosts).set slot (written s position w)

theorem lent {x : Rust} {node : image.NodeDescriptor} {flow : event.FlowId}
    {position : Usize} {v : scalar.SourceView}
    {back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust}
    (whole : x.local_node = none)
    (run : scalar.TransitionState.flow_source_mut x node flow = ok (.Ok (some (position, v)), back)) :
    ∃ s i g, Lent x node.state_slot.val flow position s i g back ∧ v = SourceTick.view s g x.packets := by
  unfold scalar.TransitionState.flow_source_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨o1, index'⟩, first, run⟩ := bound run
  have still : index' = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  subst still
  cases o1 with
  | none => cases same run
  | some found =>
  obtain ⟨⟨sv, putView⟩, source, run⟩ := bound run
  cases same run
  unfold scalar.source_view at source
  obtain ⟨⟨g, putGenerator⟩, generator, source⟩ := bound source
  cases same source
  obtain ⟨generatorAt, generatorPut⟩ := taken generator
  refine ⟨s, i, g, ⟨at' ▸ E.state, at' ▸ E.index, first, generatorAt, fun w => ⟨_, rfl, ?_, ?_⟩⟩, rfl⟩
  · rw [E.indexed]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.index
    exact (congrArg _ eq.symm).trans (List.set_getElem_self fits)
  · rw [E.stored, at']
    have put : putGenerator w.generator = s.generators.set position w.generator :=
      alloc.vec.Vec.ext _ _ ((generatorPut w.generator).trans (by simp))
    simp only [written, ← put]

/-! ## The parked index -/

/-- What a timeout does with the parked index: it removes the released pair. -/
def released (pfc : Option image.HostPfcState) (cls : U8) : Option Usize →
    Result (Option image.HostPfcState)
  | none => ok pfc
  | some position => scalar.host.timeout.unpark pfc cls position

/-- The index and the HPCC records of a host are apart. -/
theorem released_unrecorded {pfc pfc' : Option image.HostPfcState} {cls : U8} {position : Option Usize}
    (run : released pfc cls position = ok pfc') :
    released (unrecorded pfc) cls position = ok (unrecorded pfc') ∧ recordsOf pfc' = recordsOf pfc := by
  cases position with
  | none => cases same run; exact ⟨rfl, rfl⟩
  | some position =>
  unfold released scalar.host.timeout.unpark at run ⊢
  cases pfc with
  | none => cases same run; exact ⟨rfl, rfl⟩
  | some link =>
    dsimp only at run
    obtain ⟨i, cast, run⟩ := bound run
    obtain ⟨⟨set, put⟩, index, run⟩ := bound run
    obtain ⟨⟨hit, set'⟩, remove, run⟩ := bound run
    cases same run
    rcases link with ⟨paused, parked, _ | (_ | _ | _)⟩ <;>
      (refine ⟨?_, rfl⟩; dsimp only [unrecorded]; rw [cast, bind_ok]
       rw [index, bind_ok]; simp only [uncurry]; rw [remove, bind_ok]; rfl)

theorem isSome_unrecorded (pfc : Option image.HostPfcState) : (unrecorded pfc).isSome = pfc.isSome := by
  rcases pfc with _ | ⟨_, _, _ | (_ | _ | _)⟩ <;> rfl

/-! ## The step of the arm -/

/-- What becomes of a pair whose timeout was live. -/
structure Renewal where
  generator : image.FlowGeneratorState
  pfc : Option image.HostPfcState
  selective : Option roce_selective.HostSelectiveRoceState
  tick : Option U64
  deadline : Option U64

/-- One protocol's timeout of the pair at a position. `none` is a stale one. -/
abbrev Qp := image.SimulationImage → event.FlowId → Option image.HostPfcState →
  Option roce_selective.HostSelectiveRoceState → Usize → image.FlowGeneratorState → Raw →
  Option Renewal → Prop

/-- **The step of a queue pair's timeout.** `flowOf` is the image's flow of the
    token. The flow's first pair on this host takes the timeout. -/
def Renews (flowOf : Raw → Nat) (qp : Qp) : Step (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, kept, a, after, ops =>
    ∃ (flow : event.FlowId) (position : Usize) (i : stage_index.HostStageSlot)
      (g : image.FlowGeneratorState) (out : Option Renewal),
      flow.val = flowOf a ∧ kept.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) ∧
      kept.state.generators.val[position.val]? = some g ∧
      qp kept.net flow kept.state.pfc kept.state.roce_selective position g a out ∧
      match out with
      | none => after = kept ∧ ops = []
      | some new => ops = Alarm.timers new.tick new.deadline ∧
          after = { kept with state := { kept.state with
            generators := kept.state.generators.set position new.generator, pfc := new.pfc
            roce_selective := new.selective } }

/-- The result of the step is unique, if the protocol's is. -/
theorem Renews.once {flowOf : Raw → Nat} {qp : Qp}
    (unique : ∀ {net flow pfc sel position g a out out'}, qp net flow pfc sel position g a out →
      qp net flow pfc sel position g a out' → out = out') :
    ∀ {k rest a rest1 rest2 ops1 ops2}, Renews flowOf qp k rest a rest1 ops1 →
      Renews flowOf qp k rest a rest2 ops2 → rest1 = rest2 ∧ ops1 = ops2 := by
  intro k rest a rest1 rest2 ops1 ops2 left right
  cases k with
  | switch => exact left.elim
  | host =>
    obtain ⟨flow, position, i, g, out, token, index, first, at', step, result⟩ := left
    obtain ⟨flow', position', i', g', out', token', index', first', at'', step', result'⟩ := right
    obtain rfl : flow = flow' := UScalar.eq_of_val_eq (token.trans token'.symm)
    obtain rfl := Option.some.inj (index.symm.trans index')
    obtain rfl := Option.some.inj (Prod.mk.inj (same (first.symm.trans first'))).1
    obtain rfl := Option.some.inj (at'.symm.trans at'')
    obtain rfl := unique step step'
    cases out with
    | none => exact ⟨result.1.trans result'.1.symm, result.2.trans result'.2.symm⟩
    | some new => exact ⟨result.2.trans result'.2.symm, result.1.trans result'.1.symm⟩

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

/-- The row of the host that lent its pair. -/
abbrev lender (sentBits : SentBits) (x : Rust) (slot : Nat) (s : image.HostState) : Row Kept :=
  row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot s

/-- A borrow that is only read leaves every host as it was. -/
theorem Lent.untouched (L : Lent x slot flow position s i g back) :
    ∃ hs, back (.Ok (some (position, SourceTick.view s g x.packets))) = { x with hosts := hs } ∧
      hosts sentBits { x with hosts := hs } = hosts sentBits x ∧ states hs = states x.hosts := by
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
  exact ⟨hs, eq, by simp only [hosts, state, stay, index], state.trans stay⟩

/-- **A stale timeout changes nothing.** -/
theorem Lent.stale (L : Lent x slot flow position s i g back) (real : Real (hostStorage sentBits) x) :
    Rung sentBits x (back (.Ok (some (position, SourceTick.view s g x.packets)))) slot a (lender sentBits x slot s)
      (lender sentBits x slot s) [] s.next_origin_seq blank blank := by
  obtain ⟨hs, eq, all, same⟩ := L.untouched
  have here : (hosts sentBits x)[slot]? = some (lender sentBits x slot s) := by
    rw [hosts, List.getElem?_mapIdx, L.state]; rfl
  rw [eq]
  refine ⟨here, ?_, rfl, ?_, rfl, rfl, ⟨[], _, .nil .., rfl, by simp, by simp⟩, rfl, rfl, real.single, rfl, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
  · change hosts sentBits _ = (hosts sentBits x).set slot _
    rw [all]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp here
    exact ((congrArg _ eq.symm).trans (List.set_getElem_self fits)).symm
  · rfl
  · intro n p
    simp only [HostArm.held, same]

/-- The records of the run are not part of any row. -/
theorem Rung.logged {R N : Row Kept} {ops : List (event.EventKind × U64)} {seq : U64} (E : Rung sentBits x y slot a R N ops seq blank out)
    {transitions : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord} :
    Rung sentBits x { y with mechanism_transitions := transitions } slot a R N ops seq blank out :=
  ⟨E.old, E.own, E.switches, E.same, E.ids, E.start, E.sent, E.stored, E.whole, E.single, E.timers, E.net, E.choices, ⟨E.calm.1, E.calm.2⟩, E.records⟩

/-- **A live timeout** rewrites its pair, the host's link state and
    its selective senders, and sends its timers. The records of the run may grow. -/
theorem Lent.live (L : Lent x slot flow position s i g back) (real : Real (hostStorage sentBits) x)
    {g' : image.FlowGeneratorState} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {tick deadline : Option U64}
    {cursor : U64} {transitions : alloc.vec.Vec mechanism_trace.MechanismTransitionRecord}
    (kept : g'.flow = g.flow) (records : recordsOf pfc = recordsOf s.pfc)
    (sent : scalar.qp.timers a.target a a.payload tick deadline s.next_origin_seq blank =
      ok (.Ok (), cursor, out))
    (eq : y = { back (.Ok (some (position, { SourceTick.view s g x.packets with
        generator := g', pfc := pfc, selective := sel
        port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }))) with
      mechanism_transitions := transitions }) :
    ∃ N, Rung sentBits x y slot a (lender sentBits x slot s) N (Alarm.timers tick deadline) s.next_origin_seq blank out ∧
      N.rest = { (lender sentBits x slot s).rest with state := { erase s with
        generators := s.generators.set position g', pfc := unrecorded pfc, roce_selective := sel } } := by
  obtain ⟨rows, S⟩ := timed sent
  obtain ⟨hs, put, index, state⟩ := L.back { SourceTick.view s g x.packets with
    generator := g', pfc := pfc, selective := sel
    port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } }
  let s' : image.HostState := { s with
    generators := s.generators.set position g', pfc := pfc, roce_selective := sel, next_origin_seq := cursor }
  have made : written s position { SourceTick.view s g x.packets with
      generator := g', pfc := pfc, selective := sel
      port := { (SourceTick.view s g x.packets).port with next_origin_seq := cursor } } = s' := rfl
  rw [made] at state
  rw [put] at eq
  have count : cursor.val = s.next_origin_seq.val + (Alarm.timers tick deadline).length := by
    have := congrArg List.length S.wires
    simp only [List.length_map, sends, List.length_mapIdx] at this
    rw [(batch_result S.batch).2.1, this]
  have ledger : ∀ id, (s'.generators.val.any fun g => decide (g.flow = id)) =
      s.generators.val.any fun g => decide (g.flow = id) := by
    intro id
    have := flows_kept L.generator kept id
    simpa [s'] using this
  have here : (hosts sentBits x)[slot]? = some (lender sentBits x slot s) := by
    rw [hosts, List.getElem?_mapIdx, L.state]; rfl
  subst eq
  refine ⟨lender sentBits x slot s', ⟨here, ?_, rfl, ?_, rfl, rfl, ⟨rows, cursor, S⟩, rfl, rfl, real.single, rfl, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · change hosts sentBits _ = (hosts sentBits x).set slot _
    simp only [hosts, state, index]
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    by_cases at' : slot = j
    · subst at'
      by_cases fits : slot < (states x.hosts).length <;> simp [fits]
    · simp [at']
  · simp only [lender, row, ← count]; rfl
  · exact fun n p => held_host L.state state rfl fun _ _ => by rw [show recordsOf s'.pfc = _ from records]
  · have records' : recordsOf s'.pfc = recordsOf s.pfc := records
    simp only [lender, row, ledger, records']; rfl

end DispatchProof.HostArm
