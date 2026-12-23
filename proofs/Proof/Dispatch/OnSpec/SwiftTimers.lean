import Proof.Dispatch.OnSpec.SwiftLink

/-! # The two timers of the queue pairs in a run with Swift

The handlers of the pacing timer and of the retransmission timer are shared by all queue pairs. They return an error for a sender that is none.
So the sender of a timer is a RoCE pair, an HPCC pair or a Swift pair. `HpccFree` says that the image has no HPCC sender, and then each
timer that is not for a Swift sender is for a RoCE pair (`swift_or_roce_tick`, `swift_or_roce_timeout`). -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The event of the model has all fields of the event of the engine. -/
theorem wire_same {a b : Raw} {m n : Bool} (eq : wire a m = wire b n) : a = b := by
  have k := congrArg Event.key eq
  have time := UScalar.eq_of_val_eq (i := a.key.time_ns) (j := b.key.time_ns) (congrArg EventKey.timeNs k)
  have phase := UScalar.eq_of_val_eq (i := a.key.phase) (j := b.key.phase) (congrArg EventKey.phase k)
  have node := UScalar.eq_of_val_eq (i := a.key.origin_node) (j := b.key.origin_node) (congrArg EventKey.originNode k)
  have number := UScalar.eq_of_val_eq (i := a.key.origin_seq) (j := b.key.origin_seq) (congrArg EventKey.originSeq k)
  have target := UScalar.eq_of_val_eq (i := a.target) (j := b.target) (congrArg Event.target eq)
  have payload := UScalar.eq_of_val_eq (i := a.payload) (j := b.payload) (congrArg Event.payload eq)
  have kind := raised (congrArg Event.kind eq)
  obtain ⟨⟨_, _, _, _⟩, _, _, _⟩ := a
  obtain ⟨⟨_, _, _, _⟩, _, _, _⟩ := b
  simp only at time phase node number target payload kind
  subst time phase node number target payload kind
  rfl

/-- The image has no sender with HPCC. -/
def HpccFree (im : image.SimulationImage) : Prop := ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val, ∀ q, g.kind ≠ .Hpcc q

variable {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} {s₀ : image.HostState}

/-- No call changes the kind of a sender. -/
theorem HpccFree.here (free : HpccFree net) (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) {i : Nat}
    {g : image.FlowGeneratorState} (at' : k.state.generators.val[i]? = some g) : ∀ q, g.kind ≠ .Hpcc q := by
  intro q is
  have same := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at', Option.map_some] at same
  obtain ⟨g₀, at₀, fixed⟩ := Option.map_eq_some_iff.mp same.symm
  have kinds := congrArg Prod.snd fixed
  simp only [fixedOf, is] at kinds
  cases kind : g₀.kind <;> rw [kind] at kinds <;> try cases kinds
  exact free s₀ (List.mem_of_getElem? first) g₀ (List.mem_of_getElem? at₀) _ kind

/-- No sender with HPCC waits for the link. -/
theorem OccursAt.none_waits (now : OccursAt net slot k) (free : HpccFree net) (first : net.host_states.val[slot]? = some s₀) : ¬OtherWaits k :=
  fun ⟨_, _, _, _, _, _, _, q, at', kind⟩ => free.here now first at' q kind

/-- The sender of a flow is the RoCE pair `g`, so no other sender has the flow. -/
theorem OccursAt.no_other (now : OccursAt net slot k) (one : OneSender net) {i n : Nat} {g : image.FlowGeneratorState}
    (at' : k.state.generators.val[i]? = some g) (flow : g.flow.val = n) (roce : ∃ r, g.kind = .Roce r) : ¬OtherSender k n := by
  rintro ⟨g', mem, flow', other⟩
  obtain ⟨j, there⟩ := List.getElem?_of_mem mem
  obtain rfl := now.single one _ _ _ _ there at' (UScalar.eq_of_val_eq (flow'.trans flow.symm))
  obtain rfl := Option.some.inj (there.symm.trans at')
  exact roce.elim other

variable {id : Nat} {input : RoleState Rows .host} {a : Raw} {res : TransitionResult Rows .host}

/-- The tick succeeds only for a queue pair. -/
theorem ticked_roce {HPCC found : Bool} {c : scalar.host.pair.Context} {g g' : image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option image.HostPfcState} {sel sel' : Option roce_selective.HostSelectiveRoceState} {rows rows' : scalar.host.RoceRows}
    {step : scalar.host.pair.Tick} (hpcc : ∀ q, g.kind ≠ .Hpcc q) (swift : ∀ q, g.kind ≠ .Swift q)
    (run : scalar.host.pair.tick (transportOf g.kind found) HPCC c g next v link sel rows = ok (.Ok step, g', seq, sourced, pfc, sel', rows')) :
    ∃ r, g.kind = .Roce r := by
  rw [transport_other (fun ⟨q, is⟩ => hpcc q is) (fun ⟨q, is⟩ => swift q is)] at run
  cases found with
  | false => exact roce_ticked run
  | true =>
    have ne : scalar.host.pair.SELECTIVE ≠ scalar.host.pair.GO_BACK_N := fun eq => by
      have := congrArg UScalar.val eq; simp [scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N] at this
    unfold scalar.host.pair.tick at run
    rw [show protocolOf true = scalar.host.pair.SELECTIVE from rfl, ite_eq_right ne, ite_eq_left rfl] at run
    obtain ⟨r, _, _, _, _, is, _⟩ := DispatchProof.PairTick.selective_repeat_keeps run
    exact ⟨_, is⟩

/-- **Each pacing timer of a queue pair is a tick of the Swift specification, or the timer of a RoCE pair.** -/
theorem swift_or_roce_tick {seq : Nat} {flow : event.FlowId} {b : Born} (free : HpccFree net) (one : OneSender net) (now : OccursAt net slot input.privateState.rest)
    (first : net.host_states.val[slot]? = some s₀) (all : Healthy net ⟨id, .host, slot⟩ input)
    (does : PairTicks false flow input.privateState.rest (idle input) a b) (follows : Follows a seq (takes input a none b) res) :
    SwiftTick net a seq input res ∨ ¬OtherSender input.privateState.rest flow.val := by
  refine (swift_tick now all does follows).imp_right fun ⟨position, g, finds, at', no⟩ => ?_
  obtain ⟨found, position', g', _, _, _, _, _, _, _, ⟨i', index', first'⟩, there, _, _, run, _⟩ := does
  have own : g.flow = flow := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
  obtain ⟨i, index, first''⟩ := finds
  obtain rfl := Option.some.inj (index.symm.trans index')
  have eq := same (first''.symm.trans first')
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at eq
  subst eq
  obtain rfl := Option.some.inj (at'.symm.trans there)
  refine now.no_other one at' (congrArg (·.val) own) ?_
  exact ticked_roce (free.here now first at') no run

/-- **Each retransmission timer of a queue pair is a timeout of the Swift specification, or a timer that the Swift sender ignores, or the timer
    of a RoCE pair.** -/
theorem swift_or_roce_timeout {image : SimulationImage Rows} {h : model.TransitionHandler} {mark : Bool}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} (free : HpccFree net) (one : OneSender net)
    (now : OccursAt net slot input.privateState.rest) (first : net.host_states.val[slot]? = some s₀) (all : Healthy net ⟨id, .host, slot⟩ input)
    (call : Alarm.Alarms image (Renews (tokenFlow image) anyQp) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftExpires net a seq input res ∨
      SwiftStale image a input ∧ res.nextState.privateState.rest = input.privateState.rest ∧ res.children = [] ∨
      ¬OtherSender input.privateState.rest (tokenFlow image a) := by
  refine (swift_timeout now all call).imp_right (Or.imp_right fun ⟨g', mem, flow', no⟩ => ?_)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, renews, _⟩ := call
  obtain ⟨flow, position, i, g, _, carried, index, first', at', step, _⟩ := renews
  have own : g.flow = flow := now.occurs.named index first' at'
  have token : g.flow.val = tokenFlow image a := by rw [own]; exact carried
  obtain ⟨j, there⟩ := List.getElem?_of_mem mem
  obtain rfl := now.single one _ _ _ _ there at' (UScalar.eq_of_val_eq (flow'.trans token.symm))
  obtain rfl := Option.some.inj (there.symm.trans at')
  refine now.no_other one at' token ?_
  rcases step with ⟨_, r, is, _⟩ | ⟨r, _, _, is, _⟩ | ⟨q, is, _⟩ | ⟨q, is, _⟩
  exacts [⟨r, is⟩, ⟨r, is⟩, absurd is (free.here now first at' q), absurd is (no q)]

end DispatchProof.OnSpec
