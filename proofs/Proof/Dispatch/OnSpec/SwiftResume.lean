import Proof.Dispatch.OnSpec.SwiftSender

/-! # The restart of parked Swift senders in a whole run

A pause frame or a credit return first goes through the handler that all transports share. Then the parked Swift senders
of the host may start again. `swift_resume` says that each restart is the one of `Swift/Spec.lean`, and which senders get
one. The shared handler does not write a Swift sender (`link_swift`). No concrete case of `swift_resume` is checked. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (SenderInv senderConfigOf)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **Which parked Swift senders may start again** after this packet: none, or those that pass. `before` and `after` are
    the link of the host around the packet. The end of a pause wakes the flows of its class, and a credit return wakes the
    flows whose next packet the credits now pay for. -/
def wakened (net : image.SimulationImage) (before after : Option image.HostPfcState) :
    image.PacketKind → Option (event.FlowId → image.SwiftGenerator → Prop)
  | .Pfc header => if shut before header.priority.val && !shut after header.priority.val then
      some fun flow _ => scalar.image_flow_priority net flow = ok (.Ok header.priority) else none
  | .CreditReturn _ => (creditOf after).map fun _ => fun flow q => Holds net flow q after false
  | _ => none

/-- **The restarts of the specification.** The senders at the listed places take their turn in this order. A parked pair
    that passes takes the step `onResume`, and the others stay as they are. The last list has the ticks: the token of the
    pair and the time. -/
inductive Resumes (passes : event.FlowId → image.SwiftGenerator → Prop) (now stop : U64) :
    List Nat → List image.FlowGeneratorState → List image.FlowGeneratorState → List (event.PayloadId × U64) → Prop
  | done {l} : Resumes passes now stop [] l l []
  | stays {i places l l' ticks g} (here : l[i]? = some g)
      (waits : ∀ q, g.kind = .Swift q → q.pause_parked = true → ¬passes g.flow q)
      (rest : Resumes passes now stop places l l' ticks) : Resumes passes now stop (i :: places) l l' ticks
  | resumes {i places l l' ticks g g' q q'} {tick : Option U64} (here : l[i]? = some g) (kind : g.kind = .Swift q)
      (parked : q.pause_parked = true) (may : passes g.flow q)
      (spec : SwiftSpec.onResume (senderConfigOf q) (swiftState g q) stop.val now.val = .ok (swiftState g' q', tick.map (·.val)))
      (kind' : g'.kind = .Swift q') (config : senderConfigOf q' = senderConfigOf q) (flow : g'.flow = g.flow)
      (rest : Resumes passes now stop places (l.set i g') l' ticks) :
      Resumes passes now stop (i :: places) l l' ((tick.map (q.pacing_timer_payload, ·)).toList ++ ticks)

/-- The restarts of the engine are those of the specification. -/
theorem Resumes.of {test : Test} {passes : event.FlowId → image.SwiftGenerator → Prop} {now stop : U64} {places : List Nat}
    {l l' : List image.FlowGeneratorState} {ticks : List (event.PayloadId × U64)} (all : Revives test now stop places l l' ticks)
    (usual : ∀ g ∈ l, ∀ q, g.kind = .Swift q → SenderInv q)
    (yes : ∀ {flow q}, SenderInv q → test flow q = ok (.Ok true) → passes flow q)
    (no : ∀ {flow q}, SenderInv q → test flow q = ok (.Ok false) → ¬passes flow q) : Resumes passes now stop places l l' ticks := by
  induction all with
  | done => exact .done
  | stays here waits _ ih =>
    exact .stays here (fun q is parked => no (usual _ (List.mem_of_getElem? here) q is) (waits q is parked)) (ih usual)
  | @restarts i places l l' ticks g q q' tick departs status here kind parked test' step _ ih =>
    have inv := usual _ (List.mem_of_getElem? here) q kind
    obtain ⟨spec, config, inv'⟩ := revived_spec g.bytes_emitted g.packets_emitted inv step
    refine .resumes (g' := { g with
        next_emission := { g.next_emission with status := status, departure_time_ns := departs }, kind := .Swift q' })
      here kind parked (yes inv test') spec rfl config rfl (ih fun g1 mem p is => ?_)
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · exact usual g1 mem p is
    · cases is; exact inv'

variable {net : image.SimulationImage} {content : Nat → Nat → Option Content} {carried : Carried} {a : Raw} {mark : Bool} {seq : Nat} {id slot : Nat}
  {input : RoleState Rows .host} {res : TransitionResult Rows .host}

/-- **The shared handler of a pause frame or of a credit return writes no Swift sender.** -/
theorem link_swift {HPCC : Bool} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {packet : image.PacketDescriptor}
    (came : Brings content a packet) (link : (∃ h, packet.kind = .Pfc h) ∨ ∃ h, packet.kind = .CreditReturn h)
    (counted : ∀ g ∈ input.privateState.rest.state.generators.val, Counted input.privateState.rest.state.roce_selective g)
    (does : hostReplies HPCC content carried .host input a plan timer) (i : Nat) (g : image.FlowGeneratorState) (q : image.SwiftGenerator)
    (here : plan.rest.state.generators.val[i]? = some g) (kind : g.kind = .Swift q) :
    input.privateState.rest.state.generators.val[i]? = some g := by
  let P := fun l m : List image.FlowGeneratorState => (∀ g ∈ l, Counted input.privateState.rest.state.roce_selective g) →
    ∀ (i : Nat) (g : image.FlowGeneratorState) (q : image.SwiftGenerator), m[i]? = some g → g.kind = .Swift q → l[i]? = some g
  have base : ∀ l, P l l := fun _ _ _ _ _ at' _ => at'
  have more : ∀ {C : Type} {read : core.ops.function.Fn C event.FlowId (core.result.Result U8 scalar.ExecutionError)} {ctx : C} {stop : U64}
      {l m : List image.FlowGeneratorState} {i : Nat} {g g' o records records'}, l[i]? = some g →
      scalar.pfc.resume.restart_one read a stop g input.privateState.rest.state.roce_selective ctx records = ok (.Ok o, g', records') →
      P (l.set i g') m → P l m := by
    intro C read ctx stop l m i g g' o records records' at' one rest counted j g1 q there is
    obtain ⟨kept, _⟩ := restarted_one (counted g (List.mem_of_getElem? at')) one
    have old := rest (fun g2 mem => (List.mem_or_eq_of_mem_set mem).elim (counted g2) fun eq => eq ▸ kept.counted) j g1 q there is
    by_cases same' : i = j
    · subst same'
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at old
      cases old
      have eq := congrArg Prod.snd kept.fixed
      simp only [fixedOf, is] at eq
      cases before : g.kind <;> rw [before] at eq <;> try cases eq
      exact (swift_pairless before one).elim
    · rwa [List.getElem?_set_ne same'] at old
  obtain ⟨k, does⟩ := does
  obtain ⟨p, came', takes⟩ := Kind.brings does
  cases came.once came'
  rcases link with ⟨h, is⟩ | ⟨h, is⟩
  · obtain rfl : k = .pause := Kind.takes_once (HPCC := HPCC) takes ⟨h, is⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, resumed, rfl, _⟩ := does
    unfold Resumed at resumed
    split at resumed
    · obtain ⟨_, _, _, _, _, _, _, _, _, starts, _⟩ := resumed
      exact restarted_each (P := P) starts base more counted i g q here kind
    · obtain ⟨_, _, _, rfl, _⟩ := resumed; exact here
  · obtain rfl : k = .credit := Kind.takes_once (HPCC := HPCC) takes ⟨h, is⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, starts, rfl, _⟩ := does
    exact restarted_each (P := P) starts base more counted i g q here kind

/-- A pause frame and a credit return cancel no timer. -/
theorem link_untimed {HPCC : Bool} {content : Nat → Nat → Option Content} {carried : Nat → Nat → Option Hops} {input : RoleState Rows .host}
    {a : Raw} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {packet : image.PacketDescriptor} (came : Brings content a packet)
    (link : (∃ h, packet.kind = .Pfc h) ∨ ∃ h, packet.kind = .CreditReturn h) (does : hostReplies HPCC content carried .host input a plan timer) :
    timer = none := by
  obtain ⟨k, does⟩ := does
  obtain ⟨p, came', takes⟩ := Kind.brings does
  cases came.once came'
  rcases link with ⟨h, is⟩ | ⟨h, is⟩
  · obtain rfl : k = .pause := Kind.takes_once (HPCC := HPCC) takes ⟨h, is⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, none'⟩ := does
    exact none'
  · obtain rfl : k = .credit := Kind.takes_once (HPCC := HPCC) takes ⟨h, is⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, none'⟩ := does
    exact none'

/-- **The Swift part of a pause frame or of a credit return.** `first` is the step of the shared handler: it writes no Swift
    sender. Then the parked senders that `wakened` names take the step `onResume` of the specification, or none does. The
    host sends the ticks of the specification after what the shared handler sends. -/
def SwiftResume (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) (first : Plan HostArm.Kept) : Prop :=
  ∃ (packet : image.PacketDescriptor) (gens : alloc.vec.Vec image.FlowGeneratorState) (ticks : List (event.PayloadId × U64)),
    Brings content a packet ∧ ((∃ h, packet.kind = .Pfc h) ∨ ∃ h, packet.kind = .CreditReturn h) ∧
    (∀ (i : Nat) (g : image.FlowGeneratorState) (q : image.SwiftGenerator), first.rest.state.generators.val[i]? = some g → g.kind = .Swift q →
      input.privateState.rest.state.generators.val[i]? = some g) ∧
    (match wakened net input.privateState.rest.state.pfc first.rest.state.pfc packet.kind with
      | some passes => Resumes passes a.key.time_ns net.stop_time_ns (swiftPlaces first.rest.state.generators.val)
          first.rest.state.generators.val gens.val ticks
      | none => gens.val = first.rest.state.generators.val ∧ ticks = []) ∧
    Follows input a mark seq { first with
      rest := { first.rest with state := { first.rest.state with generators := gens } }
      ops := first.ops ++ restartOps a.target a.key.time_ns none ticks } res

/-- The test for a class reads the class of the flow. -/
theorem class_test {p : U8} {flow : event.FlowId} {q : image.SwiftGenerator} {b : Bool} (run : classTest net p flow q = ok (.Ok b)) :
    ∃ p', scalar.image_flow_priority net flow = ok (.Ok p') ∧ b = decide (p' = p) := by
  change scalar.host.TransitionState.host_swift_resume_pfc.closure.Insts.CoreOpsFunctionFnPairFlowIdShared4SwiftGeneratorResultBoolExecutionError.call
    (net, p) (flow, q) = _ at run
  unfold scalar.host.TransitionState.host_swift_resume_pfc.closure.Insts.CoreOpsFunctionFnPairFlowIdShared4SwiftGeneratorResultBoolExecutionError.call at run
  obtain ⟨r, class', run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok p' =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run
    exact ⟨p', class', rfl⟩

/-- The test for credits is `Holds`. -/
theorem credit_test {link : Option image.HostPfcState} {credit : image.CreditEgressState} (has : creditOf link = some credit)
    {flow : event.FlowId} {q : image.SwiftGenerator} (usual : SenderInv q) {b : Bool} (run : creditTest credit flow q = ok (.Ok b)) :
    ∀ blocked, Holds net flow q link blocked ↔ blocked = !b := by
  intro blocked
  change scalar.host.TransitionState.host_swift_resume_credit.closure.Insts.CoreOpsFunctionFnPairFlowIdShared3SwiftGeneratorResultBoolExecutionError.call
    credit (flow, q) = _ at run
  unfold scalar.host.TransitionState.host_swift_resume_credit.closure.Insts.CoreOpsFunctionFnPairFlowIdShared3SwiftGeneratorResultBoolExecutionError.call at run
  change (if q.next_psn ≥ q.total_bytes then _ else _) = _ at run
  cases link with
  | none => cases has
  | some l =>
  unfold Holds
  rw [has]
  dsimp only
  split at run
  · rename_i done
    cases same run
    have done : ¬q.next_psn.val < q.total_bytes.val := by scalar_tac
    simp only [ite_eq_right done, Bool.not_true]
    constructor
    · rintro ⟨needed, rfl, zero⟩
      exact decide_eq_false (by scalar_tac)
    · rintro rfl
      exact ⟨0#u64, (decide_eq_false (by scalar_tac)).symm, rfl⟩
  · rename_i more
    have more : q.next_psn.val < q.total_bytes.val := by scalar_tac
    obtain ⟨size, sized, run⟩ := bound run
    obtain ⟨needed, units, run⟩ := bound run
    cases same run
    obtain ⟨size', sized', value⟩ := SwiftProof.packet_size_refines q.mtu_bytes q.total_bytes q.next_psn usual.next_le_total
    have shared : RustSwift.swift.packet_size = swift.packet_size := by with_unfolding_all rfl
    rw [shared] at sized'
    cases same (sized.symm.trans sized')
    simp only [ite_eq_left more]
    have flips : (!decide (needed ≤ credit.available_credits)) = decide (credit.available_credits < needed) := by
      by_cases le : needed ≤ credit.available_credits
      · rw [decide_eq_true le, decide_eq_false (by scalar_tac)]; rfl
      · rw [decide_eq_false le, decide_eq_true (by scalar_tac)]; rfl
    rw [flips]
    constructor
    · rintro ⟨needed', rfl, size', value', units'⟩
      obtain rfl : size' = size := UScalar.eq_of_val_eq (value'.trans value.symm)
      cases same (units.symm.trans units')
      rfl
    · rintro rfl
      exact ⟨needed, rfl, size, value, units⟩

/-- **Each restart of a Swift sender is a step of the specification.** The step of the shared handler comes first. -/
theorem swift_resume {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} (now : OccursAt net slot input.privateState.rest)
    (all : Healthy net ⟨id, .host, slot⟩ input)
    (does : reopening content (hostReplies false content carried) .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    ∃ first, hostReplies false content carried .host input a first timer ∧ SwiftResume net content a mark seq input res first := by
  obtain ⟨packet, first, gens, ticks, came, base, opens, rfl⟩ := does
  have link : (∃ h, packet.kind = .Pfc h) ∨ ∃ h, packet.kind = .CreditReturn h := by
    unfold Reopens at opens
    split at opens
    exacts [.inl ⟨_, ‹_›⟩, .inr ⟨_, ‹_›⟩, opens.elim]
  have old := link_swift came link now.occurs.counted base
  obtain rfl := link_untimed came link base
  refine ⟨first, base, packet, gens, ticks, came, link, old, ?_, follows⟩
  have image := (replies_swift base).2.1.trans now.occurs.image
  have usual : ∀ g ∈ first.rest.state.generators.val, ∀ q, g.kind = .Swift q → SenderInv q := by
    intro g mem q is
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
    exact (all.pair now (List.mem_of_getElem? (old i g q at' is)) is).2.1
  unfold Reopens at opens
  rw [image] at opens
  unfold wakened
  rcases link with ⟨h, is⟩ | ⟨h, is⟩ <;> rw [is] at opens ⊢ <;> simp only at opens ⊢ <;> split at opens
  · rename_i released
    rw [ite_eq_left released]
    refine Resumes.of opens usual (fun _ run => ?_) (fun _ run => ?_)
    · obtain ⟨p, class', eq⟩ := class_test run
      rw [class', of_decide_eq_true eq.symm]
    · obtain ⟨p, class', eq⟩ := class_test run
      rw [class']
      intro is
      cases same is
      exact of_decide_eq_false eq.symm rfl
  · rename_i released
    rw [ite_eq_right released]; exact opens
  · rename_i credit has
    rw [has]
    refine Resumes.of opens usual (fun inv run => ?_) (fun inv run => ?_)
    · exact (credit_test has inv run false).mpr rfl
    · exact fun is => by cases (credit_test has inv run false).mp is
  · rename_i none'
    rw [none']; exact opens

end DispatchProof.OnSpec
