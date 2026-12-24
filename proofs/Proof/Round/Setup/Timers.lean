import Proof.Round.Setup.Lists
import Proof.Accept.SenderKinds

/-! # The timer packets of an accepted image

A queue pair has a timer packet at the host that sends, and a receiver of Swift one at the host that receives. The validator finds the packet of each pair (`Tokened`, `Vetted`), and it finds an owner
for each timer packet (`Noted.owned`). So each timer packet of the image has exactly one host that names it: the source of its flow, or the target for the drain timer of Swift (`named`, `home_of`). -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Start (bound same slice_at slice_val isTcpData tokenOf)
open DispatchProof.HostArm (kindOf)

variable {HPCC SPRAY SWIFT : Bool} {im : image.SimulationImage} {last : DispatchProof.Accept.Notes} {p : Packet}

/-- The LP where the timer packet `p` of flow `f` fires: the target for the drain timer of Swift, and otherwise the source. -/
def ownerOf (p : Packet) (f : image.FlowDescriptor) : event.NodeId := match p.kind with
  | .SwiftDrainTimer => f.target
  | _ => f.source

/-- **A pending pacing timer fires at the LP that owns it** (`validate_events`, the case `PacingTimer`). -/
def Owned (im : image.SimulationImage) : Prop :=
  ∀ e ∈ im.initial_events.val, e.kind = .PacingTimer → ∀ q ∈ im.initial_packets.val, q.id = e.payload → ∃ f ∈ im.flows.val, f.id = q.flow ∧ e.target = ownerOf q f

theorem timer_kind : isTimer p = true ↔ kindOf p.kind = .rocePacingTimer := by
  unfold isTimer
  cases p.kind <;> simp [kindOf]

theorem passed_of (a : Accept.Accepted HPCC SPRAY SWIFT im last) : ∃ via, Start.Passed im via := by
  have p := a.premises.1
  cases SWIFT with
  | false => exact ⟨_, p.toPassed⟩
  | true => obtain ⟨rfl, rfl, p⟩ := p; exact ⟨_, p.toPassed⟩

/-- The number of a flow is its place. -/
theorem flows_dense (a : Accept.Accepted HPCC SPRAY SWIFT im last) (i : Nat) (w : image.FlowDescriptor) (at' : im.flows.val[i]? = some w) : w.id.val = i := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
  simpa [slice_val, eq] using flow_ids_dense a.flowIds i (by simpa [slice_val] using inside)

/-- Two flows with one number are one flow. -/
theorem flow_once (a : Accept.Accepted HPCC SPRAY SWIFT im last) {f g : image.FlowDescriptor} (one : f ∈ im.flows.val) (two : g ∈ im.flows.val) (eq : f.id = g.id) : f = g := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem one
  obtain ⟨j, hj⟩ := List.getElem?_of_mem two
  have : i = j := by rw [← flows_dense a i f hi, ← flows_dense a j g hj, eq]
  subst this
  exact Option.some.inj (hi.symm.trans hj)

/-- Each host state of the image belongs to an LP. -/
theorem host_node (a : Accept.Accepted HPCC SPRAY SWIFT im last) {i : Nat} {h : image.HostState} (at' : im.host_states.val[i]? = some h) :
    ∃ n ∈ im.nodes.val, n.kind = .Host ∧ n.state_slot.val = i := by
  obtain ⟨_, P⟩ := passed_of a
  have inside := (P.exact.1.2 i).mpr (List.getElem?_eq_some_iff.mp at').1
  simp only [Slots.named, List.mem_filterMap, Option.ite_none_right_eq_some] at inside
  obtain ⟨d, declared, kind, slot⟩ := inside
  refine ⟨d, declared, ?_, Option.some.inj slot⟩
  cases k : d.kind with
  | Host => rfl
  | Switch => rw [k] at kind; exact nomatch kind

/-- **The packet of a drain timer** is a packet of the image, of the flow of its receiver (`validate_receiver_drain`). -/
theorem drain_of (vetted : OnSpec.Vetted im) {s : image.HostState} (mem : s ∈ im.host_states.val) {r : image.SwiftReceiverState} (mr : r ∈ (HostArm.receiversOf s).swift) :
    ∃ d ∈ im.initial_packets.val, d.id = r.drain_timer_payload ∧ d.kind = .SwiftDrainTimer ∧ d.flow = r.flow := by
  obtain ⟨_, _, _, _, _, _, _, token, _, _, own, run⟩ := vetted.receivers s mem r mr
  unfold RustSwift.validate.swift.validate_receiver_state at run
  obtain ⟨c, _, run⟩ := bound run
  cases c with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨c, _, run⟩ := bound run
  cases c with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok =>
  simp only [bind_ok] at run
  unfold RustSwift.validate.swift.validate_receiver_drain at run
  cases token with
  | none => simp at run
  | some d =>
  dsimp only at run
  obtain ⟨md, id⟩ := own d rfl
  obtain ⟨other, flow, run⟩ := bound run
  split at run
  · simp at run
  rename_i alike
  have flow : d.flow = r.flow := by
    simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, RustSwift.event.FlowId.Insts.CoreCmpPartialEqFlowId,
      RustSwift.event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, alike] using flow
  obtain ⟨is, kind, run⟩ := bound run
  cases is with
  | false => simp at run
  | true => exact ⟨d, md, id, (by cases k : d.kind <;> rw [k] at kind <;> exact nomatch same kind), flow⟩

/-- **Each timer packet of the image is named by a host.** -/
theorem named (a : Accept.Accepted HPCC SPRAY SWIFT im last) (mem : p ∈ im.initial_packets.val) (is : isTimer p = true) : ∃ k, TokenAt im k p.id := by
  obtain ⟨f, id, owns⟩ := a.packets.owned p mem (timer_kind.mp is)
  have host : ∀ h ∈ im.host_states.val, hostTokens h p.id → ∃ k, TokenAt im k p.id := by
    intro h mh names
    obtain ⟨i, at'⟩ := List.getElem?_of_mem mh
    obtain ⟨n, mn, kind, slot⟩ := host_node a at'
    obtain ⟨k, here⟩ := List.getElem?_of_mem mn
    exact ⟨k, n, h, here, kind, slot ▸ at', names⟩
  have sender : ∀ {k : image.FlowGeneratorKind}, (Accept.senderOf im f.id).map (·.1.kind) = some k → (∀ g : image.FlowGeneratorState, g.kind = k → tokenOf g = some p.id) → ∃ k, TokenAt im k p.id := by
    intro k found token
    obtain ⟨g, look, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨h, mh, _, mg, rfl, _⟩ := Accept.sender_found look
    exact host h mh (.inl ⟨_, mg, token _ rfl⟩)
  unfold Accept.ownToken at owns
  unfold isTimer at is
  cases kind : p.kind <;> rw [kind] at is <;> simp only [kind] at owns <;> cases is
  case SwiftDrainTimer =>
    obtain ⟨r, mr, eq⟩ := List.any_eq_true.mp owns
    obtain ⟨h, mh, mr⟩ := List.mem_flatMap.mp mr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
    cases swift : h.swift_receivers with
    | none => simp [HostArm.receiversOf, swift] at mr
    | some s => exact host h mh (.inr ⟨s, swift, r, by simpa [HostArm.receiversOf, swift] using mr, eq.2⟩)
  all_goals
    cases found : (Accept.senderOf im f.id).map (·.1.kind) with
    | none => simp [found] at owns
    | some k =>
      cases k <;> simp [found] at owns
      exact sender found fun g is => by simp [tokenOf, is, owns]

/-- **The host that names a timer packet** is the one where the packet fires. -/
theorem home_of (a : Accept.Accepted HPCC SPRAY SWIFT im last) (mem : p ∈ im.initial_packets.val) {k : Nat} (at' : TokenAt im k p.id) :
    ∃ n f, im.nodes.val[k]? = some n ∧ f ∈ im.flows.val ∧ f.id = p.flow ∧ n.id = ownerOf p f := by
  obtain ⟨_, P⟩ := passed_of a
  obtain ⟨n, h, here, host, slot, names⟩ := at'
  have same_one : ∀ d ∈ im.initial_packets.val, d.id = p.id → d = p := fun d md id => List.inj_on_of_nodup_map P.packets md mem (congrArg UScalar.val id)
  refine ⟨n, ?_⟩
  rcases names with ⟨g, mg, token⟩ | ⟨s, swift, r, mr, token⟩
  · obtain ⟨d, md, id, check⟩ := a.tokened h (List.mem_of_getElem? slot) g mg p.id token
    obtain ⟨d', md', id', flow, _⟩ := Senders.tokens a.tokened h (List.mem_of_getElem? slot) g mg p.id token
    obtain rfl := same_one d md id
    obtain rfl := same_one d' md' id'
    obtain ⟨m, at''⟩ := List.getElem?_of_mem mg
    obtain ⟨f, source, label, place, _⟩ := Senders.placed_at P.sends (List.mem_of_getElem? here) host slot at''
    refine ⟨f, here, List.mem_of_getElem? place, label.trans flow.symm, ?_⟩
    have : ownerOf d' f = f.source := by
      unfold ownerOf
      cases kind : d'.kind <;> try rfl
      cases sender : g.kind <;> simp only [sender] at check
      case Roce r =>
        obtain ⟨q, eq, good⟩ := (RoceProof.token_refines ..).mp check
        cases eq
        simp [RoceProof.tokenOk, RoceSpec.token, kind] at good
      all_goals simp [validate.senders.timer_token, sender, kind] at check
    rw [this, source]
  · have mr' : r ∈ (HostArm.receiversOf h).swift := by simpa [HostArm.receiversOf, swift] using mr
    obtain ⟨d, md, id, kind, flow⟩ := drain_of a.vetted (List.mem_of_getElem? slot) mr'
    obtain rfl := same_one d md (id.trans token)
    have run := a.hears n (List.mem_of_getElem? here) host h slot r mr'
    unfold validate.senders.hears at run
    simp only [lift, bind_ok] at run
    split at run
    · simp at run
    obtain ⟨f, read, run⟩ := bound run
    obtain ⟨other, label, run⟩ := bound run
    split at run
    · simp at run
    rename_i alike
    obtain ⟨target, own, run⟩ := bound run
    split at run
    swap
    · simp at run
    rename_i is
    refine ⟨f, here, by simpa [slice_val] using List.mem_of_getElem? (slice_at read), ?_, ?_⟩
    · rw [flow]
      simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.FlowId.Insts.CoreCmpPartialEqFlowId, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, alike] using label
    · simp only [ownerOf, kind]
      rw [is] at own
      exact (by simpa [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] using own : f.target = n.id).symm

/-- **One host names a timer packet.** -/
theorem named_once (a : Accept.Accepted HPCC SPRAY SWIFT im last) (mem : p ∈ im.initial_packets.val) {j k : Nat} (one : TokenAt im j p.id) (two : TokenAt im k p.id) : j = k := by
  obtain ⟨_, P⟩ := passed_of a
  obtain ⟨m, f, hm, mf, idf, ownf⟩ := home_of a mem one
  obtain ⟨n, g, hn, mg, idg, owng⟩ := home_of a mem two
  obtain rfl := flow_once a mf mg (idf.trans idg.symm)
  rw [← P.nodes j m hm, ← P.nodes k n hn, ownf, owng]

end SetupProof
