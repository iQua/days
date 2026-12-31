import Proof.Round.Setup.Ack
import Proof.Accept.SenderKinds

/-! # The timer packets of an accepted image

Pacing tokens are named at their source, and so are the tokens of departure
events. A Swift drain timer or a Falcon ACK timer belongs to its receiver. The
three loader scans agree on the unique host for every token of the image. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Start (bound same slice_at slice_val isTcpData tokenOf)
open DispatchProof.HostArm (kindOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : image.SimulationImage} {last : DispatchProof.Accept.Notes} {p : Packet}

/-- The LP where the timer packet `p` of flow `f` fires: the target for receiver timers and the source for pacing. -/
def ownerOf (p : Packet) (f : image.FlowDescriptor) : event.NodeId := match p.kind with
  | .SwiftDrainTimer | .FalconAckTimer => f.target
  | _ => f.source

theorem timer_kind : isTimer p = true ↔ kindOf p.kind = .rocePacingTimer := by
  unfold isTimer
  cases p.kind <;> simp [kindOf]

/-- The number of a flow is its place. -/
theorem flows_dense (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) (i : Nat) (w : image.FlowDescriptor) (at' : im.flows.val[i]? = some w) : w.id.val = i := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at'
  simpa [slice_val, eq] using flow_ids_dense a.flowIds i (by simpa [slice_val] using inside)

/-- Two flows with one number are one flow. -/
theorem flow_once (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) {f g : image.FlowDescriptor} (one : f ∈ im.flows.val) (two : g ∈ im.flows.val) (eq : f.id = g.id) : f = g := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem one
  obtain ⟨j, hj⟩ := List.getElem?_of_mem two
  have : i = j := by rw [← flows_dense a i f hi, ← flows_dense a j g hj, eq]
  subst this
  exact Option.some.inj (hi.symm.trans hj)

/-- Each host state of the image belongs to an LP. -/
theorem host_node (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) {i : Nat} {h : image.HostState} (at' : im.host_states.val[i]? = some h) :
    ∃ n ∈ im.nodes.val, n.kind = .Host ∧ n.state_slot.val = i := by
  obtain ⟨_, P⟩ := a.passed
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

/-- The target descriptor index used by the loader. -/
theorem target_slot (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) {f : image.FlowDescriptor}
    (mf : f ∈ im.flows.val) :
    (UScalar.cast .Usize f.target).val = f.target.val ∧
      ∃ n, im.nodes.val[f.target.val]? = some n ∧ n.id = f.target ∧ n.kind = .Host := by
  obtain ⟨n, mn, eq, role⟩ := Accept.target_host a.flows.routed mf
  obtain ⟨i, at'⟩ := List.getElem?_of_mem mn
  have pos : f.target.val = i := by rw [← eq]; exact a.dense _ _ at'
  refine ⟨?_, n, by rw [pos]; exact at', eq, role⟩
  rw [UScalar.cast_val_eq, pos]
  apply Nat.mod_eq_of_lt
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have size := im.nodes.len.hBounds
  simpa using lt.trans (show im.nodes.val.length < 2 ^ UScalarTy.Usize.numBits by simpa using size)

/-- **Each timer packet of the image is named by a host.** -/
theorem named (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) (mem : p ∈ im.initial_packets.val) (is : isTimer p = true) : ∃ k, TokenAt im k p.id := by
  obtain ⟨f, flow, owns⟩ := a.packets.timer p mem (timer_kind.mp is)
  have mf : f ∈ im.flows.val := by simpa [slice_val] using (Wiring.flow_known flow).1
  have host : ∀ h ∈ im.host_states.val, hostTokens h p.id → ∃ k, TokenAt im k p.id := by
    intro h mh names
    obtain ⟨i, at'⟩ := List.getElem?_of_mem mh
    obtain ⟨n, mn, kind, slot⟩ := host_node a at'
    obtain ⟨k, here⟩ := List.getElem?_of_mem mn
    exact ⟨k, .inl ⟨n, h, here, kind, slot ▸ at', names⟩⟩
  have sender : ∀ {k : image.FlowGeneratorKind}, (Accept.senderOf im f.id).map (·.1.kind) = some k → (∀ g : image.FlowGeneratorState, g.kind = k → tokenOf g = some p.id) → ∃ k, TokenAt im k p.id := by
    intro k found token
    obtain ⟨g, look, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨h, mh, _, mg, rfl, _⟩ := Accept.sender_found look
    exact host h mh (.inl ⟨_, mg, token _ rfl⟩)
  by_cases departs : p.kind = .TcpPacingTimer
  · obtain ⟨row, read, token⟩ := Accept.ownToken_bbr departs owns
    obtain ⟨h, mh, rows, table, scored, on, _⟩ := Accept.bbr_sender_spec read
    obtain ⟨_, mode, rfl⟩ := HostArm.scores_table.mp scored
    obtain ⟨i, here⟩ := List.getElem?_of_mem mf
    exact ⟨_, .inr (.inr ⟨scans_departures mh mode (fun no => nomatch no.symm.trans on), i, f, here, rfl, departure_read.mpr ⟨row, read, token⟩⟩)⟩
  unfold Accept.ownToken at owns
  unfold isTimer at is
  cases kind : p.kind <;> rw [kind] at is departs <;> first | (cases is; done) | (exact absurd rfl departs) | simp only [kind] at owns
  case FalconAckTimer =>
    obtain ⟨r, found, eq⟩ := Option.any_eq_true _ _ |>.mp owns
    obtain ⟨d, s, at', slot, read⟩ := Accept.FalconEnds.read found
    obtain ⟨i, here⟩ := List.getElem?_of_mem mf
    obtain ⟨index, n, there, _, host⟩ := target_slot a mf
    have same := Option.some.inj (there.symm.trans at')
    subst d
    exact ⟨_, .inr (.inl ⟨scans_acks (List.mem_of_getElem? slot) read, i, f, here, rfl,
      ack_read.mpr ⟨n, by rw [index]; exact there, host, s, slot, r, read, of_decide_eq_true eq⟩⟩)⟩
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

/-- **The source of a flow with BBR** names the packet of its departure events. -/
theorem departs_at (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) {i k : Nat} {q : PacketId} (at' : DepartAt im i k q) :
    ∃ n f d, im.nodes.val[k]? = some n ∧ n.kind = .Host ∧ f ∈ im.flows.val ∧ d ∈ im.initial_packets.val ∧ d.id = q ∧ d.flow = f.id ∧
      d.kind = .TcpPacingTimer ∧ n.id = f.source := by
  obtain ⟨_, P⟩ := a.passed
  obtain ⟨f, pos, rfl, called⟩ := at'
  have mf := List.mem_of_getElem? pos
  obtain ⟨row, read, token⟩ := departure_read.mp called
  obtain ⟨s, ms, g, mg, own, _, _, _, _, checked⟩ := a.bbrs.owner P.exact.1 read
  obtain ⟨d, md, id, run⟩ := checked.token
  obtain ⟨flow, kind, _⟩ := Accept.token_spec run
  obtain ⟨j, seat⟩ := List.getElem?_of_mem ms
  obtain ⟨n, mn, host, slot⟩ := host_node a seat
  obtain ⟨m, at''⟩ := List.getElem?_of_mem mg
  obtain ⟨f', source, label, place, _⟩ := Senders.placed_at P.sends mn host (slot ▸ seat) at''
  obtain rfl := flow_once a (List.mem_of_getElem? place) mf (label.trans own)
  obtain ⟨k, here⟩ := List.getElem?_of_mem mn
  have index : (UScalar.cast .Usize f'.source).val = k := by
    rw [UScalar.cast_val_eq, source, a.dense _ _ here]
    apply Nat.mod_eq_of_lt
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have size := im.nodes.len.hBounds
    simpa using lt.trans (show im.nodes.val.length < 2 ^ UScalarTy.Usize.numBits by simpa using size)
  exact ⟨n, f', d, by rw [index]; exact here, host, mf, md, id.trans token, flow.trans own, kind, source.symm⟩

/-- **The host that names a timer packet** is the one where the packet fires. -/
theorem home_of (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) (mem : p ∈ im.initial_packets.val) {k : Nat} (at' : TokenAt im k p.id) :
    ∃ n f, im.nodes.val[k]? = some n ∧ f ∈ im.flows.val ∧ f.id = p.flow ∧ n.id = ownerOf p f := by
  obtain ⟨_, P⟩ := a.passed
  have same_one : ∀ d ∈ im.initial_packets.val, d.id = p.id → d = p := fun d md id => List.inj_on_of_nodup_map P.packets md mem (congrArg UScalar.val id)
  rcases at' with ordinary | ⟨_, i, f, pos, rfl, called⟩ | ⟨_, i, f, pos, rfl, called⟩
  case inr.inr =>
    obtain ⟨n, f, d, here, _, mf, md, id, flow, kind, source⟩ := departs_at a ⟨f, pos, rfl, called⟩
    obtain rfl := same_one d md id
    exact ⟨n, f, here, mf, flow.symm, by rw [ownerOf, kind]; exact source⟩
  case inr.inl =>
    have mf := List.mem_of_getElem? pos
    obtain ⟨n, here, _, s, slot, r, found, key⟩ := ack_read.mp called
    obtain ⟨index, m, there, target, _⟩ := target_slot a mf
    rw [index] at here ⊢
    have same := Option.some.inj (here.symm.trans there)
    subst m
    obtain ⟨d, md, id, kind, flow⟩ := a.falcons.ack_packet a.lone (List.mem_of_getElem? slot)
      (OnSpec.Falcon.receiver_mem found)
    have same := same_one d md (id.trans key)
    subst d
    exact ⟨n, f, here, mf, flow.symm, by rw [ownerOf, kind]; exact target⟩
  obtain ⟨n, h, here, host, slot, names⟩ := ordinary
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
      all_goals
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
    obtain ⟨i, at''⟩ := List.getElem?_of_mem mr'
    obtain ⟨f, read, label, target, _⟩ := Accept.hears_target (a.hears n (List.mem_of_getElem? here) host h slot _
      (.tail _ (.tail _ (.head _))) i (r.flow, r.ack_size_bytes) (by rw [List.getElem?_map, at'']; rfl)).1
    exact ⟨f, here, by simpa [slice_val] using List.mem_of_getElem? read, label.trans flow.symm, by simp only [ownerOf, kind]; exact target.symm⟩

/-- **One host names a timer packet.** -/
theorem named_once (a : Accept.Accepted HPCC SPRAY SWIFT TRIM im last) (mem : p ∈ im.initial_packets.val) {j k : Nat} (one : TokenAt im j p.id) (two : TokenAt im k p.id) : j = k := by
  obtain ⟨_, P⟩ := a.passed
  obtain ⟨m, f, hm, mf, idf, ownf⟩ := home_of a mem one
  obtain ⟨n, g, hn, mg, idg, owng⟩ := home_of a mem two
  obtain rfl := flow_once a mf mg (idf.trans idg.symm)
  rw [← P.nodes j m hm, ← P.nodes k n hn, ownf, owng]

end SetupProof
