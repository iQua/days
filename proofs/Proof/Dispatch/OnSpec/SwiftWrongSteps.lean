import Proof.Dispatch.OnSpec.SwiftTicks

/-! # Wrong steps of a run with Swift that have no row

`swift_run_on_spec` says that each step of a run is a step of the specifications. That is worth something only if a wrong step has no row. Each
theorem here takes an event at which a step of Swift is due, and a result that forgets or changes a part of that step. It says that no row of
`SwiftOnSpec` accepts this result. The case analysis is over all rows (`SwiftOnSpec.rows`): the guard `Foreign` closes the shared rows, or
[WrongSteps.lean](WrongSteps.lean) says the same of them. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (senderConfigOf senderOf dataHeaderOf)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {mark : Bool} {id slot : Nat} {input : RoleState Rows .host}
  {res : TransitionResult Rows .host}

/-- No row accepts the result `res` of the event `a` at this host. -/
def Refused (r : Setting HeapT M A Y) (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ¬Numbered (SwiftOnSpec r) ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

private theorem falcon_foreign {p : image.PacketDescriptor} {k : HostArm.Kept}
    (on : a.kind = .RemoteArrival) (came : Brings r.values.content a p) (tag : falconPacket p.kind = false) :
    ¬FalconOnly r k a := by
  rintro (⟨_, q, from', kind⟩ | ⟨kind, _⟩ | ⟨kind, _⟩)
  · rw [from'.once came, tag] at kind; cases kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind

/-- **A sender ignores its retransmission timer.** The timer of the Swift sender `g` is due, and the host does not change. -/
theorem due_timer_ignored (on : a.kind = .RetransmissionTimeout) (paired : Paired r.image r.values.loaded a) {g : image.FlowGeneratorState}
    {q : image.SwiftGenerator} (flow : g.flow.val = tokenFlow r.image a)
    (sole : ∀ g' ∈ input.privateState.rest.state.generators.val, g'.flow = g.flow → g' = g) (swift : g.kind = .Swift q)
    (own : q.pacing_timer_payload = a.payload) (due : SwiftSpec.liveTimeout (senderOf g q) a.key.time_ns.val = true)
    (ignored : res.nextState = input) : Refused r id slot a mark input res := by
  rintro ⟨seq, number, row⟩
  rcases row.rows (by simp [FalconOnly, on, paired]) with ⟨_, row⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨_, unpaired⟩
  · exact due_timeout_not_ignored on (pair_timed paired) flow sole (.swift swift due own) ignored ⟨seq, number, row⟩
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · exact unpaired paired

/-- **A receiver ignores data.** The host does not change: it does not count the packet and makes no ACK. -/
theorem data_ignored (on : a.kind = .RemoteArrival) {packet : image.PacketDescriptor} {header : image.SwiftDataHeader}
    (brought : Brings r.values.content a packet) (data : packet.kind = .SwiftData header) (ignored : res.nextState = input) :
    Refused r id slot a mark input res := by
  rintro ⟨seq, _, row⟩
  rcases row.rows (falcon_foreign on brought (by rw [data]; rfl)) with ⟨free, _⟩ | ⟨kind, _⟩ | ⟨_, row⟩ | ⟨kind, _⟩ | ⟨kind, _⟩
  · obtain ⟨p, came, foreign⟩ := free.data on
    rw [came.once brought, data] at foreign; exact foreign
  · cases on.symm.trans kind
  · rcases row with row | row
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, total, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, counted, _, follows⟩ := row
      have same := congrArg (·.state.received_packets.val) (follows.rest.symm.trans (congrArg (·.privateState.rest) ignored))
      simp only [settles] at same
      omega
    · obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, came, _, _, does, _⟩, _⟩ := row
      have told := does.replying
      rw [came.once brought, data] at told; exact told
  · cases on.symm.trans kind
  · cases on.symm.trans kind

/-- What the stamp keeps of a Swift data packet. -/
private theorem Stamps.keeps {now : U64} {d d' : image.PacketDescriptor} (stamps : Stamps now d d') {header : image.SwiftDataHeader}
    (data : d'.kind = .SwiftData header) : ∃ h, d.kind = .SwiftData h ∧ d'.flow = d.flow ∧ d'.size_bytes = d.size_bytes ∧
      header.psn = h.psn ∧ header.retransmission = h.retransmission := by
  obtain ⟨_, flow, size, _, stampedData, answers, falcon, others⟩ := stamps
  by_cases isData : ∃ h, d.kind = .SwiftData h
  · obtain ⟨h, is⟩ := isData
    obtain ⟨h', is', spec⟩ := stampedData h is
    cases data.symm.trans is'
    have psn := congrArg SwiftSpec.DataHeader.psn spec
    have again := congrArg SwiftSpec.DataHeader.retransmission spec
    have kept : ∀ {x : Except SwiftSpec.Refusal SwiftSpec.DataHeader}, x = SwiftSpec.stampDataDeparture (dataHeaderOf h) now.val →
        (stampedBy (dataHeaderOf h) x).psn = (dataHeaderOf h).psn ∧ (stampedBy (dataHeaderOf h) x).retransmission = (dataHeaderOf h).retransmission := by
      rintro _ rfl
      unfold SwiftSpec.stampDataDeparture
      split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    obtain ⟨one, two⟩ := kept rfl
    exact ⟨h, is, flow, size, UScalar.eq_of_val_eq (psn.trans one), again.trans two⟩
  · by_cases isAnswer : ∃ said h, Into.SwiftSays d.kind said h
    · obtain ⟨said, h, is⟩ := isAnswer
      obtain ⟨_, is', _⟩ := answers said h is
      rw [data] at is'; cases said <;> exact is'.elim
    · by_cases isFalcon : ∃ said h, Into.FalconSays d.kind said h
      · obtain ⟨said, h, is⟩ := isFalcon
        rw [falcon said h is] at data
        cases k : d.kind <;> rw [k] at is data <;> cases said <;> first
          | exact is.elim
          | simp only [departedAt] at data; split at data <;> cases data
      · exact absurd ⟨header, (others (fun h is => isData ⟨h, is⟩) (fun said h is => isAnswer ⟨said, h, is⟩)
          (fun said h is => isFalcon ⟨said, h, is⟩)) ▸ data⟩ isData

/-- **A turn that sends another packet.** The card takes the Swift sender `g`, and a packet goes into service that is not the next one of the
    specification (`SwiftSpec.send`): it has another flow, size or sequence number, or another mark for a packet that is sent again. -/
theorem turn_with_another_packet (on : a.kind = .TxReady) {i : Nat}
    (taken : takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting = some (.sender i))
    {g : image.FlowGeneratorState} {q : image.SwiftGenerator} (at' : input.privateState.rest.state.generators.val[i]? = some g) (swift : g.kind = .Swift q)
    {s : SwiftSpec.SenderState} {e : SwiftSpec.Emission} {timer : Option Nat}
    (spec : SwiftSpec.send (senderConfigOf q) (senderOf g q) a.key.time_ns.val = .ok (s, e, timer)) {time : Option Nat} {packet : image.PacketDescriptor}
    (serving : res.nextState.privateState.serving = [some (time, packet)])
    (other : ∀ header, packet.kind = .SwiftData header →
      ¬(packet.flow = g.flow ∧ packet.size_bytes.val = e.bytes ∧ header.psn.val = e.psn ∧ header.retransmission = e.retransmission)) :
    Refused r id slot a mark input res := by
  rintro ⟨seq, _, row⟩
  rcases row.rows (by simp [FalconOnly, on]) with ⟨free, _⟩ | ⟨_, row | row | row⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨kind, _⟩
  · exact free.wakes on
  · obtain ⟨write, stamping, place, class', link, g', count, token, o, port, hop, target, turn, _⟩ := row
    have same' := turn.taken.symm.trans taken
    simp only [Option.some.injEq, CardSpec.Choice.sender.injEq] at same'
    obtain rfl : g' = g := Option.some.inj ((same' ▸ turn.sender).symm.trans at')
    rw [turn.state.2] at serving
    simp only [List.cons.injEq, Option.some.injEq, Prod.mk.injEq, and_true] at serving
    obtain ⟨_, rfl⟩ := serving
    have built := turn.frame
    cases built with
    | goBackN kind | selective kind | nscc kind | hpcc kind | falcon kind => cases swift.symm.trans kind
    | @swift _ _ _ made kind _ step =>
      cases swift.symm.trans kind
      have sent := step.step
      unfold SwiftSpec.onFrame at sent
      rw [show (asking input.privateState.rest.net count a.target a g'.flow class' false).parent.key.time_ns.val = a.key.time_ns.val from rfl, spec] at sent
      have emitted : e = SwiftProof.emissionOf made := congrArg (·.2.1) (Except.ok.inj sent)
      have data : o.packet = _ := step.data
      obtain ⟨_, flow, size, _, stampedData, _⟩ := stamping a.key.time_ns o.packet
      obtain ⟨h', is', spec'⟩ := stampedData _ (congrArg (·.kind) data)
      obtain ⟨h, is, _, _, psn, again⟩ := Stamps.keeps (stamping a.key.time_ns o.packet) is'
      cases (congrArg (·.kind) data).symm.trans is
      refine other h' is' ⟨flow.trans (congrArg (·.flow) data), ?_, ?_, ?_⟩
      · rw [size, emitted]; exact congrArg (·.size_bytes.val) data
      · rw [psn, emitted]; rfl
      · rw [again, emitted]; rfl
  · obtain ⟨_, _, _, _, _, _, queue, _⟩ := row
    cases queue.symm.trans taken
  · cases row with
    | wake _ none' => cases none'.symm.trans taken
    | sent kind | stale kind | delivered kind | preloaded kind => cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind

/-- **Data that leaves without its departure time.** The card takes somebody, and the packet that goes into service is Swift data without the time `T1`. -/
theorem data_unstamped (on : a.kind = .TxReady)
    (may : takes input.privateState.rest.net input.privateState.rest.state input.privateState.waiting ≠ none) {time : Option Nat}
    {packet : image.PacketDescriptor} {header : image.SwiftDataHeader} (serving : res.nextState.privateState.serving = [some (time, packet)])
    (data : packet.kind = .SwiftData header) (unstamped : header.departed = false) (early : a.key.time_ns.val ≤ SwiftSpec.maxSwiftTimeNs) :
    Refused r id slot a mark input res := by
  rintro ⟨seq, _, row⟩
  have wrong : ¬Timestamped a res := by
    rintro ⟨_, d, d', serving', _, _, _, _, stampedData, answers, falcon, others⟩
    obtain rfl : packet = d' := by
      have := serving.symm.trans serving'
      simp only [List.cons.injEq, Option.some.injEq, Prod.mk.injEq, and_true] at this
      exact this.2
    by_cases isData : ∃ h, d.kind = .SwiftData h
    · obtain ⟨h, is⟩ := isData
      obtain ⟨h', is', spec⟩ := stampedData h is
      cases data.symm.trans is'
      have out : (dataHeaderOf header).departed = false := unstamped
      rw [spec] at out
      unfold SwiftSpec.stampDataDeparture at out
      split at out
      · rename_i gone; simp only [stampedBy] at out; rw [out] at gone; cases gone
      · rw [ite_eq_right (Nat.not_lt.mpr early)] at out; cases out
    · by_cases isAnswer : ∃ said h, Into.SwiftSays d.kind said h
      · obtain ⟨said, h, is⟩ := isAnswer
        obtain ⟨_, is', _⟩ := answers said h is
        rw [data] at is'; cases said <;> exact is'
      · by_cases isFalcon : ∃ said h, Into.FalconSays d.kind said h
        · obtain ⟨said, h, is⟩ := isFalcon
          rw [falcon said h is] at data
          cases k : d.kind <;> rw [k] at is data <;> cases said <;> first
            | exact is.elim
            | simp only [departedAt] at data; split at data <;> cases data
        · have eq := others (fun h is => isData ⟨h, is⟩) (fun said h is => isAnswer ⟨said, h, is⟩)
            (fun said h is => isFalcon ⟨said, h, is⟩)
          exact isData ⟨header, by rw [← eq]; exact data⟩
  rcases row.rows (by simp [FalconOnly, on]) with ⟨free, _⟩ | ⟨_, row | row | row⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨kind, _⟩
  · exact free.wakes on
  · exact wrong row.timestamped
  · exact wrong row.timestamped
  · cases row with
    | wake _ none' => exact may none'
    | sent kind | stale kind | delivered kind | preloaded kind => cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind

/-- **An ACK that the sender only counts.** The specification moves the sender `g`, and the host has the old Swift state of the sender after the step. -/
theorem ack_only_counted (on : a.kind = .RemoteArrival) {packet : image.PacketDescriptor} {header : image.SwiftAckHeader}
    (brought : Brings r.values.content a packet) (ack : packet.kind = .SwiftAck header) {i : Nat} {g g' : image.FlowGeneratorState}
    {q : image.SwiftGenerator} (at' : input.privateState.rest.state.generators.val[i]? = some g) (swift : g.kind = .Swift q)
    (sole : ∀ (j : Nat) h, input.privateState.rest.state.generators.val[j]? = some h → h.flow = packet.flow → j = i)
    {right : SwiftSpec.FeedbackStepResult} (spec : SwiftSpec.onFeedback (senderConfigOf q) (senderOf g q) r.net.stop_time_ns.val a.key.time_ns.val
      (SwiftProof.feedbackHeaderOf .Ack header) = .ok right) (moves : right.state ≠ senderOf g q)
    (after : res.nextState.privateState.rest.state.generators.val[i]? = some g') (kept : g'.kind = .Swift q ∧ senderOf g' q = senderOf g q) :
    Refused r id slot a mark input res := by
  rintro ⟨seq, _, row⟩
  rcases row.rows (falcon_foreign on brought (by rw [ack]; rfl)) with ⟨free, _⟩ | ⟨kind, _⟩ | ⟨_, row | row⟩ | ⟨kind, _⟩ | ⟨kind, _⟩
  · obtain ⟨p, came, foreign⟩ := free.data on
    rw [came.once brought, ack] at foreign; exact foreign
  · cases on.symm.trans kind
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row
    rw [came.once brought, ack] at is; cases is
  · obtain ⟨plan, timer, ⟨p, place, g₁, o, _, _, _, first, came, there, flow, does, _, _, rfl, _, rfl, _, ends⟩, follows⟩ := row
    cases came.once brought
    obtain rfl := sole _ _ there flow
    obtain rfl := Option.some.inj (there.symm.trans at')
    cases does with
    | goBackN _ kind | ack _ _ kind | nack _ _ kind | nscc _ _ kind | hpcc _ _ _ _ kind => cases swift.symm.trans kind
    | swift word kind step _ _ _ _ _ _ ended =>
      cases swift.symm.trans kind
      rcases ends with ⟨_, rfl⟩ | ⟨some', _⟩
      swap
      · exact some' ended
      rw [follows.rest] at after
      have here : (input.privateState.rest.state.generators.set place o.generator).val[place.val]? = some g' := after
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1] at here
      cases Option.some.inj here
      rw [ack] at word
      have : _ = _ := kept.1.symm.trans (congrArg (·.kind) step.moved.generator)
      cases this
      obtain ⟨_, state⟩ := step.state
      unfold Into.SwiftSays at word
      split at word
      · rename_i is
        cases is; cases word
        rw [spec] at state
        exact moves ((congrArg (·.state) (Except.ok.inj state)).trans kept.2)
      · rename_i is; cases is
      · rename_i is; cases is
      · exact word
  · cases on.symm.trans kind
  · cases on.symm.trans kind

end DispatchProof.OnSpec
