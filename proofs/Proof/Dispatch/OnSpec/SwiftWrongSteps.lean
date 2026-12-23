import Proof.Dispatch.OnSpec.SwiftTicks

/-! # Wrong steps of a run with Swift that have no row

`swift_run_on_spec` says that each step of a run is a step of the specifications. That is worth something only if a wrong step has no row. Each
theorem here takes an event at which a step of Swift is due, and a result that forgets or changes a part of that step. It says that no row of
`SwiftOnSpec` accepts this result. The case analysis is over all rows (`SwiftOnSpec.rows`): the guard `Foreign` closes the shared rows. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (senderConfigOf dataHeaderOf)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {mark : Bool} {id slot : Nat} {input : RoleState Rows .host}
  {res : TransitionResult Rows .host}

/-- No row accepts the result `res` of the event `a` at this host. -/
def Refused (r : Setting HeapT M A Y) (id slot : Nat) (a : Raw) (mark : Bool) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ¬Numbered (SwiftOnSpec r) ⟨⟨id, .host, slot⟩, wire a mark, input, res⟩

/-- **A sender ignores its retransmission timer.** The timer of the Swift sender `g` is due, and the host does not change. -/
theorem due_timer_ignored (one : OneSender r.net) (now : OccursAt r.net slot input.privateState.rest) (on : a.kind = .RetransmissionTimeout)
    (paired : Paired r.image r.values.loaded a) {i : Nat} {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    (at' : input.privateState.rest.state.generators.val[i]? = some g) (flow : g.flow.val = tokenFlow r.image a) (swift : g.kind = .Swift q)
    (own : q.pacing_timer_payload = a.payload) (due : SwiftSpec.liveTimeout (swiftState g q) a.key.time_ns.val = true)
    (ignored : res.nextState = input) : Refused r id slot a mark input res := by
  rintro ⟨seq, number, row⟩
  have number : seq.val = input.privateState.cursor := number
  rcases row.rows with ⟨free, _⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨_, row | row | none'⟩ | ⟨kind, _⟩
  · cases free with
    | expires _ sender => exact sender paired ⟨g, List.mem_of_getElem? at', flow, q, swift⟩
    | ready kind | sent kind | enters kind | arrives kind | paces kind => cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · obtain ⟨_, _, _, _, _, _, tick, deadline, _, _, _, _, _, _, _, _, _, _, _, fires⟩ := row
    have moved := congrArg (·.privateState.cursor) (fires.state.symm.trans ignored)
    simp only [Alarm.timers] at moved
    cases tick <;> simp at moved <;> omega
  · obtain ⟨_, g₁, q₁, there, flow₁, swift₁, stale, _⟩ := row
    obtain rfl := now.single one _ _ _ _ there at' (UScalar.eq_of_val_eq (flow₁.trans flow.symm))
    obtain rfl := Option.some.inj (there.symm.trans at')
    cases swift₁.symm.trans swift
    exact stale ⟨due, own⟩
  · exact none' paired
  · cases on.symm.trans kind

/-- **A receiver ignores data.** The host does not change: it does not count the packet and makes no ACK. -/
theorem data_ignored (on : a.kind = .RemoteArrival) {packet : image.PacketDescriptor} {header : image.SwiftDataHeader}
    (brought : Brings r.values.content a packet) (data : packet.kind = .SwiftData header) (ignored : res.nextState = input) :
    Refused r id slot a mark input res := by
  rintro ⟨seq, _, row⟩
  rcases row.rows with ⟨free, _⟩ | ⟨_, ⟨said, row⟩ | row | row⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨kind, _⟩
  · cases free with
    | arrives _ p came foreign => rw [came.once brought, data] at foreign; exact foreign
    | ready kind | sent kind | enters kind | expires kind | paces kind => cases on.symm.trans kind
  · obtain ⟨p, h, _, _, _, _, _, _, _, _, came, spoken, _⟩ := row
    rw [came.once brought, data] at spoken; cases said <;> exact spoken
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, total, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, counted, _, follows⟩ := row
    have same := congrArg (·.state.received_packets.val) (follows.rest.symm.trans (congrArg (·.privateState.rest) ignored))
    simp only [settles] at same
    omega
  · obtain ⟨_, _, _, _, p, _, _, came, link, _⟩ := row
    rw [came.once brought, data] at link
    rcases link with ⟨_, is⟩ | ⟨_, is⟩ <;> cases is
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind

/-- The packet that the specification sends is one packet. -/
theorem Emitted.once {flow : event.FlowId} {now : U64} {d d' : image.PacketDescriptor} {e : SwiftSpec.Emission} (one : Emitted flow now d e)
    (two : Emitted flow now d' e) (id : d.id = d'.id) : d = d' := by
  obtain ⟨f, size, ecn, h, kind, header⟩ := one
  obtain ⟨f', size', ecn', h', kind', header'⟩ := two
  have headers : h = h' := by
    have eq := header.trans header'.symm
    obtain ⟨p, t, x, y⟩ := h
    obtain ⟨p', t', x', y'⟩ := h'
    simp only [dataHeaderOf, SwiftSpec.DataHeader.mk.injEq] at eq
    obtain ⟨one, two, rfl, rfl⟩ := eq
    rw [UScalar.eq_of_val_eq one, UScalar.eq_of_val_eq two]
  obtain ⟨i, f1, s1, e1, k1⟩ := d
  obtain ⟨i', f2, s2, e2, k2⟩ := d'
  simp only at f f' size size' ecn ecn' kind kind' id
  subst f f' ecn ecn' kind kind' id headers
  rw [UScalar.eq_of_val_eq (size.trans size'.symm)]

/-- The link holds the pair back, or it does not. -/
theorem Holds.once {net : image.SimulationImage} {flow : event.FlowId} {q : image.SwiftGenerator} {link : Option image.HostPfcState} {b b' : Bool}
    (one : Holds net flow q link b) (two : Holds net flow q link b') : b = b' := by
  unfold Holds at one two
  cases link with
  | none => exact one.trans two.symm
  | some l =>
    cases credit : creditOf (some l) with
    | none =>
      simp only [credit] at one two
      obtain ⟨c, run, rfl⟩ := one
      obtain ⟨c', run', rfl⟩ := two
      cases same (run.symm.trans run'); rfl
    | some credit' =>
      simp only [credit] at one two
      obtain ⟨n, rfl, one⟩ := one
      obtain ⟨n', rfl, two⟩ := two
      suffices n = n' by rw [this]
      split at one
      · rename_i more
        rw [ite_eq_left more] at two
        obtain ⟨s, size, units⟩ := one
        obtain ⟨s', size', units'⟩ := two
        obtain rfl := UScalar.eq_of_val_eq (size.trans size'.symm)
        exact same (units.symm.trans units')
      · rename_i done
        rw [ite_eq_right done] at two
        exact UScalar.eq_of_val_eq (one.trans two.symm)

/-- **The tick fixes the packets that wait**, with their headers and their times. -/
theorem SwiftTick.waits {net : image.SimulationImage} {token seq seq' : Nat} {res' : TransitionResult Rows .host} (one : OneSender net)
    (now : OccursAt net slot input.privateState.rest) (first : SwiftTick net token a mark seq input res)
    (second : SwiftTick net token a mark seq' input res') : res.nextState.privateState.waiting = res'.nextState.privateState.waiting := by
  obtain ⟨_, g, _, q, _, _, s, count, _, _, data, _, _, _, at₁, flow₁, kind₁, _, _, link₁, spec₁, _, _, sent₁, nodes₁, issued₁, _, _, _, rfl, follows₁⟩ := first
  obtain ⟨_, g', _, q', _, _, s', count', _, _, data', _, _, _, at₂, flow₂, kind₂, _, _, link₂, spec₂, _, _, sent₂, nodes₂, issued₂, _, _, _, rfl, follows₂⟩ := second
  obtain rfl := now.single one _ _ _ _ at₁ at₂ (UScalar.eq_of_val_eq (flow₁.trans flow₂.symm)) |> fun place => by
    rw [place] at at₁; exact Option.some.inj (at₁.symm.trans at₂)
  cases kind₁.symm.trans kind₂
  obtain rfl := link₁.once link₂
  obtain rfl : s = s' := Except.ok.inj (spec₁.symm.trans spec₂)
  obtain rfl : count = count' := UScalar.eq_of_val_eq (nodes₁.trans nodes₂.symm)
  have packets : data = data' := by
    cases emitted : s.emitted with
    | none => rw [emitted] at sent₁ sent₂; cases sent₁; cases sent₂; rfl
    | some e =>
      rw [emitted] at sent₁ sent₂
      cases sent₁ with | some sent₁ =>
      cases sent₂ with | some sent₂ =>
      exact congrArg some (sent₁.once sent₂ (Option.some.inj (same (issued₁.1.symm.trans issued₂.1))))
  rw [follows₁.waiting, follows₂.waiting, packets]
  rfl

/-- The step `res` with other packets, headers or times in the queue. -/
def reheaded (res : TransitionResult Rows .host) (waiting : List Seen) : TransitionResult Rows .host :=
  { res with nextState := { res.nextState with privateState := { res.nextState.privateState with waiting := waiting } } }

/-- **A tick that queues another packet**: the packets that wait after the tick of a Swift sender differ in any part, also in one header. -/
theorem tick_with_another_packet (one : OneSender r.net) (sided : OneSided r.net) (now : OccursAt r.net slot input.privateState.rest)
    (on : a.kind = .PacingTimer) (ticks : HostArm.Ticks r.image a) {seq : Nat} (right : SwiftTick r.net (tokenFlow r.image a) a mark seq input res)
    {waiting : List Seen} (other : waiting ≠ res.nextState.privateState.waiting) : Refused r id slot a mark input (reheaded res waiting) := by
  rintro ⟨seq', _, row⟩
  have sender : SwiftSender input.privateState.rest (tokenFlow r.image a) := by
    obtain ⟨_, g, _, q, _, _, _, _, _, _, _, _, _, _, at', flow, kind, _⟩ := _root_.id right
    exact ⟨g, List.mem_of_getElem? at', flow, q, kind⟩
  exact other (SwiftTick.waits one now (row.ticked sided now on ticks sender) right)

/-- **Data that leaves without its departure time.** A packet may leave, and the packet that goes into service is Swift data without the time `T1`. -/
theorem data_unstamped (on : a.kind = .TxReady) {i : Nat}
    (may : serves r.HPCC input.privateState.rest.net input.privateState.rest.state.pfc input.privateState.waiting = some i) {time : Option Nat}
    {packet : image.PacketDescriptor} {header : image.SwiftDataHeader} (serving : res.nextState.privateState.serving = [some (time, packet)])
    (data : packet.kind = .SwiftData header) (unstamped : header.departed = false) (early : a.key.time_ns.val ≤ SwiftSpec.maxSwiftTimeNs) :
    Refused r id slot a mark input res := by
  rintro ⟨seq, _, row⟩
  have wrong : ¬Timestamped a input res := by
    rintro ⟨_, _, d, d', _, _, serving', _, _, _, _, stampedData, answers, others⟩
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
      · have eq := others (fun h is => isData ⟨h, is⟩) fun said h is => isAnswer ⟨said, h, is⟩
        exact isData ⟨header, by rw [← eq]; exact data⟩
  rcases row.rows with ⟨free, _⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨_, row | row⟩
  · cases free with
    | ready _ none' => cases may.symm.trans none'
    | arrives kind | sent kind | enters kind | expires kind | paces kind => cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · exact wrong row.2
  · exact wrong row.2

/-- **An ACK that the sender only counts.** The specification moves the sender `g`, and the host has the old Swift state of the sender after the step. -/
theorem ack_only_counted (one : OneSender r.net) (now : OccursAt r.net slot input.privateState.rest) (on : a.kind = .RemoteArrival)
    {packet : image.PacketDescriptor} {header : image.SwiftAckHeader} (brought : Brings r.values.content a packet) (ack : packet.kind = .SwiftAck header)
    {i : Nat} {g g' : image.FlowGeneratorState} {q : image.SwiftGenerator} (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (flow : g.flow = packet.flow) (swift : g.kind = .Swift q) {right : SwiftSpec.FeedbackStepResult}
    (spec : SwiftSpec.onFeedback (senderConfigOf q) (swiftState g q) r.net.stop_time_ns.val a.key.time_ns.val
      (SwiftProof.feedbackHeaderOf .Ack header) = .ok right) (moves : right.state ≠ swiftState g q)
    (after : res.nextState.privateState.rest.state.generators.val[i]? = some g') (kept : g'.kind = .Swift q ∧ swiftState g' q = swiftState g q) :
    Refused r id slot a mark input res := by
  rintro ⟨seq, _, row⟩
  rcases row.rows with ⟨free, _⟩ | ⟨_, ⟨said, row⟩ | row | row⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨kind, _⟩
  · cases free with
    | arrives _ p came foreign => rw [came.once brought, ack] at foreign; exact foreign
    | ready kind | sent kind | enters kind | expires kind | paces kind => cases on.symm.trans kind
  · obtain ⟨p, h, position, g₁, g₂, q₁, q₂, s, _, _, came, spoken, there, flow₁, swift₁, _, spec', became, _, _, _, follows⟩ := row
    cases came.once brought
    rw [ack] at spoken
    cases said with
    | Nack | ResourceNack => exact spoken
    | Ack =>
    obtain rfl : header = h := spoken
    obtain rfl := now.single one _ _ _ _ there at' (flow₁.trans flow.symm)
    obtain rfl := Option.some.inj (there.symm.trans at')
    cases swift₁.symm.trans swift
    obtain rfl : right = s := Except.ok.inj (spec.symm.trans spec')
    have here : g₂ = g' := by
      rw [follows.rest] at after
      have set : (input.privateState.rest.state.generators.set position g₂).val[position.val]? = some g' := after
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1] at set
      exact Option.some.inj set
    subst here
    cases became.kind.symm.trans kept.1
    exact moves (became.2.2.1.symm.trans kept.2)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row
    rw [came.once brought, ack] at is; cases is
  · obtain ⟨_, _, _, _, p, _, _, came, link, _⟩ := row
    rw [came.once brought, ack] at link
    rcases link with ⟨_, is⟩ | ⟨_, is⟩ <;> cases is
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind

private theorem scheduled_unparked {c : SwiftSpec.SenderConfig} {s s' : SwiftSpec.SenderState} {stop now : Nat} {tick : Option Nat}
    (open' : s.pauseParked = false) (run : SwiftSpec.maybeSchedulePace c s now stop = .ok (s', tick)) : s'.pauseParked = false := by
  unfold SwiftSpec.maybeSchedulePace at run
  split at run
  · cases run; exact open'
  split at run
  · cases run; rfl
  split at run
  · cases run; exact open'
  cases target : SwiftSpec.firstPermittedSend s now with
  | error _ => rw [target] at run; cases run
  | ok t =>
    rw [target] at run
    change (if t > stop then _ else _) = _ at run
    split at run <;> (cases run; exact open')

/-- A pair that starts again is no longer parked. -/
theorem resumed_unparked {c : SwiftSpec.SenderConfig} {s s' : SwiftSpec.SenderState} {stop now : Nat} {tick : Option Nat}
    (run : SwiftSpec.onResume c s stop now = .ok (s', tick)) : s'.pauseParked = false := by
  unfold SwiftSpec.onResume at run
  split at run
  · cases run
  split at run
  · cases run
  exact scheduled_unparked rfl run

/-- **A pair that is parked after the restarts was parked before them, and it may not start again** if it had its turn. -/
theorem Resumes.parked {passes : event.FlowId → image.SwiftGenerator → Prop} {now stop : U64} {places : List Nat} {l l' : List image.FlowGeneratorState}
    {ticks : List (event.PayloadId × U64)} (all : Resumes passes now stop places l l' ticks) {i : Nat} {g : image.FlowGeneratorState}
    {q : image.SwiftGenerator} (after : l'[i]? = some g) (swift : g.kind = .Swift q) (parked : q.pause_parked = true) :
    l[i]? = some g ∧ (i ∈ places → ¬passes g.flow q) := by
  induction all with
  | done => exact ⟨after, fun mem => absurd mem List.not_mem_nil⟩
  | @stays j _ _ _ _ g₁ here waits _ ih =>
    obtain ⟨before, no⟩ := ih after
    refine ⟨before, fun mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · cases Option.some.inj (here.symm.trans before); exact waits q swift parked
    · exact no mem
  | @resumes j _ l₁ _ _ g₁ g₂ q₁ q₂ _ _ here kind _ may spec became _ _ ih =>
    obtain ⟨before, no⟩ := ih after
    by_cases eq : j = i
    · subst eq
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at before
      cases Option.some.inj before
      cases became.kind.symm.trans swift
      have := resumed_unparked spec
      rw [← became.2.2.1] at this
      exact absurd (parked.symm.trans this) (by simp)
    · rw [List.getElem?_set_ne eq] at before
      refine ⟨before, fun mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd rfl eq
      · exact no mem

/-- **The end of a pause that leaves a sender parked.** A pause frame opens the class of the parked Swift sender `g`, and `g` is still parked after
    the step. -/
theorem parked_after_the_pause (on : a.kind = .RemoteArrival) {packet : image.PacketDescriptor} {header : image.PfcHeader}
    (brought : Brings r.values.content a packet) (pause : packet.kind = .Pfc header)
    (closed : shut input.privateState.rest.state.pfc header.priority.val = true)
    (opens : shut res.nextState.privateState.rest.state.pfc header.priority.val = false)
    {i : Nat} {g : image.FlowGeneratorState} {q : image.SwiftGenerator} (class' : scalar.image_flow_priority r.net g.flow = ok (.Ok header.priority))
    (after : res.nextState.privateState.rest.state.generators.val[i]? = some g) (swift : g.kind = .Swift q) (parked : q.pause_parked = true) :
    Refused r id slot a mark input res := by
  rintro ⟨seq, _, row⟩
  rcases row.rows with ⟨free, _⟩ | ⟨_, ⟨said, row⟩ | row | row⟩ | ⟨kind, _⟩ | ⟨kind, _⟩ | ⟨kind, _⟩
  · cases free with
    | arrives _ p came foreign => rw [came.once brought, pause] at foreign; exact foreign
    | ready kind | sent kind | enters kind | expires kind | paces kind => cases on.symm.trans kind
  · obtain ⟨p, h, _, _, _, _, _, _, _, _, came, spoken, _⟩ := row
    rw [came.once brought, pause] at spoken; cases said <;> exact spoken
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, came, is, _⟩ := row
    rw [came.once brought, pause] at is; cases is
  · obtain ⟨first, _, _, _, p, gens, ticks, came, _, _, turns, follows⟩ := row
    cases came.once brought
    rw [follows.rest] at opens after
    have opens : shut first.rest.state.pfc header.priority.val = false := opens
    rw [pause] at turns
    simp only [wakened, closed, opens, Bool.not_false, Bool.and_self, ite_true] at turns
    obtain ⟨before, no⟩ := turns.parked after swift parked
    refine no ?_ class'
    simp only [swiftPlaces, List.mem_filter, List.mem_range]
    exact ⟨(List.getElem?_eq_some_iff.mp before).1, by rw [before]; simp [swift]⟩
  · cases on.symm.trans kind
  · cases on.symm.trans kind
  · cases on.symm.trans kind

end DispatchProof.OnSpec
