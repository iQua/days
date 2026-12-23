import Proof.Dispatch.OnSpec.SwiftStates

/-! # The transmitter of a host in a run with Swift

The host picks its packet as in a run without Swift. A Swift packet then gets its departure time (`Stamps`), as
`Swift/Spec.lean` says: `T1` in data, and the time that an answer waited at the receiver. No concrete case of `swift_sends`
is checked. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (feedbackHeaderOf dataHeaderOf ackMetaValidNat)

/-- What the specification makes of a header: the new one, or the old one if it refuses. A stamped header is refused. -/
def stampedBy {H : Type} (old : H) : Except SwiftSpec.Refusal H → H
  | .ok new => new
  | .error _ => old

/-- **The packet `d'` is `d` with the departure time of the specification.** Only the header of a Swift packet changes. For
    an answer this holds if the reserved bits of the header are zero, as the receiver makes them. -/
def Stamps (now : U64) (d d' : image.PacketDescriptor) : Prop :=
  d'.id = d.id ∧ d'.flow = d.flow ∧ d'.size_bytes = d.size_bytes ∧ d'.ecn_marked = d.ecn_marked ∧
    (∀ h, d.kind = .SwiftData h → ∃ h', d'.kind = .SwiftData h' ∧
      dataHeaderOf h' = stampedBy (dataHeaderOf h) (SwiftSpec.stampDataDeparture (dataHeaderOf h) now.val)) ∧
    (∀ said h, Into.SwiftSays d.kind said h → ackMetaValidNat h.meta.val = true → ∃ h', Into.SwiftSays d'.kind said h' ∧
      ackMetaValidNat h'.meta.val = true ∧
      feedbackHeaderOf said h' = stampedBy (feedbackHeaderOf said h) (SwiftSpec.stampFeedbackDeparture (feedbackHeaderOf said h) now.val)) ∧
    ((∀ h, d.kind ≠ .SwiftData h) → (∀ said h, ¬Into.SwiftSays d.kind said h) → d' = d)

/-- The stamp of an answer. -/
private theorem feedback_stamp (said : swift.SwiftFeedbackKind) {h : image.SwiftAckHeader} {now : U64} (valid : ackMetaValidNat h.meta.val = true) :
    ∃ h', (match (swift.stamp_feedback_departure h now).match with | .ok (.Ok h') => h' | _ => h) = h' ∧ ackMetaValidNat h'.meta.val = true ∧
      feedbackHeaderOf said h' = stampedBy (feedbackHeaderOf said h) (SwiftSpec.stampFeedbackDeparture (feedbackHeaderOf said h) now.val) := by
  have shared : RustSwift.swift.stamp_feedback_departure = swift.stamp_feedback_departure := by with_unfolding_all rfl
  have spec := SwiftProof.stamp_feedback_departure_refines said h now
  rw [ite_eq_left valid, shared] at spec
  obtain ⟨r, run, spec⟩ := spec
  rw [run]
  split at spec
  · rename_i h' _ is; exact ⟨h', rfl, spec.1, by rw [is]; exact spec.2⟩
  · rename_i is; exact ⟨h, rfl, valid, by rw [is]; rfl⟩
  · exact spec.elim

/-- The stamp of the engine is the one of the specification. -/
theorem stamps (now : U64) (d : image.PacketDescriptor) : Stamps now d (stamped now d) := by
  obtain ⟨id, flow, size, ecn, kind⟩ := d
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rintro h rfl
    have shared : RustSwift.swift.stamp_data_departure = swift.stamp_data_departure := by with_unfolding_all rfl
    obtain ⟨r, run, spec⟩ := SwiftProof.stamp_data_departure_refines h now
    rw [shared] at run
    simp only [HostArm.stamped, departedAt, run]
    split at spec
    · rename_i h' _ is; exact ⟨h', rfl, by rw [is]; exact spec⟩
    · rename_i is; exact ⟨h, rfl, by rw [is]; rfl⟩
    · exact spec.elim
  · intro said h spoken valid
    obtain ⟨h', run, valid', spec⟩ := feedback_stamp said valid (now := now)
    refine ⟨h', ?_, valid', spec⟩
    cases kind <;> cases said <;> first
      | exact spoken.elim
      | (cases (show _ = h from spoken)
         simp only [HostArm.stamped, departedAt]
         rw [← run]
         split <;> simp_all [Into.SwiftSays])
  · intro noData noAnswer
    cases kind with
    | SwiftData h => exact absurd rfl (noData h)
    | SwiftAck h => exact absurd rfl (noAnswer .Ack h)
    | SwiftNack h => exact absurd rfl (noAnswer .Nack h)
    | SwiftResourceNack h => exact absurd rfl (noAnswer .ResourceNack h)
    | _ => rfl

/-- **What a host sends in a run with Swift**: the oldest packet whose class is open, with the departure time of the
    specification if it is a Swift packet. The protocol state stays. -/
def SwiftSends (HPCC : Bool) (a : Raw) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ i time d d', choice input.privateState.rest.net ((gate HPCC input.privateState.rest.state.pfc).map (·.1)) none
      input.privateState.waiting = some i ∧ i < input.serviceQueue.length ∧
    res.nextState.committedService = input.serviceQueue[i]?.toList ∧ res.nextState.serviceQueue = input.serviceQueue.eraseIdx i ∧
    input.privateState.waiting[i]? = some (some (time, d)) ∧ res.nextState.privateState.serving = [some (time, d')] ∧
    Stamps a.key.time_ns d d' ∧ protocol res.nextState.privateState.rest = protocol input.privateState.rest

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {h : model.TransitionHandler}

/-- **Each packet that a host sends in a run with Swift** is the oldest whose class is open, with its departure time, or no
    packet may leave and nothing changes. -/
theorem swift_sends (free : Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image (writing stamped r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftSends r.HPCC a input res ∨ Rests r.HPCC r.values.content r.brings a input ∧
      protocol res.nextState.privateState.rest = protocol input.privateState.rest := by
  obtain ⟨p, q, marks, _, _, ready, _, _, _, rfl, _, _, _, pick⟩ := call
  split at pick
  · rename_i none'
    obtain ⟨_, rfl⟩ := pick
    exact .inr ⟨.wake ready none', rfl⟩
  rename_i i picks
  obtain ⟨s, d, arr, next, leaves, _, _, rfl⟩ := pick
  have picks : serves r.HPCC p.rest.net p.rest.state.pfc p.waiting = some i := picks
  obtain ⟨fits, _⟩ := List.getElem?_eq_some_iff.mp leaves.at'
  obtain ⟨time, packet, here, _⟩ := leaves.packet
  refine .inl ⟨i, time, packet, stamped a.key.time_ns packet, ?_, fits, ?_, rfl, here, ?_, stamps _ _, ?_⟩
  · unfold serves at picks
    unfold Creditless at free
    split at picks
    · rename_i shut; rw [shut]; exact picks
    · rename_i sets credit shut
      have := free _ shut
      simp only at this
      subst this
      rw [shut]; exact picks
  · change [s.payload.val] = (q[i]?).toList
    rw [leaves.at']; rfl
  · change (p.waiting[i]?.toList).map (·.map fun s => (s.1, stamped a.key.time_ns s.2)) = _
    rw [here]; rfl
  · change protocol (spend r.HPCC p.rest p.waiting[i]?.join) = _
    have : billed r.HPCC p.waiting[i]?.join p.rest.state.pfc = p.rest.state.pfc := billed_same free _
    simp only [spend, this]
    rfl

/-- **What a host with credits sends in a run with Swift**: its oldest packet, which pays its units, with the departure time of
    the specification if it is a Swift packet. -/
def SwiftPays (a : Raw) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  HostPays input res ∧ ∃ time d d', input.privateState.waiting.head? = some (some (time, d)) ∧
    res.nextState.privateState.serving = [some (time, d')] ∧ Stamps a.key.time_ns d d'

theorem swift_pays (off : r.HPCC = false) (credits : ¬Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image (writing stamped r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    SwiftPays a input res ∨ Rests r.HPCC r.values.content r.brings a input ∧
      protocol res.nextState.privateState.rest = protocol input.privateState.rest :=
  (pays_of off credits call).imp_left fun ⟨pays, time, d, first, serving⟩ => ⟨pays, time, d, _, first, serving, stamps _ _⟩

end DispatchProof.OnSpec
