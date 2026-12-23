import Proof.Dispatch.OnSpec.HostService

/-! # A host with credits in a run with HPCC

The link of such a host may carry the telemetry records of HPCC next to its credits. They do not gate the port: the host
sends its oldest packet if the credits pay for all of it, and the packet pays its units. A reply takes its record along. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The credits of a host link, with or without the records of HPCC. -/
def linkCredit : Option image.HostLinkExtra → Option image.CreditEgressState
  | some (.Credit credit) => some credit
  | some (.CreditHpcc credit _) => some credit
  | _ => none

/-- The same link with other credits. -/
def withLinkCredit (credit : image.CreditEgressState) : Option image.HostLinkExtra → Option image.HostLinkExtra
  | some (.Credit _) => some (.Credit credit)
  | some (.CreditHpcc _ hpcc) => some (.CreditHpcc credit hpcc)
  | extra => extra

/-- **What a host with credits sends in a run with HPCC**: its oldest packet, if the credits pay for all of it. No packet
    passes another one, and the packet pays its units. The rest of the protocol state stays. An acknowledgment or a NACK of
    HPCC arrives at the next LP with the record that it had here. -/
def RecordedPays (carried : Carried) (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  ∃ link c c' stamp packet, input.privateState.rest.state.pfc = some link ∧ linkCredit link.extra = some c ∧
    input.privateState.waiting.head? = some (some (stamp, packet)) ∧ CreditProof.grant c' = CreditProof.grant c ∧
    CreditSpec.charge (CreditProof.balance c) packet.size_bytes.val = some (CreditProof.balance c') ∧
    res.nextState.committedService = input.serviceQueue.head?.toList ∧ res.nextState.serviceQueue = input.serviceQueue.tail ∧
    protocol res.nextState.privateState.rest = protocol { input.privateState.rest with
      state := { input.privateState.rest.state with pfc := some { link with extra := withLinkCredit c' link.extra } } } ∧
    ∃ child ∈ res.children, child.kind = .remoteArrival ∧ res.nextState.committedService = [child.payload] ∧
      (reply packet.kind = true → carried child.payload child.target = input.privateState.rest.records child.payload)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {a : Raw} {seq : U64} {mark : Bool} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {id slot : Nat} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {h : model.TransitionHandler}

/-- **Each packet that a host with credits sends in a run with HPCC pays the units of the credit specification**, or no
    packet may leave and nothing changes. -/
theorem recorded_pays (on : r.HPCC = true) (credits : ¬Creditless r.HPCC input.privateState.rest)
    (call : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    RecordedPays r.values.carried input res ∨ Rests r.HPCC r.values.content r.brings a input ∧
      protocol res.nextState.privateState.rest = protocol input.privateState.rest := by
  obtain ⟨p, q, marks, _, _, ready, _, _, _, rfl, _, _, _, pick⟩ := call
  obtain ⟨link, c, port, extra⟩ : ∃ link c, p.rest.state.pfc = some link ∧ linkCredit link.extra = some c := by
    change ¬Creditless r.HPCC p.rest at credits
    rw [on] at credits
    unfold Creditless at credits
    rcases is : p.rest.state.pfc with _ | ⟨sets, parked, _ | (credit | int | ⟨credit, int⟩)⟩ <;> simp only [is, gate] at credits
    · simp at credits
    · simp at credits
    · exact ⟨_, credit, rfl, rfl⟩
    · simp at credits
    · exact ⟨_, credit, rfl, rfl⟩
  split at pick
  · rename_i none'
    obtain ⟨_, rfl⟩ := pick
    exact .inr ⟨.wake ready none', rfl⟩
  rename_i i picks
  obtain ⟨s, d, arr, next, leaves, _, _, rfl⟩ := pick
  have picks : serves r.HPCC p.rest.net p.rest.state.pfc p.waiting = some i := picks
  obtain ⟨stamp, packet, waits, _, _⟩ := leaves.packet
  have gated : gate r.HPCC p.rest.state.pfc = some (link.paused_by_controller, some c) := by
    rw [port, on]
    rcases link with ⟨sets, parked, _ | (credit | int | ⟨credit, int⟩)⟩ <;> cases extra <;> rfl
  have first : i = 0 ∧ p.waiting.head?.any (affords c) = true := by
    simp only [serves, gated, HostArm.choice] at picks
    split at picks
    · rename_i pays; exact ⟨(Option.some.inj picks).symm, pays⟩
    · cases picks
  obtain ⟨rfl, pays⟩ := first
  have head : p.waiting.head? = some (some (stamp, packet)) := by rw [List.head?_eq_getElem?]; exact waits
  simp only [head, affords, Option.any_some, Option.all_some, decide_eq_true_eq] at pays
  have hands : ∀ x, p.waiting[0]?.join = some x → reply x.2.kind = true →
      r.values.carried s.payload.val s.target.val = p.rest.records s.payload.val := leaves.handed on
  refine .inl ⟨link, c, pay c (some (stamp, packet)), stamp, packet, port, extra, head, rfl, ?_, ?_, ?_, ?_,
    (s.arrival arr next).wire, ?_, rfl, rfl, hands (stamp, packet) (by rw [waits]; rfl)⟩
  · have value : (pay c (some (stamp, packet))).available_credits.val =
        c.available_credits.val - CreditSpec.cost c.unit_bytes.val packet.size_bytes.val := by
      have := c.available_credits.hBounds
      simp only [pay, UScalar.val, BitVec.toNat_ofNat]
      refine Nat.mod_eq_of_lt ?_
      change _ - _ < 2 ^ 64
      have : c.available_credits.val < 2 ^ 64 := by simpa using this
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) this
    unfold CreditSpec.charge
    rw [ite_eq_left (show packet.size_bytes.val ≤ (CreditProof.balance c).free * (CreditProof.balance c).quantum from pays)]
    simp only [CreditProof.balance, value]
    rfl
  · change [s.payload.val] = _
    have := leaves.at'
    change _ = q.head?.toList
    rw [List.head?_eq_getElem?, this]; rfl
  · change q.eraseIdx 0 = q.tail
    cases q <;> rfl
  · change protocol (spend r.HPCC p.rest p.waiting[0]?.join) = _
    have : p.waiting[0]?.join = some (stamp, packet) := by rw [waits]; rfl
    rw [this]
    have paid : billed r.HPCC (some (stamp, packet)) p.rest.state.pfc =
        some { link with extra := withLinkCredit (pay c (some (stamp, packet))) link.extra } := by
      rw [port, on]
      rcases link with ⟨sets, parked, _ | (credit | int | ⟨credit, int⟩)⟩ <;> cases extra <;> rfl
    simp only [spend, paid]
    rfl
  · change _ ∈ (_ ++ servicePair s d arr next).map Recorded.wire
    simp [servicePair]

end DispatchProof.OnSpec
