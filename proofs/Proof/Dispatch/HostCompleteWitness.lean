import Proof.Dispatch.HostComplete

/-! # Two real host completions, replayed

The Rust test `a_host_completion_wakes_with_the_completed_payload`
(`executor/src/scalar/host/tests.rs`) observes these calls in a Scalar run. At
1 ns packet 0 completes at host 0 while packets 5 and 10 wait: the wake carries
packet 0. At 3 ns packet 10 completes and nothing waits: there is no wake. The
numbers below are the ones that test asserts. -/

namespace DispatchProof.HostArm.Witness

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model SwitchArm

variable (image : SimulationImage (family (Role Kept))) (kept : Kept)

def host : NodeDescriptor := ⟨0, .host, 0⟩
def event (time : U64) (phase : U16) (seq : U64) (kind : event.EventKind) (payload : U64) : Raw :=
  ⟨⟨time, phase, 0#u64, seq⟩, 0#u64, kind, payload⟩

/-- A port with `queue` waiting and `payload` in service. -/
def before (departed cursor : Nat) (queue : List Nat) (seen : List Seen) (payload : Nat) (served : Seen) :
    RoleState (family (Role Kept)) .host :=
  ⟨⟨false, departed, cursor, seen, [served], kept⟩, queue, [payload], []⟩

variable {kept}

/-- The first completion is admitted, if the card takes a packet or a sender. -/
theorem admitted (mem : host ∈ image.nodes) (a b c : Seen)
    (takes' : (takes kept.net kept.state [b, c]).isSome = true) :
    ∃ rows r, Completes image (ports finishing) .HostTxComplete host
      (event 1#u64 1#u16 4#u64 .TxComplete 0#u64) false (before kept 0 6 [5, 10] [b, c] 0 a) 6#u64 rows
      none r := by
  refine ⟨_, _, _, _, _, some 0#u64, _, mem, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl,
    rfl, rfl⟩
  · intro _; change 6 < U64.max; scalar_tac
  · exact ⟨by change [5, 10].Nodup; decide, by change 0 ∉ [5, 10]; decide, List.nodup_nil,
      fun _ mem => absurd mem List.not_mem_nil⟩
  · simp [ports, finishing, host, takes', event]

/-- **Every outcome that the body admits for the first completion is the
    observed one.** -/
theorem observed {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult (family (Role Kept)) .host} {a b c : Seen}
    (takes' : (takes kept.net kept.state [b, c]).isSome = true)
    (call : Completes image (ports finishing) .HostTxComplete host
      (event 1#u64 1#u16 4#u64 .TxComplete 0#u64) false (before kept 0 6 [5, 10] [b, c] 0 a) 6#u64 rows
      req r) :
    rows.map Recorded.event = [event 1#u64 2#u16 6#u64 .TxReady 0#u64] ∧ req = none ∧
      r.nextState.serviceQueue = [5, 10] ∧ r.nextState.committedService = [] ∧
      r.nextState.privateState = ⟨true, 1, 7, [b, c], [], kept⟩ := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, shape, _, _, named, rfl, rfl, rfl, rfl⟩ := call
  obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj shape
  obtain rfl : next = some 0#u64 := by
    cases next with
    | none => simp [ports, finishing, host, takes', event] at named
    | some n =>
      have : n.val = 0 := by simpa [ports, finishing, host, takes', event] using named.symm
      exact congrArg some (UScalar.eq_of_val_eq this)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The card takes nobody after the last completion**, so every admitted outcome has
    no wake. -/
theorem silent {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult (family (Role Kept)) .host} {a : Seen}
    (nobody : takes kept.net kept.state [] = none)
    (call : Completes image (ports finishing) .HostTxComplete host
      (event 3#u64 1#u16 10#u64 .TxComplete 10#u64) false (before kept 2 12 [] [] 10 a) 12#u64 rows
      req r) :
    rows.map Recorded.event = [] ∧ r.nextState.privateState = ⟨false, 3, 12, [], [], kept⟩ := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, shape, _, _, named, rfl, rfl, rfl, rfl⟩ := call
  obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj shape
  obtain rfl : next = none := by
    cases next with
    | none => rfl
    | some n => simp [ports, finishing, host, nobody] at named
  exact ⟨rfl, rfl⟩

/-- **A host without link control wakes exactly if a packet waits**, as it does here. -/
theorem wakes_plain (plain : kept.state.pfc = none) (seen : List Seen) :
    (takes kept.net kept.state seen).isSome = !seen.isEmpty := by
  have free : covers kept.state seen (firstOf kept.net kept.state.pfc seen) = fun _ => true := by
    funext c; simp [covers, creditOf, plain]
  have all := CardSpec.Card.serves_somebody (c := cardOf kept.state.pfc) (senders := kept.state.generators.val.length)
    (paused := pausedOf kept.state.pfc) (front := frontOf seen (firstOf kept.net kept.state.pfc seen))
  have keep (o : Option CardSpec.Choice) : o.filter (fun _ => true) = o := by cases o <;> rfl
  simp only [takes, CardSpec.Card.sends, free, keep]
  rw [Bool.eq_iff_iff, all]
  cases seen <;> simp [plain, firstOf, frontOf, cardOf]

/-- Under PFC a port stays asleep while every waiting class is paused, of the packets and of the senders. -/
theorem stays_asleep {link : RustTime.image.HostPfcState} (own : kept.state.pfc = some link) {seen : List Seen}
    (closed : ∀ s ∈ seen, passes kept.net link.paused_by_controller s = false)
    (shut : ∀ k, paused link k = false → (card link).waiting k = ∅) : takes kept.net kept.state seen = none := by
  have none' : firstOf kept.net kept.state.pfc seen = none := by
    rw [own]; exact List.findIdx?_eq_none_iff.mpr fun s mem => by simp [closed s mem]
  have nobody := CardSpec.Card.serves_somebody (c := cardOf kept.state.pfc) (senders := kept.state.generators.val.length)
    (paused := pausedOf kept.state.pfc) (front := none)
  simp only [takes, CardSpec.Card.sends, none', frontOf, Option.map_none]
  have : (cardOf kept.state.pfc).choose kept.state.generators.val.length (pausedOf kept.state.pfc) none = none := by
    rw [← Option.not_isSome_iff_eq_none, nobody]
    simp only [own, cardOf, pausedOf, Option.map_some, Option.getD_some]
    rintro (some' | ⟨k, open', p, mem⟩)
    · cases some'
    · rw [shut k open'] at mem; exact absurd mem (Finset.notMem_empty _)
  rw [this]; rfl

/-- With credits, a packet that they cannot pay for keeps the port asleep. -/
theorem waits {credit : RustTime.image.CreditEgressState} (own : creditOf kept.state.pfc = some credit)
    {seen : List Seen} {i : Nat} {a : RustTime.image.PacketDescriptor} (first : firstOf kept.net kept.state.pfc seen = some i)
    (here : seen[i]? = some (some (none, a))) (short : credit.available_credits.val * credit.unit_bytes.val < a.size_bytes.val) :
    takes kept.net kept.state seen ≠ some .queue := by
  intro queue
  have pays := (CardSpec.Card.sends_eq_some.mp queue).2
  simp only [covers, own, Option.all_some, first, Option.bind_some, here, Option.any_some, affords, decide_eq_true_eq] at pays
  omega

end DispatchProof.HostArm.Witness
