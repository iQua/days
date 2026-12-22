import Proof.Dispatch.HostComplete

/-! # Two real host completions, replayed

The Rust test `a_host_completion_wakes_with_the_completed_payload`
(`executor/src/scalar/host/tests.rs`) observes these calls in a Scalar run. At
1 ns packet 0 completes at host 0 while packets 5 and 10 wait: the wake carries
packet 0. At 3 ns packet 10 completes and nothing waits: there is no wake. The
numbers below are the ones that test asserts. -/

namespace DispatchProof.HostArm.Witness

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model SwitchArm

variable (image : SimulationImage (family (Role Kept))) (HPCC : Bool) (kept : Kept)

def host : NodeDescriptor := ⟨0, .host, 0⟩
def event (time : U64) (phase : U16) (seq : U64) (kind : event.EventKind) (payload : U64) : Raw :=
  ⟨⟨time, phase, 0#u64, seq⟩, 0#u64, kind, payload⟩

/-- A port with `queue` waiting and `payload` in service. -/
def before (departed cursor : Nat) (queue : List Nat) (seen : List Seen) (payload : Nat) (served : Seen) :
    RoleState (family (Role Kept)) .host :=
  ⟨⟨false, departed, cursor, seen, [served], kept⟩, queue, [payload], []⟩

variable {kept}

/-- The first completion is admitted. -/
theorem admitted (mem : host ∈ image.nodes) (plain : gate HPCC kept.state.pfc = none) (a b c : Seen) :
    ∃ rows r, Completes image (ports (finishing HPCC)) .HostTxComplete host
      (event 1#u64 1#u16 4#u64 .TxComplete 0#u64) false (before kept 0 6 [5, 10] [b, c] 0 a) 6#u64 rows
      none r := by
  refine ⟨_, _, _, _, _, some 0#u64, _, mem, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl,
    rfl, rfl⟩
  · intro _; change 6 < U64.max; scalar_tac
  · exact ⟨by change [5, 10].Nodup; decide, by change 0 ∉ [5, 10]; decide, List.nodup_nil,
      fun _ mem => absurd mem List.not_mem_nil⟩
  · simp [ports, finishing, host, follows, plain, event]

/-- **Every outcome that the body admits for the first completion is the
    observed one.** -/
theorem observed {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult (family (Role Kept)) .host} (plain : gate HPCC kept.state.pfc = none)
    {a b c : Seen}
    (call : Completes image (ports (finishing HPCC)) .HostTxComplete host
      (event 1#u64 1#u16 4#u64 .TxComplete 0#u64) false (before kept 0 6 [5, 10] [b, c] 0 a) 6#u64 rows
      req r) :
    rows.map Recorded.event = [event 1#u64 2#u16 6#u64 .TxReady 0#u64] ∧ req = none ∧
      r.nextState.serviceQueue = [5, 10] ∧ r.nextState.committedService = [] ∧
      r.nextState.privateState = ⟨true, 1, 7, [b, c], [], kept⟩ := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, shape, _, _, named, rfl, rfl, rfl, rfl⟩ := call
  obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj shape
  obtain rfl : next = some 0#u64 := by
    cases next with
    | none => simp [ports, finishing, host, follows, plain, event] at named
    | some n =>
      have : n.val = 0 := by simpa [ports, finishing, host, follows, plain, event] using named.symm
      exact congrArg some (UScalar.eq_of_val_eq this)
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Nothing waits after the last completion**, so every admitted outcome has
    no wake. -/
theorem silent {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult (family (Role Kept)) .host} (plain : gate HPCC kept.state.pfc = none)
    {a : Seen}
    (call : Completes image (ports (finishing HPCC)) .HostTxComplete host
      (event 3#u64 1#u16 10#u64 .TxComplete 10#u64) false (before kept 2 12 [] [] 10 a) 12#u64 rows
      req r) :
    rows.map Recorded.event = [] ∧ r.nextState.privateState = ⟨false, 3, 12, [], [], kept⟩ := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, shape, _, _, named, rfl, rfl, rfl, rfl⟩ := call
  obtain ⟨rfl, rfl, _, rfl⟩ := RoleState.mk.inj shape
  obtain rfl : next = none := by
    cases next with
    | none => rfl
    | some n => simp [ports, finishing, host, follows, plain] at named
  exact ⟨rfl, rfl⟩

/-- Under PFC a port stays asleep while every waiting class is paused. -/
theorem stays_asleep {sets : Paused} (own : gate HPCC kept.state.pfc = some (sets, none))
    {queue : List Nat} {seen : List Seen} (closed : ∀ s ∈ seen, passes kept.net sets s = false) :
    follows HPCC kept queue seen = false := by
  simp only [follows, own]
  exact List.any_eq_false.mpr fun s mem => by simp [closed s mem]

/-- With credits, a head that they cannot pay for keeps the port asleep. -/
theorem waits {sets : Paused} {credit : RustTime.image.CreditEgressState}
    (own : gate HPCC kept.state.pfc = some (sets, some credit)) {a : RustTime.image.PacketDescriptor}
    {queue : List Nat} {rest : List Seen}
    (short : credit.available_credits.val * credit.unit_bytes.val < a.size_bytes.val) :
    follows HPCC kept queue (some (none, a) :: rest) = false := by
  simp [follows, own, affords, Nat.not_le.mpr short]

end DispatchProof.HostArm.Witness
