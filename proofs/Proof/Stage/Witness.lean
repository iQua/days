import Proof.Stage.Index
import Proof.Stage.Record
import Proof.Stage.Replay

/-! The six releases in tests/fixtures/stage_timers.toml. The initial root
owns host 0's first payload. A cut just after a simultaneous pair sees the
cursor after both starts. Only the first pair consumes two tokens. -/
namespace StageWitness

open Aeneas Aeneas.Std Result RustTime RustTime.scalar StageProof

structure Sample where
  flow : U64
  host : U64
  now : U64
  clock : stage.Timer
  cursor : U64
  laterTokens : Nat

def notify : image.ConstantGenerator := ⟨109#u64, 1#u64, 9000#u64, .Bytes 9000#u64⟩
def width := 32#u64
def stop := 200#u64

def samples : List Sample :=
  [⟨0#u64, 0#u64, 10#u64, .Notify notify, 1#u64, 0⟩,
   ⟨3#u64, 0#u64, 11#u64, .Compute 80#u64, 2#u64, 1⟩,
   ⟨5#u64, 0#u64, 11#u64, .Compute 81#u64, 3#u64, 0⟩,
   ⟨2#u64, 0#u64, 92#u64, .Compute 20#u64, 4#u64, 0⟩,
   ⟨4#u64, 1#u64, 120#u64, .Compute 80#u64, 0#u64, 0⟩,
   ⟨6#u64, 1#u64, 120#u64, .Compute 81#u64, 1#u64, 0⟩]

def Sample.expected (s : Sample) : StageSpec.Start :=
  StageSpec.release (timer s.clock) s.now.val stop.val s.host.val width.val s.cursor.val

/-- The fields collected by the Rust integration test from actual post-event
host state, pending timers and packet descriptors. -/
def Sample.fields (s : Sample) : List Nat :=
  let t := timer s.clock
  let r := s.expected
  [s.flow.val, s.host.val, width.val, s.now.val, stop.val, t.waitNs, t.duration - t.waitNs,
   t.bytes, r.cursor + s.laterTokens, r.payload, r.deadline,
   if r.status = .scheduled then 1 else 0]

def captured := samples.map Sample.fields

def Realized (rows : List (List Nat)) : Prop :=
  rows.length = 6 ∧ rows = captured ∧ ∀ s ∈ samples,
    0 < (timer s.clock).waitNs ∧
    ∃ ret, s.clock.start s.host s.flow s.now stop width s.cursor = ok ret ∧
      StartRel s.clock s.host s.flow s.cursor (.ok s.expected) ret

theorem applies : Realized captured := by
  refine ⟨rfl, rfl, ?_⟩
  intro s hs
  have good : 0 < (timer s.clock).waitNs ∧
      s.expected.deadline ≤ LeanGuard.Days.Collective.maxU64 ∧
      s.expected.cursor ≤ LeanGuard.Days.Collective.maxU64 ∧
      s.expected.payload ≤ LeanGuard.Days.Collective.maxU64 := by
    simp only [samples, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨pos, due, seq, id⟩ := good
  have h := start_refines s.clock s.host s.flow s.now stop width s.cursor
  unfold StageSpec.start at h
  change ∃ ret, _ ∧ StartRel _ _ _ _
    (if s.expected.deadline > LeanGuard.Days.Collective.maxU64 then .error .time
     else if s.expected.cursor > LeanGuard.Days.Collective.maxU64 ∨
        s.expected.payload > LeanGuard.Days.Collective.maxU64 then .error .payload
     else .ok s.expected) ret at h
  rw [ite_eq_right (Nat.not_lt.mpr due), ite_eq_right (by omega)] at h
  exact ⟨pos, h⟩

/-- A single notification wakes both local and remote successors. Its sender
finishes at 11 and the complete chunk is due at the other host at 120. -/
theorem notification (g : image.FlowGeneratorState) (p : event.Event)
    (kind : g.kind = .Constant notify) (fire : Fires g.next_emission p)
    (time : p.key.time_ns.val = 11) :
    ∃ signal lane child, stage.notify 0#u64 0#u64 p g = ok (.Ok (signal, lane), sent g notify) ∧
      signal.origin_ns.val = 10 ∧ signal.delay_ns.val = 1 ∧
      stage.delivery p 1#u64 lane = ok (.Ok child) ∧ child.kind = .RemoteArrival ∧
      child.target.val = 1 ∧ child.payload.val = p.payload.val ∧ child.time_ns.val = 120 := by
  obtain ⟨signal, lane, child, run, sig, _, _, emit, remote, request⟩ :=
    notify_request g notify 0#u64 0#u64 1#u64 p kind fire 10 time (by rw [U64.max_eq]; decide)
  change [StageSpec.Request.delivery 1 p.payload.val 120] =
    [.delivery child.target.val child.payload.val child.time_ns.val] at request
  simp only [List.cons.injEq, StageSpec.Request.delivery.injEq] at request
  exact ⟨_, _, _, run, sig.2.1, sig.2.2, emit, remote, request.1.1.symm,
    request.1.2.1.symm, request.1.2.2.symm⟩

end StageWitness
