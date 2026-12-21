import Proof.Dispatch.Scheduling
import Proof.Fel.Instances
import DaysExecutor.TimerWitness

/-! # A nonempty end-to-end instance on the executor's RoCE timer probe

The probe projects the ACK at 544048 ns, its old timeout and the
replacement. The window includes the old deadline only. The ACK body
here is the probe relation. This exercise tests composition with the
real extracted queue operations and M3, not the full RoCE handler.
-/

namespace DispatchProof.Probe

open Aeneas Aeneas.Std Result RustTime DaysExecutor FelProof FelProof.Live Lists
open EventProof DispatchSpec

open private DaysExecutor.TimerProbe.Sender DaysExecutor.TimerProbe.host
  DaysExecutor.TimerProbe.ack DaysExecutor.TimerProbe.replacement
  DaysExecutor.TimerProbe.image DaysExecutor.TimerProbe.initial DaysExecutor.TimerProbe.response
  DaysExecutor.TimerProbe.transition DaysExecutor.TimerProbe.start DaysExecutor.TimerProbe.finish
  DaysExecutor.TimerProbe.finalMachine DaysExecutor.TimerProbe.start_valid
  DaysExecutor.TimerProbe.round DaysExecutor.TimerProbe.replayAssumptions
  from DaysExecutor.TimerWitness

private abbrev probeImage := DaysExecutor.TimerProbe.image
private abbrev source := DaysExecutor.TimerProbe.initial
private abbrev answer := DaysExecutor.TimerProbe.finalMachine
private abbrev sender := DaysExecutor.TimerProbe.host
private abbrev eventIn := DaysExecutor.TimerProbe.ack
private theorem validStart : PostExchangeStart probeImage DaysExecutor.TimerProbe.start :=
  DaysExecutor.TimerProbe.start_valid

private def parent : Raw :=
  { key := { time_ns := 544048#u64, phase := 0#u16, origin_node := 9#u64, origin_seq := 2#u64 },
    target := 2#u64, kind := .RemoteArrival, payload := 1#u64 }
private def old : Raw :=
  { key := { time_ns := 1507000#u64, phase := 1#u16, origin_node := 2#u64, origin_seq := 1#u64 },
    target := 2#u64, kind := .RetransmissionTimeout, payload := 0#u64 }
private def child : Recorded :=
  { event := {old with key := { old.key with time_ns := 1544048#u64, origin_seq := 2#u64 }},
    hop := none, marked := false }
private def request : scalar.SupersededTimer :=
  { target := 2#u64, payload := 0#u64, deadline_ns := 1507000#u64 }
private def frame : Frame DaysExecutor.TimerProbe.Sender :=
  ⟨sender, eventIn, source.localState sender, DaysExecutor.TimerProbe.response⟩
private def blank : Children := alloc.vec.Vec.from [] (by simp)
private def reply (last : U64) (out : Children) : DispatchProof.Reply :=
  ⟨.HostRemoteArrival, 2#u64, blank, [child], last, out, some request⟩
private def body : Body DaysExecutor.TimerProbe.Sender := fun h n a mark input _ records req r =>
  h = .HostRemoteArrival ∧ records = [child] ∧ req = some request ∧
    DaysExecutor.TimerProbe.transition n (wire a mark) input r

private def api : Containers L L Unit :=
  ⟨store, fun _ => false, storage (fun _ _ _ => fail .panic), bit_scan _, search,
    allocate, (), allocates _⟩
private def first : Queue L L := .Small {heap := [parent], timers := [old]}
private def tail : Queue L L := .Small {heap := [], timers := [old]}

private theorem emitted : ∃ last out, Batch parent 2#u64 blank [child] last out := by
  apply (batch_iff ..).mpr
  refine ⟨?_, ?_, ?_⟩
  · change 2 + 1 ≤ U64.max; scalar_tac
  · change 0 + 1 ≤ Usize.max; scalar_tac
  · exact ⟨⟨rfl, rfl, rfl, by decide⟩, trivial⟩

private theorem graph_eq : graph body = DaysExecutor.TimerProbe.transition := by
  funext n e state r
  apply propext
  constructor
  · rintro ⟨a, mark, b, rfl, ret⟩
    exact ret.called.2.2.2
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨last, out, batch⟩ := emitted
    exact ⟨parent, false, reply last out, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, batch, rfl, ⟨rfl, rfl, rfl⟩⟩

private theorem start_rep : Represents api probeImage first source := by
  have sh : Shape (store.small api.marks {heap := [parent], timers := [old]}) := by
    refine ⟨by unfold Ordered; decide, by unfold Ordered; decide, ?_, ?_, ?_⟩
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨by decide, .inl rfl⟩
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨rfl, Nat.zero_le _⟩
    · intro _ h; contradiction
  exact ⟨validStart.2.1, ⟨_, rfl, sh, validStart.2.1.1, .refl _, by decide,
    fun _ => by decide⟩, by change 2 ≤ Usize.max; scalar_tac⟩

private theorem tick (last : U64) (out : Children)
    (batch : Batch parent 2#u64 blank [child] last out) :
    Dispatch api probeImage body none first source parent tail (reply last out) frame := by
  refine ⟨?_, trivial, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, read, obs⟩ := peek_min_time api.store api.marks api.storage api.scan _ _
      start_rep.model start_rep.size
    refine ⟨t, read, ?_⟩
    change t.map _ = some 544048 at obs
    cases t with
    | none => contradiction
    | some n =>
      have time : n.val = 544048 := Option.some.inj obs
      simp only [Option.any_some, time]
      rfl
  · have later : ¬ key old.key < key parent.key := by decide
    have different : key old.key ≠ key parent.key := by decide
    simp [Pop, api, first, tail, store, heap, timers, fel.ScalarFutureEvents.pop_hot,
      fel.FutureEvents.pop_hot, fel.pop_heads, fel.take_min, lt_refines, later, key_eq_refines,
      different, core.option.Option.map,
      fel.take_min.closure.Insts.CoreOpsFunctionFnOnceTuplePendingEvent.call_once]
  · refine ⟨by decide, rfl, rfl, rfl, ?_, ?_⟩
    · exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, batch, rfl, ⟨rfl, rfl, rfl⟩⟩
    · intro row mem
      obtain rfl := List.mem_singleton.mp mem
      rfl
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have len := (batch_result batch).2.2
    change 0 + out.val.length ≤ Usize.max
    rw [len]
    change 0 + 1 ≤ Usize.max
    scalar_tac

/-- The raw hot loop actually runs, cancels the old deadline, inserts
    the new timeout and exits through the stopped guard. -/
theorem ack_loop :
    ∃ last, Loop api probeImage body none first source [frame] last answer ∧
      Represents api probeImage last answer := by
  have safety := DaysExecutor.TimerProbe.replayAssumptions
  rw [← graph_eq] at safety
  obtain ⟨ids, oracle, _, targets, _, desc, _⟩ := safety
  have laws : Laws probeImage body := ⟨ids, oracle, targets, desc⟩
  obtain ⟨cursor, out, batch⟩ := emitted
  have step := tick cursor out batch
  obtain ⟨_, mid, last, remove, add, model⟩ := dispatch laws start_rep step
  have eq : commit probeImage source (reply cursor out) frame = answer :=
    committed step.call
  rw [eq] at model
  have guard : Check api last probeImage.stopTimeNs none false := by
    obtain ⟨t, read, obs⟩ :=
      peek_min_time api.store api.marks api.storage api.scan _ _ model.model model.size
    refine ⟨t, read, ?_⟩
    change t.map _ = some 1544048 at obs
    cases t with
    | none => contradiction
    | some n =>
      have time : n.val = 1544048 := Option.some.inj obs
      simp only [Option.any_some, time]
      rfl
  refine ⟨last, .next step remove add ?_, model⟩
  rw [eq]
  exact .stop guard

theorem ack_result :
    CanonicalSerialThroughStop probeImage (graph body) source [eventIn] answer ∧
    SameMachineResult probeImage answer DaysExecutor.TimerProbe.finish.machine ∧
    answer.pending = [DaysExecutor.TimerProbe.replacement] ∧
    answer.emissions = [(eventIn, DaysExecutor.TimerProbe.replacement)] ∧
    answer.summary.feedbackBytes = 64 ∧ answer.packetStore sender = [] := by
  obtain ⟨_, loop, _⟩ := ack_loop
  have safety := DaysExecutor.TimerProbe.replayAssumptions
  have rounds := SafeHorizonRounds.step DaysExecutor.TimerProbe.round (.refl _)
  rw [← graph_eq] at safety rounds
  obtain ⟨ids, oracle, det, targets, _, desc, obs⟩ := safety
  have init : InitialMachine probeImage source := by
    refine ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, validStart.2.1⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | ht
    · exact ⟨rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨rfl, rfl⟩
  have stop : StoppedThroughInclusiveStop probeImage DaysExecutor.TimerProbe.finish :=
    DaysExecutor.TimerProbe.roce_ack_rearms_timeout.2.1.2
  have result := run_result (start := DaysExecutor.TimerProbe.start) ⟨ids, oracle, targets, desc⟩ det obs start_rep
    loop init validStart rounds stop
  exact ⟨result.1, result.2, rfl, rfl, rfl, rfl⟩

end DispatchProof.Probe
