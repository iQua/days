import Proof.Stage.Transport
import Proof.Stage.HostSpec
import Proof.Pfc.Append

/-! What the host writes for a queue pair whose stage starts: its first tick is now, with the token that it has kept for its ticks. -/

namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.image RustTime.event
def armed (r : RoceGenerator) (now : U64) : RoceGenerator :=
  { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true }

def anchored (g : FlowGeneratorState) (r : RoceGenerator) (now : U64) : FlowGeneratorState :=
  { g with
    kind := .Roce (armed r now)
    next_emission := ⟨.Scheduled, now, r.pacing_timer_payload⟩ }

def tick (host now : U64) (r : RoceGenerator) : ChildEmission :=
  ⟨host, .PacingTimer, r.pacing_timer_payload, now⟩

/-- What `stage::start_roce` writes. All other fields of the generator and the controller stay as they were. `found` and `plain`: the
tables of selective recovery have no controller of NSCC for this pair (`NsccProof.release_refines` is about a pair with one), and they
get their row back as it was. -/
theorem start_roce (g : FlowGeneratorState) (r : RoceGenerator) (host now : U64)
    {pairs : Option roce_selective.HostSelectiveRoceState} {row back} (kind : g.kind = .Roce r)
    (found : selective.find_sender_mut pairs g.flow = ok (row, back)) (plain : ∀ p ∈ row, p.2 = none) :
    stage.start_roce g pairs host now = ok (some (tick host now r), anchored g r now, back row) ∧
    StageSpec.Paced now.val host.val r.pacing_timer_payload.val
      (armed r now).pacer.first_pacing_time_ns.val (armed r now).pacer_armed
      (anchored g r now).next_emission.departure_time_ns.val
      (anchored g r now).next_emission.payload.val (tick host now r).target.val
      (tick host now r).time_ns.val (tick host now r).payload.val := by
  constructor
  · simp only [stage.start_roce, kind, found, bind_ok, uncurry_apply_pair]
    rcases row with _ | ⟨s, _ | c⟩
    · rfl
    · rfl
    · exact nomatch plain _ rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def pacingChild (parent : Event) (r : RoceGenerator) (seq : U64) : Event :=
  ⟨⟨parent.key.time_ns, 1#u16, parent.target, seq⟩, parent.target, .PacingTimer,
    r.pacing_timer_payload⟩

open EventProof (Children) in
/-- The full key comparison matters when a phase-one timer releases a
second phase-one timer at this host. Overflow and ordering errors publish
no child. A successful call appends exactly the reserved tick. -/
theorem pacing_event (parent : Event) (r : RoceGenerator) (seq : U64) (before : Children)
    (space : before.val.length < Usize.max) :
    ∃ status next out,
      switch.ChildEmission.emit (tick parent.target parent.key.time_ns r)
        parent.target seq parent before = ok (status, next, out) ∧
      let child := pacingChild parent r seq
      if seq.val = U64.max then
        status = .Err (.OriginSequenceOverflow parent.target) ∧ next = seq ∧ out = before
      else next.val = seq.val + 1 ∧
        if EventProof.key parent.key < EventProof.key child.key then
          status = .Ok () ∧ out.val = before.val ++ [child]
        else status = .Err (.NonMonotoneChild parent.key child.key) ∧ out = before := by
  let proposal := { parent with kind := EventKind.PacingTimer, payload := r.pacing_timer_payload }
  rw [show switch.ChildEmission.emit (tick parent.target parent.key.time_ns r)
      parent.target seq parent before = EventProof.emit parent proposal seq before from
    PfcControl.Switch.emit_eq parent proposal seq before]
  by_cases full : seq.val = U64.max
  · exact ⟨_, _, _, EventProof.overflow _ _ _ _ full, by simp [full]⟩
  have room : seq.val < U64.max := by
    rw [U64.max_eq] at full ⊢
    exact Nat.lt_of_le_of_ne (U64.le_max seq) full
  obtain ⟨n, ph, inc, _, phase, step⟩ := EventProof.emit_exact parent proposal seq before room
  have stamp : EventProof.stamped parent proposal seq ph = pacingChild parent r seq := by
    have one : ph = 1#u16 := (UScalar.eq_equiv _ _).mpr phase
    rw [one]
    rfl
  dsimp only at step
  rw [stamp, ite_eq_left space] at step
  split at step
  next later =>
    obtain ⟨out, send, wrote⟩ := step
    exact ⟨_, _, _, send, by simp only [full, later, ↓reduceIte]; exact ⟨inc, trivial, wrote⟩⟩
  next early =>
    exact ⟨_, _, _, step, by simp only [full, early, ↓reduceIte]; exact ⟨inc, trivial, trivial⟩⟩

end StageProof
