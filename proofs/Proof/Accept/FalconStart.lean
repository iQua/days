import Proof.Accept.FalconInitial
import Proof.Falcon.First

/-!
# An accepted pair of Falcon that has sent nothing

`FalconProof.start_ran` says what a successful `validate::falcon::start` has found. This file concludes `Passed`, and with it all that the
history of the pair starts from. A pair that has already sent in a saved image is not the subject of this file. Its history is not in the image.
-/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.event FalconSpec FalconProof
open CardProof (pacerOf)

variable {s new : falcon.FalconSender} {r : falcon.FalconReceiver} {g : FlowGeneratorState} {h : FalconHandle} {stop : U64} {hops : U32}
  {waits : Bool} {plb : Option PlbSpec.Config}

/-! `run` is the call of `flow` that has returned, and `silent` says that the pair has sent nothing. `kind` is how the caller of `flow` gets the
handle. The parameters of PLB have their own check (`moves`). -/

/-- **The parameters of every accepted pair are valid**, also of one that has sent. -/
theorem start_valid (run : validate.falcon.start (stop, hops, waits) g h s r = ok (.Ok new)) (moves : plb.all PlbSpec.Config.valid = true) :
    TxConfig (configOf s.control s.config plb) ∧ RxConfig (configOf s.control s.config plb) ∧ stop.val ≤ SwiftSpec.maxSwiftTimeNs := by
  obtain ⟨sound, checked, -⟩ := start_ran run
  have swift := (SwiftProof.validate_sender_config_sound s.control hops stop sound).1
  obtain ⟨x, call, is⟩ := success (check_config_spec (c := configOf s.control s.config plb) rfl swift moves (params ..))
  obtain rfl := CardProof.same (checked.symm.trans call)
  obtain ⟨valid, time⟩ := is.mp rfl
  refine ⟨valid_tx valid, valid_rx valid time, ?_⟩
  unfold SwiftSpec.validSenderConfig at swift
  simp only [Bool.and_eq_true, decide_eq_true_eq] at swift
  tauto

/-- **An accepted pair that has sent nothing satisfies `Passed`.** -/
theorem start_passed (run : validate.falcon.start (stop, hops, waits) g h s r = ok (.Ok new)) (silent : s.window.next = 0#u64)
    (kind : g.kind = .Falcon h) (moves : plb.all PlbSpec.Config.valid = true) : Passed g h s s.control hops stop plb := by
  obtain ⟨sound, checked, made, -, first⟩ := start_ran run
  obtain ⟨same, fresh, -, packets, bytes, outstanding, unacknowledged, timer, -⟩ := first silent
  obtain ⟨tx, -, -⟩ := start_valid run moves
  have base : s.window.base = 0#u64 := by
    have := congrArg (·.window.base) (new_sender_ran made)
    rw [same]; exact this
  obtain ⟨n, sent, value⟩ := SelectiveProof.frontier_bytes_refines s.control.mtu_bytes s.control.total_bytes 0#u64 tx.mtu
  have none_ : n = 0#u64 := UScalar.eq_of_val_eq (by rw [value]; simp [SelectiveSpec.frontierBytes])
  subst none_
  exact ⟨kind, sound, checked, moves, by rw [← same] at made; exact made, fresh, by rw [packets, silent], by rw [silent, bytes]; exact sent,
    ⟨0#u64, by unfold falcon.acknowledged_bytes; rw [base]; exact sent, by rw [bytes, outstanding]; simp⟩,
    by rw [unacknowledged, outstanding], fun _ => timer⟩

/-- **A pair that may send.** It stands for the sender of the specification that has sent nothing, with the pacer that its generator shows.
This holds for the first image and for each later cut before the first frame. -/
theorem start_known (run : validate.falcon.start (stop, hops, false) g h s r = ok (.Ok new)) (silent : s.window.next = 0#u64)
    (kind : g.kind = .Falcon h) (moves : plb.all PlbSpec.Config.valid = true) :
    ∃ k, Known 0 stop.val 0 g h s (configOf s.control s.config plb) k
      { FalconSpec.Sender.init (configOf s.control s.config plb) 0 stop.val true with
        pacer := pacerOf false g.next_emission h.pacer_armed } := by
  have passed := start_passed run silent kind moves
  obtain ⟨-, -, -, -, first⟩ := start_ran run
  obtain ⟨-, -, -, -, -, -, -, -, status⟩ := first silent
  obtain ⟨n, asked, status⟩ := status rfl
  obtain ⟨tx, -, early, some_⟩ := passed.valid
  obtain ⟨⟨k, sends⟩, packets, bytes, outstanding, timer⟩ := passed.first
  have sends := sends.pace (pacerOf false g.next_emission h.pacer_armed)
  obtain ⟨n', again, is⟩ := need_refines sends tx
  obtain rfl := CardProof.same (asked.symm.trans again)
  have kept := (CardProof.status_spec status).1
  rw [is] at kept
  have goes : need (configOf s.control s.config plb) { FalconSpec.Sender.init (configOf s.control s.config plb) 0 stop.val true with
      pacer := pacerOf false g.next_emission h.pacer_armed } ≠ .exhausted := by
    have : ∀ (m : FalconSpec.Sender) p, need (configOf s.control s.config plb) { m with pacer := p } = need _ m := fun _ _ => rfl
    rw [this]
    rcases first_need some_ 0 stop.val true with e | e <;> rw [e] <;> simp
  refine ⟨k, ⟨kind, sends, by simp [goes], kept, packets, ?_, ?_, passed.unacknowledged,
    by rw [timer]; simp [pendingNs, dueNs, FalconSpec.Sender.init, tlpDueNs, earliest]⟩, tx, early, Nat.le_refl _⟩
  · rw [bytes]; simp [bytesBelow, FalconSpec.Sender.next, FalconSpec.Sender.init]
  · rw [outstanding]; simp [bytesBelow, FalconSpec.Sender.next, FalconSpec.Sender.init]

/-- **The first image.** The compiler sets the first tick if it is within the run. Else the sender is stopped. Then the state is that of the
specification for a sender that starts at this time. -/
theorem start_first (run : validate.falcon.start (stop, hops, false) g h s r = ok (.Ok new)) (silent : s.window.next = 0#u64)
    (kind : g.kind = .Falcon h) (moves : plb.all PlbSpec.Config.valid = true)
    (tick : if g.next_emission.departure_time_ns.val ≤ stop.val then h.pacer_armed = true
      else h.pacer_armed = false ∧ g.next_emission.status = .Stopped) :
    ∃ k, Known 0 stop.val 0 g h s (configOf s.control s.config plb) k
      (FalconSpec.Sender.init (configOf s.control s.config plb) g.next_emission.departure_time_ns.val stop.val false) := by
  obtain ⟨k, known⟩ := start_known run silent kind moves
  refine ⟨k, ?_⟩
  have same : FalconSpec.Sender.init (configOf s.control s.config plb) g.next_emission.departure_time_ns.val stop.val false =
      { FalconSpec.Sender.init (configOf s.control s.config plb) 0 stop.val true with
        pacer := pacerOf false g.next_emission h.pacer_armed } := by
    unfold FalconSpec.Sender.init pacerOf
    split at tick
    · rename_i within; simp [tick, within]
    · rename_i late; simp [tick.1, tick.2, late]
  rw [same]; exact known

/-- **A stage that waits** for its release. `Dormant.starts` is its start. -/
theorem start_dormant (run : validate.falcon.start (stop, hops, true) g h s r = ok (.Ok new)) (kind : g.kind = .Falcon h)
    (moves : plb.all PlbSpec.Config.valid = true) :
    h.pacer_armed = false ∧ ∃ k, Dormant g h s (configOf s.control s.config plb) k stop.val := by
  obtain ⟨-, -, -, stage, -⟩ := start_ran run
  obtain ⟨silent, idle⟩ := stage rfl
  exact ⟨idle, (start_passed run silent kind moves).dormant⟩

/-- **The receiver** of a pair that has sent nothing. -/
theorem start_hears (run : validate.falcon.start (stop, hops, waits) g h s r = ok (.Ok new)) (silent : s.window.next = 0#u64)
    (kind : g.kind = .Falcon h) (moves : plb.all PlbSpec.Config.valid = true) :
    Hears 0 stop.val r (configOf s.control s.config plb) FalconSpec.Receiver.init none := by
  obtain ⟨-, -, -, -, first⟩ := start_ran run
  exact ((start_passed run silent kind moves).hears (first silent).2.2.1).1

end DispatchProof.OnSpec.Falcon
