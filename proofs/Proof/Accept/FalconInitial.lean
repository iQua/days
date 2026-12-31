import Proof.Card.Status
import Proof.Dispatch.OnSpec.FalconHistory
import Proof.Swift.Validate

/-!
# The first state of a pair of Falcon

`Passed` lists what holds of a pair that has sent nothing. It gives the first state of the history: `Known` for a pair that starts at
once, `Dormant` for a stage that waits, and `Hears` for the receiver. `start_passed` in [FalconStart](FalconStart.lean) proves `Passed` for
each pair of an accepted image that has sent nothing.
-/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.event FalconSpec FalconProof
open CardProof (needOf pacerOf Kept ran)

variable {g : FlowGeneratorState} {h : FalconHandle} {s : falcon.FalconSender} {r : falcon.FalconReceiver}

/-- The configuration that a sender carries. PLB is no part of the sender, so it comes from the flow. -/
def configOf (q : SwiftGenerator) (f : falcon.FalconConfig) (plb : Option PlbSpec.Config) : Config where
  swift := SwiftProof.senderConfigOf q
  firstFcwndQ16 := f.first_fcwnd_q16.val
  firstNcwndQ16 := f.first_ncwnd_q16.val
  plb := plb
  recovery := match f.recovery with | .Distance => .distance | .RackTlp => .rackTlp
  oooThreshold := f.ooo_threshold.val
  rackFactorQ16 := f.rack_factor_q16.val
  tlpFactorQ16 := f.tlp_factor_q16.val
  minTlpPtoNs := f.min_tlp_ns.val
  txWindow := f.tx_window.val
  rxWindow := f.rx_window.val
  arThresholdQ16 := f.ar_threshold_q16.val
  arRate := f.ar_rate.val
  ackTimeoutNs := f.ack_timeout_ns.val
  maxTimeouts := f.max_timeouts.val
  maxEarly := f.max_early.val
  rxPackets := f.rx_packets.val
  rxBytes := f.rx_bytes.val
  rxServiceBps := f.rx_service_bps.val

theorem params (q : SwiftGenerator) (f : falcon.FalconConfig) (plb : Option PlbSpec.Config) : Params f (configOf q f plb) := by
  constructor
  case recovery => cases is : f.recovery <;> simp [configOf, is]
  all_goals rfl

/-- **What holds of a pair that has sent nothing.** `q` is what `new_sender` got for the controller. -/
structure Passed (g : FlowGeneratorState) (h : FalconHandle) (s : falcon.FalconSender) (q : SwiftGenerator) (hops : U32) (stop : U64)
    (plb : Option PlbSpec.Config) : Prop where
  kind : g.kind = .Falcon h
  /-- `validate_sender_config`. -/
  sound : RustSwift.validate.swift.validate_sender_config q hops stop = ok (.Ok ())
  /-- `falcon::check_config`. -/
  checked : falcon.check_config q s.config = ok (.Ok ())
  /-- The parameters of PLB have their own check. -/
  moves : plb.all PlbSpec.Config.valid = true
  /-- The sender is that of the start. -/
  made : falcon.new_sender q s.config = ok s
  fresh : Fresh q
  /-- The counts of the start. -/
  packets : g.packets_emitted = s.window.next
  bytes : roce_selective.frontier_bytes q.mtu_bytes q.total_bytes s.window.next = ok g.bytes_emitted
  outstanding : ∃ done, falcon.acknowledged_bytes s = ok done ∧ g.bytes_emitted.val = done.val + g.feedback.outstanding_bytes.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes
  /-- The comparison of the pending timeout with `due_ns`, for a sender whose timers do not run. -/
  timer : falcon.due_ns s = ok none → h.timer_ns = none

variable {q : SwiftGenerator} {hops : U32} {stop : U64} {plb : Option PlbSpec.Config}

theorem Passed.valid (passed : Passed g h s q hops stop plb) :
    TxConfig (configOf q s.config plb) ∧ RxConfig (configOf q s.config plb) ∧ stop.val ≤ SwiftSpec.maxSwiftTimeNs ∧
      0 < (configOf q s.config plb).packets := by
  have swift := (SwiftProof.validate_sender_config_sound q hops stop passed.sound).1
  obtain ⟨x, run, is⟩ := success (check_config_spec (c := configOf q s.config plb) rfl swift passed.moves (params ..))
  obtain rfl := CardProof.same (passed.checked.symm.trans run)
  obtain ⟨valid, time⟩ := is.mp rfl
  have rx := valid_rx valid time
  refine ⟨valid_tx valid, rx, ?_, rx.packets.1⟩
  unfold SwiftSpec.validSenderConfig at swift
  simp only [Bool.and_eq_true, decide_eq_true_eq] at swift
  tauto

/-- What all first states share. -/
theorem Passed.first (passed : Passed g h s q hops stop plb) :
    (∃ k, Sends 0 s (configOf q s.config plb) k (FalconSpec.Sender.init (configOf q s.config plb) 0 stop.val true)) ∧
      g.packets_emitted.val = 0 ∧ g.bytes_emitted.val = 0 ∧ g.feedback.outstanding_bytes.val = 0 ∧ h.timer_ns = none := by
  obtain ⟨tx, -, -, -⟩ := passed.valid
  obtain ⟨x, run, k, sends⟩ := success (new_sender_spec (c := configOf q s.config plb) rfl (params ..) tx passed.fresh 0 stop.val true)
  obtain rfl := CardProof.same (passed.made.symm.trans run)
  have next : s.window.next.val = 0 := sends.window.nextEq
  have bytes : g.bytes_emitted.val = 0 := by
    obtain ⟨n, run, value⟩ := SelectiveProof.frontier_bytes_refines q.mtu_bytes q.total_bytes s.window.next tx.mtu
    obtain rfl := CardProof.same (passed.bytes.symm.trans run)
    rw [value, next]; simp [SelectiveSpec.frontierBytes]
  obtain ⟨done, -, sum⟩ := passed.outstanding
  refine ⟨⟨k, sends⟩, by rw [passed.packets]; exact next, bytes, by omega, passed.timer ?_⟩
  obtain ⟨o, run, value⟩ := success (due_ns_spec sends)
  have none_ : dueNs (configOf q s.config plb) (FalconSpec.Sender.init (configOf q s.config plb) 0 stop.val true) = none := by
    simp [dueNs, FalconSpec.Sender.init, tlpDueNs, earliest]
  rw [none_] at value
  rw [run]
  cases o with
  | none => rfl
  | some _ => cases value

/-- **A pair that starts at once.** `status` is `validate::card::status` with `falcon::need`. Its first tick is the one that the
generator shows. -/
theorem Passed.known {n : scalar.card.Need} (passed : Passed g h s q hops stop plb) (asked : falcon.need s = ok n)
    (status : validate.card.status g.next_emission h.pacer_armed n stop = ok (.Ok ())) (armed : h.pacer_armed = true)
    (start : g.next_emission.departure_time_ns.val ≤ stop.val) :
    ∃ k, Known 0 stop.val 0 g h s (configOf q s.config plb) k
      (FalconSpec.Sender.init (configOf q s.config plb) g.next_emission.departure_time_ns.val stop.val false) := by
  obtain ⟨tx, -, early, some_⟩ := passed.valid
  obtain ⟨⟨k, sends⟩, packets, bytes, outstanding, timer⟩ := passed.first
  have sends : Sends 0 s (configOf q s.config plb) k
      (FalconSpec.Sender.init (configOf q s.config plb) g.next_emission.departure_time_ns.val stop.val false) := sends.pace _
  obtain ⟨n', again, is⟩ := need_refines sends tx
  obtain rfl := CardProof.same (asked.symm.trans again)
  have kept := (CardProof.status_spec status).1
  rw [is] at kept
  refine ⟨k, ⟨passed.kind, sends, ?_, kept, packets, ?_, ?_, passed.unacknowledged, 
    by rw [timer]; simp [pendingNs, dueNs, FalconSpec.Sender.init, tlpDueNs, earliest]⟩, tx, early, Nat.le_refl _⟩
  · rw [armed]
    simp [FalconSpec.Sender.init, start, pacerOf]
  · rw [bytes]; simp [bytesBelow, FalconSpec.Sender.next, FalconSpec.Sender.init]
  · rw [outstanding]; simp [bytesBelow, FalconSpec.Sender.next, FalconSpec.Sender.init]

/-- **A stage that waits.** `Dormant.starts` is its start. -/
theorem Passed.dormant (passed : Passed g h s q hops stop plb) : ∃ k, Dormant g h s (configOf q s.config plb) k stop.val := by
  obtain ⟨⟨k, sends⟩, packets, bytes, outstanding, timer⟩ := passed.first
  exact ⟨k, passed.kind, sends, packets, bytes, outstanding, passed.unacknowledged, timer⟩

/-- **The receiver** of both. -/
theorem Passed.hears {token : PayloadId} (passed : Passed g h s q hops stop plb) (made : falcon.new_receiver q s.config token = ok r) :
    Hears 0 stop.val r (configOf q s.config plb) FalconSpec.Receiver.init none ∧ r.ack_timer_payload = token := by
  obtain ⟨-, rx, early, -⟩ := passed.valid
  obtain ⟨x, run, is, timer⟩ := success (new_receiver_spec (c := configOf q s.config plb) rfl (params ..) rx token)
  obtain rfl := CardProof.same (made.symm.trans run)
  exact ⟨Hears.start is rx early (congrArg Prod.snd timer), congrArg Prod.fst timer⟩

end DispatchProof.OnSpec.Falcon
