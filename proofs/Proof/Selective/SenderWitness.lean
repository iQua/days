import Proof.Selective.Start
import Proof.Dispatch.SmallImage

/-! # One transfer that meets the premises of the sender theorems

A transfer of three packets of 1,000 bytes at 1 Gbit/s, with one tick of 8 us for each packet. The
shipped functions run on it, and each theorem applies to its run: the release of the stage, the
first tick, an acknowledgment, a NACK, a timeout at the retry limit, and a resume. -/

namespace SelectiveProof.SenderWitness

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce_selective RustTime.scalar RustTime.scalar.selective
open SelectiveSpec SelectiveProof
open PfcControl.Grid (senderConfig)

abbrev pacer : RocePacer where
  first_pacing_time_ns := 0#u64
  pacing_interval_ns := 8000#u64
  mtu_bytes := 1000#u64
  total_bytes := 3000#u64
  credit_quanta := 0#u128

abbrev controller : dcqcn.DcqcnController where
  config :=
    { initial_rate_bps := 1000000000#u64
      minimum_rate_bps := 10000000#u64
      maximum_rate_bps := 1000000000#u64
      additive_rate_bps := 250000000#u64
      hyper_rate_bps := 250000000#u64
      g_q63 := 4611686018427387904#u64
      alpha_interval_ns := 1000#u64
      decrease_interval_ns := 1000#u64
      increase_interval_ns := 5000#u64
      fast_recovery_steps := 1#u32
      clamp_target_rate := false }
  alpha_q63 := 9223372036854775808#u64
  current_rate_bps := 1000000000#u64
  target_rate_bps := 1000000000#u64
  next_alpha_ns := 0#u64
  next_decrease_ns := 0#u64
  next_increase_ns := 0#u64
  stage := 0#u32
  armed := false
  alpha_pending := false
  decrease_pending := false
  increase_armed := false

abbrev r0 : RoceGenerator where
  pacer := pacer
  controller := controller
  pacing_timer_payload := 7#u64
  next_psn := 0#u64
  snd_una := 0#u64
  rto_deadline_ns := 0#u64
  rto_ns := 100000#u64
  window_bytes := 0#u64
  pacer_armed := false
  variable_window := false
  window_parked := false
  congestion_control := .Dcqcn

/-- One word of a bitmap. -/
abbrev word (n : U64) : Slice U64 := Slice.from [n] (by scalar_tac)

abbrev s0 : RoceSelectiveSenderState where
  flow := 0#u64
  reorder_packets := 8#u32
  retry_limit := 3#u32
  una_ord := 0#u64
  high_ord := 0#u64
  acked := word 0#u64
  pending_repairs := word 0#u64
  pending_repair_count := 0#u32
  repair_cursor := 0#u64
  timer_generation := 0#u64
  active_timer_generation := 0#u64
  retry_count := 0#u32
  exhausted := false
  first_send_time_ns := none

abbrev generatorOf (r : RoceGenerator) (packets outstanding time : U64) (status : GeneratorStatus) : FlowGeneratorState where
  flow := 0#u64
  packets_emitted := packets
  bytes_emitted := r.next_psn
  next_emission := { status, departure_time_ns := time, payload := 7#u64 }
  rng_state := 0#u64
  feedback := { arrivals := 0#u64, outstanding_bytes := outstanding, unacknowledged_bytes := outstanding }
  kind := .Roce r

theorem run_bind {α β : Type} {x : Result α} {f : α → Result β} {v : α} {y : Result β} (first : x = ok v)
    (rest : f v = y) : (do let w ← x; f w) = y := by
  rw [first, bind_ok, rest]

/-! The machine word has no fixed size in the proof, so three facts about it are lemmas. -/

theorem counted {w : Slice U64} (one : w.length = 1) : lift (UScalar.cast .U64 (Slice.len w)) = ok 1#u64 := by
  simp only [lift]
  congr 1
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq, one]

theorem first_word {i : U64} (zero : i.val = 0) : lift (UScalar.cast .Usize i) = ok 0#usize := by
  simp only [lift]
  congr 1
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq, zero]

theorem next_word : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
  obtain ⟨n, run, value⟩ := Protocols.success (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  rw [run, UScalar.eq_of_val_eq (show n.val = (1#usize).val by simpa using value)]

section
open Lean Elab Tactic Meta

/-- Reduce the left side of an equation between two results to its next call. -/
elab "advance" : tactic => liftMetaTactic1 fun goal => do
  let some (t, l, r) := (← instantiateMVars (← goal.getType)).eq? | throwError "not an equation"
  unless t.isAppOf ``Result do throwError "not a call"
  if l.isAppOf ``Result.ok then throwError "the last call has returned"
  let l' ← whnfD l
  if l == l' then throwError "no progress"
  goal.change (← mkEq l' r)

/-- Evaluate shipped code on constants, call by call. The listed facts give the results of some calls. -/
macro "evaluate" "[" facts:ident,* "]" : tactic => do
  let known ← facts.getElems.mapM fun f => `(tactic| with_reducible apply $f)
  `(tactic| repeat' first
    | first $[| $known:tactic]*
    | with_reducible rfl
    | (with_reducible apply run_bind)
    | advance
    | rw [ring_clear_range_loop1]
    | rw [ring_close_prefix_loop]
    | rw [ring_find_first_set_loop]
    | rw [exhaust_selective_sender_loop]
    | rw [bitmap_popcount_loop]
    | exact rfl)
end

attribute [local irreducible] Aeneas.Std.bind
unseal MAX_REORDER_PACKETS MIN_SELECTIVE_ACK_SIZE_BYTES
set_option maxHeartbeats 4000000

abbrev tickAt (t : U64) : event.Event where
  key := { time_ns := t, phase := 1#u16, origin_node := 3#u64, origin_seq := 0#u64 }
  target := 3#u64
  kind := .PacingTimer
  payload := 7#u64

/-! ## Release -/

abbrev g0 := generatorOf r0 0#u64 0#u64 0#u64 .Blocked
abbrev r1 : RoceGenerator := {r0 with pacer := {pacer with first_pacing_time_ns := 5000#u64}, pacer_armed := true}
abbrev g1 := generatorOf r1 0#u64 0#u64 5000#u64 .Scheduled

theorem released : scalar.stage.start_roce g0 3#u64 5000#u64 =
    ok (some { target := 3#u64, kind := .PacingTimer, payload := 7#u64, time_ns := 5000#u64 }, g1) := by
  evaluate [counted, first_word]

theorem release_status : selective_armed_status r1 s0 = ok .Scheduled := by
  evaluate [counted, first_word]

/-! ## The first tick -/

/-- The sender takes its tick. -/
abbrev used : RoceGenerator := {r1 with pacer_armed := false}
abbrev r2 : RoceGenerator := {r1 with next_psn := 1000#u64, rto_deadline_ns := 105000#u64}
abbrev g2 := generatorOf r2 1#u64 1000#u64 13000#u64 .Scheduled
abbrev s2 : RoceSelectiveSenderState := {s0 with
  high_ord := 1#u64, timer_generation := 1#u64, active_timer_generation := 1#u64
  first_send_time_ns := some 5000#u64}

theorem first_tick : pace (BuiltinFnOnce Unit (core.result.Result U8 ExecutionError)) g1 used s0 1#u64 0#u64 3#u64
    8#u64 (tickAt 5000#u64) 0#u64 1000000#u64 none (fun _ => ok (.Ok 0#u8)) =
    ok (.Ok { emission := some { psn := 0#u64, bytes := 1000#u64, retransmission := false, payload := 11#u64 }
              tick_ns := some 13000#u64, timer_ns := some 105000#u64, record := none },
      g2, r2, s2, 2#u64, 1#u64) := by
  evaluate [counted, first_word]


/-! ## The second tick -/

abbrev r3 : RoceGenerator := {r2 with next_psn := 2000#u64}
abbrev g3 := generatorOf r3 2#u64 2000#u64 21000#u64 .Scheduled
abbrev s3 : RoceSelectiveSenderState := {s2 with high_ord := 2#u64}

theorem second_tick : pace (BuiltinFnOnce Unit (core.result.Result U8 ExecutionError)) g2 {r2 with pacer_armed := false}
    s2 2#u64 1#u64 3#u64 8#u64 (tickAt 13000#u64) 0#u64 1000000#u64 none (fun _ => ok (.Ok 0#u8)) =
    ok (.Ok { emission := some { psn := 1000#u64, bytes := 1000#u64, retransmission := false, payload := 19#u64 }
              tick_ns := some 21000#u64, timer_ns := none, record := none },
      g3, r3, s3, 3#u64, 2#u64) := by
  evaluate [counted, first_word]

/-! ## The reactions, with two packets in flight -/

abbrev replyPacket (kind : PacketKind) : PacketDescriptor where
  id := 4#u64
  flow := 0#u64
  size_bytes := 64#u64
  ecn_marked := false
  kind := kind

/-- The receiver has the first packet. -/
abbrev firstAck : RoceSelectiveAckHeader where
  acknowledgment := 1000#u64
  sack_bitmap := 0#u64
  trigger_offset := (-1)#i32
  sack_offset := 0#u16
  ce_echo := false

/-- No bit of the bitmap is set, so the prefix of the first packet takes none away. -/
theorem cleared {w : Slice U64} {a b : U64} (empty : w = word 0#u64) (low : a = 0#u64) (high : b = 1#u64) :
    ring_clear_range w a b = ok (0#u32, word 0#u64) := by
  subst empty low high
  evaluate [counted, first_word]

theorem no_ones {x : U64} (none : x = 0#u64) : cto64 x = ok 0#u32 := by
  subst none
  evaluate []

theorem closed {w : Slice U64} {a b : U64} (empty : w = word 0#u64) (low : a = 1#u64) (high : b = 2#u64) :
    ring_close_prefix w a b = ok (1#u64, word 0#u64) := by
  subst empty low high
  unfold ring_close_prefix
  apply run_bind (v := false) (by rfl)
  refine (ite_eq_right (by decide)).trans ?_
  apply run_bind (counted rfl)
  rw [ring_close_prefix_loop]
  refine (ite_eq_right (by decide)).trans ?_
  refine (ite_eq_left (by decide)).trans ?_
  apply run_bind (v := 1#u64) (by rfl)
  apply run_bind (v := 1#u32) (by rfl)
  iterate 2 apply run_bind (v := 0#u64) (by rfl)
  apply run_bind (first_word rfl)
  apply run_bind (v := 0#u64) (by rfl)
  apply run_bind (v := 0#u64) (by rfl)
  apply run_bind (v := 1#u64) (by rfl)
  apply run_bind (v := 1#u64) (by rfl)
  apply run_bind (v := 63#u64) (by rfl)
  apply run_bind (v := 1#u64) (by rfl)
  apply run_bind (no_ones rfl)
  apply run_bind (v := 0#u64) (by rfl)
  apply run_bind (v := 0#u64) (by rfl)
  refine (ite_eq_left (by decide)).trans ?_
  rw [ring_close_prefix_loop]
  rfl

theorem acknowledged : ∃ o g r s, feedback_ack g3 r3 s3 3#u64 (tickAt 14000#u64)
      (replyPacket (.RoceSelectiveAck firstAck)) firstAck 0#u8 1000000#u64 false false = ok (.Ok o, g, r, s) ∧
    s.una_ord = 1#u64 ∧ o.timers.superseded_ns = some 105000#u64 ∧ o.timers.timer_ns = some 114000#u64 := by
  iterate 4 apply Exists.intro
  apply And.intro
  · evaluate [cleared, closed]
  · exact ⟨rfl, rfl, rfl⟩

/-- The switch dropped the first packet. -/
abbrev firstNack : RoceAckHeader where
  acknowledgment := 0#u64
  echoed_sent_time_ns := 5000#u64
  acknowledged_bytes := 0#u32
  ce_echo := false

theorem rejected : ∃ o g r s, feedback_nack g3 r3 s3 3#u64 (tickAt 14000#u64) (replyPacket (.RoceNack firstNack))
      firstNack 0#u8 1000000#u64 false = ok (.Ok o, g, r, s) ∧
    s.pending_repair_count = 1#u32 ∧ s.retry_count = 1#u32 ∧ o.timers.timer_ns = some 114000#u64 := by
  iterate 4 apply Exists.intro
  apply And.intro
  · evaluate [counted, first_word]
  · exact ⟨rfl, rfl, rfl⟩

/-- A pause of the link has stopped the third tick. -/
abbrev r4 : RoceGenerator := {r3 with pacer_armed := false}
abbrev g4 := generatorOf r4 2#u64 2000#u64 21000#u64 .Blocked

theorem pushed {α : Type} (x : α) : alloc.vec.Vec.push (alloc.vec.Vec.new α) x =
    ok (alloc.vec.Vec.from [x] (by scalar_tac)) := by
  obtain ⟨v, run, value⟩ := Protocols.success (alloc.vec.Vec.push_spec (alloc.vec.Vec.new α) x (by simp; scalar_tac))
  rw [run]
  obtain ⟨list⟩ := v
  exact congrArg (fun l => ok (alloc.vec.Vec.mk l)) ((Slice.eq_iff list (Slice.from [x] _)).mpr
    (value.trans (by simp)))

theorem no_bits {w : Slice U64} (empty : w = word 0#u64) : bitmap_popcount w = ok 0#u32 := by
  subst empty
  evaluate [next_word]

theorem resumed : ∃ o g records, resume_one (BuiltinFn event.FlowId (core.result.Result U8 ExecutionError))
      (tickAt 30000#u64) 1000000#u64 g4 s3 (fun _ => ok (.Ok 0#u8)) (alloc.vec.Vec.new _) =
        ok (.Ok o, g, records) ∧ o = some (7#u64, 37000#u64) := by
  iterate 3 apply Exists.intro
  apply And.intro
  · evaluate [pushed, no_bits]
  · rfl

/-- The same sender after three timeouts, at the retry limit. -/
abbrev s5 : RoceSelectiveSenderState := {s3 with retry_count := 3#u32}


theorem bounded : lift (core.num.U64.saturating_add (tickAt 105000#u64).key.time_ns 1#u64) = ok 105001#u64 := by
  simp only [lift]
  congr 1
  simp only [core.num.U64.saturating_add, UScalar.saturating_add]
  rw [Nat.min_eq_right (by scalar_tac)]
  rfl

theorem timed_out : ∃ o g r s, scalar.selective.timeout g4 r4 s5 3#u64 (tickAt 105000#u64) 0#u64 0#u8 1000000#u64
      false = ok (.Ok (some o), g, r, s) ∧ s.exhausted = true ∧ g.next_emission.status = .Stopped := by
  iterate 4 apply Exists.intro
  apply And.intro
  · evaluate [next_word, bounded]
  · exact ⟨rfl, rfl⟩

/-! ## The premises of the theorems -/

theorem ready {r : RoceGenerator} (same : r.controller = controller) (on : r.congestion_control = .Dcqcn) :
    RoceProof.Ready r := by
  obtain ⟨p, d, a, b, c, e, f, w, h, i, j, k⟩ := r
  simp only at same on
  subst same on
  have low : controller.alpha_q63.val ≤ LeanGuard.Days.Dcqcn.alphaOne := by decide
  exact ⟨rfl, low, fun _ => rfl, fun off => absurd off (by simp [RoceProof.enabled, senderConfig])⟩

theorem empty_ring {lo hi : Nat} (order : lo ≤ hi) (span : hi - lo ≤ 64) : RingInv (word 0#u64) lo hi := by
  refine ⟨by decide, by decide, order, span, fun w low b small set => ?_⟩
  exact absurd set (by
    have : ∀ w < (word 0#u64).length, ∀ b < 64, sliceBit (word 0#u64) w b ≠ true := by decide +kernel
    exact this w low b small)

theorem live {r : RoceGenerator} {s : RoceSelectiveSenderState} {packets outstanding time : U64} {status : GeneratorStatus}
    (facts : Facts (generatorOf r packets outstanding time status) r s)
    (same : r.controller = controller) (on : r.congestion_control = .Dcqcn) (open' : r.window_parked = false)
    (idle : s.pending_repair_count.val = 0) : Live (generatorOf r packets outstanding time status) r s :=
  ⟨⟨facts_iff.mpr facts, no_repairs (facts_iff.mpr facts) idle, fun waits => absurd waits (by simp [open'])⟩,
    ready same on⟩

/-- The checks of the validator on a sender of this transfer. -/
local macro "check_facts" : tactic => `(tactic| exact
  { mtu := by decide, total := by decide, rto := by decide, reorder := by decide, reorderMax := by decide
    retry := by decide, ackedWords := by decide, repairWords := by decide, order := by decide, high := by decide
    span := by decide, una := by decide, next := by decide, bytes := by decide, packets := by decide
    ackedRing := empty_ring (by decide) (by decide), repairRing := empty_ring (by decide) (by decide)
    apart := ⟨rfl, by decide +kernel⟩, count := by decide +kernel
    cursorLow := by decide, cursorHigh := by decide, cursorIdle := fun _ => rfl, retries := by decide
    ended := fun dead => absurd dead (by decide), timer := by decide, generation := by decide, first := by decide
    rate := by decide })

theorem live0 : Live g0 r0 s0 := live (by check_facts) rfl rfl rfl rfl
theorem live3 : Live g3 r3 s3 := live (by check_facts) rfl rfl rfl rfl
theorem live4 : Live g4 r4 s3 := live (by check_facts) rfl rfl rfl rfl
theorem live5 : Live g4 r4 s5 := live (by check_facts) rfl rfl rfl rfl

theorem waits0 : Waits g0 r0 s0 64 where
  live := live0
  view := by decide +kernel
  fresh := rfl
  unparked := rfl

/-! ## The theorems apply -/

/-- The release gives the initial sender of the specification at 5,000 ns. -/
theorem release_applies :
    selectiveSenderState g1 r1 s0 = initialSender (selectiveConfig r0 s0 64) 5000 false ∧ Live g1 r1 s0 :=
  (stage_start_refines waits0 rfl rfl released release_status).2.2

/-- The tick that arrives at the released sender. -/
theorem live1 : Live g1 used s0 := (release_applies.2.arrived rfl).1

/-- The first tick sends the first packet and arms the timer, as the specification says. -/
theorem pace_applies :
    let out := onTick (selectiveConfig used s0 64) (rate used) 5000 (due used) true (selectiveSenderState g1 used s0)
    selectiveSenderState g2 r2 s2 = out.state ∧ out.emission.isSome = true ∧
      out.timerChange.armedDeadlineNs = some 105000 ∧ Live g2 r2 s2 := by
  have h := pace_refines 64 live1.valid rfl rfl first_tick
  exact ⟨h.state, (congrArg Option.isSome h.packet).symm, h.timer.symm, h.live live1.ready⟩

theorem ack_applies : ∃ b due within out, onAck (selectiveConfig r3 s3 64) b 14000 due (ackOf r3 firstAck) within
    (floor g3 r3) (selectiveSenderState g3 r3 s3) = some out ∧ out.state.unaOrd = 1 := by
  obtain ⟨o, g, r, s, run, una, -⟩ := acknowledged
  obtain ⟨within, out, spec, reacted, -⟩ := ack_refines 64 live3 run
  exact ⟨_, _, within, out, spec, by rw [← reacted.state]; exact congrArg UScalar.val una⟩

theorem nack_applies : ∃ b due within out, onNack (selectiveConfig r3 s3 64) b 14000 due (nackOf r3 firstNack) within
    (floor g3 r3) (selectiveSenderState g3 r3 s3) = some out ∧ out.state.retryCount = 1 := by
  obtain ⟨o, g, r, s, run, -, retry, -⟩ := rejected
  obtain ⟨within, out, spec, reacted, -⟩ := nack_refines 64 live3 run
  exact ⟨_, _, within, out, spec, by rw [← reacted.state]; exact congrArg UScalar.val retry⟩

theorem resume_applies : ∃ b within, (onResume (selectiveConfig r4 s3 64) b 30000 within
    (selectiveSenderState g4 r4 s3)).state.nextTickNs = some 37000 := by
  obtain ⟨o, g, records, run, tick⟩ := resumed
  obtain ⟨r, t, within, reacted, same, -⟩ := resume_refines 64 live4 rfl run
  have due : t.map UScalar.val = some 37000 := by
    rw [tick] at same
    cases t with
    | none => cases same
    | some q => exact congrArg some (congrArg (fun p => p.2.val) (Option.some.inj same)).symm
  have armed := reacted.tick
  rw [due, armedTick] at armed
  split at armed
  · exact ⟨rate r, within, armed.symm⟩
  · cases armed

theorem timeout_applies : ∃ b within, (onTimeout (selectiveConfig r4 s5 64) b 105000 1 within
    (selectiveSenderState g4 r4 s5)).state.exhausted = true := by
  obtain ⟨o, g, r, s, run, dead, -⟩ := timed_out
  obtain ⟨-, -, within, reacted, -⟩ := timeout_refines 64 live5 run
  exact ⟨_, within, (congrArg SelectiveSenderState.exhausted reacted.state).symm.trans dead⟩

/-! ## The start of the image -/

abbrev peer0 : RoceSelectiveReceiverState where
  flow := 0#u64
  total_bytes := 3000#u64
  mtu_bytes := 1000#u64
  reorder_packets := 8#u32
  ack_size_bytes := 64#u64
  expected_ord := 0#u64
  expected_psn := 0#u64
  high_ord := 0#u64
  received := word 0#u64

abbrev token0 : PacketDescriptor where
  id := 7#u64
  flow := 0#u64
  size_bytes := 0#u64
  ecn_marked := false
  kind := .RocePacingTimer

theorem one_word {n : U32} (eight : n = 8#u32) : bitmap_words n = ok 1#usize := by
  subst eight
  obtain ⟨w, run, value⟩ := bitmap_words_refines 8#u32 (by decide)
  rw [run, UScalar.eq_of_val_eq (show w.val = (1#usize).val from value)]

theorem no_stray {w : Slice U64} {lo hi : U64} (empty : w = word 0#u64) (low : lo = 0#u64) (high : hi = 0#u64) :
    ring_zero_outside w lo hi = ok true := by
  subst empty low high
  obtain ⟨b, run, holds⟩ := ring_zero_outside_refines (word 0#u64) 0#u64 0#u64 (by decide)
    (by rw [show (word 0#u64).length = 1 from rfl]; scalar_tac)
  rw [run, holds.mpr (empty_ring (by decide) (by decide))]

theorem no_overlap {v w : Slice U64} (first : v = word 0#u64) (second : w = word 0#u64) :
    bitmaps_disjoint v w = ok true := by
  subst first second
  obtain ⟨b, run, holds⟩ := bitmaps_disjoint_refines (word 0#u64) (word 0#u64)
  rw [run, holds.mpr ⟨rfl, by decide +kernel⟩]

theorem mode0 : validate.qp.mode r0 = ok (.Ok ()) := by evaluate []
theorem config0 : r0.controller.config.validate = ok (.Ok ()) := by evaluate [DcqcnProof.alpha_one_eq]
theorem state0 : r0.controller.validate_state = ok (.Ok ()) := by evaluate [DcqcnProof.alpha_one_eq]

/-- The validator accepts the image in which the stage waits. -/
theorem accepted : validate.selective.validate_sender (BuiltinFnOnce (Option U64) Usize) (BuiltinFnOnce Unit Bool)
    (BuiltinFn (Option U64) U64) (BuiltinFnOnce Unit (Option RoceSelectiveReceiverState)) g0 r0 s0 true 1000000#u64
    (some 0#u64) (some token0) (fun _ => ok 0#usize) (fun _ => ok false) (fun _ => ok 0#u64) true
    (fun _ => ok (some peer0)) = ok (.Ok ()) := by
  evaluate [counted, first_word, next_word, no_bits, one_word, no_stray, no_overlap, DcqcnProof.alpha_one_eq]

theorem start_applies : Waits g0 r0 s0 64 ∧ ReceiverInv peer0 := by
  obtain ⟨p, read, valid⟩ := validated_sender _ _ _ _ mode0 config0 state0 accepted
  obtain rfl : peer0 = p := Option.some.inj (ok_eq read)
  exact ⟨valid.waits rfl 64, valid.receiver⟩

/-! ## A link that stops the tick -/

abbrev empty : HostPfcState where
  paused_by_controller := DispatchProof.Small.none'
  pause_parked := DispatchProof.Small.none'
  extra := some (.Credit { available_credits := 1#u64, initial_credits := 32#u64, unit_bytes := 64#u64 })

theorem first_class {i : U8} (zero : i.val = 0) : lift (core.convert.num.FromUsizeU8.from i) = ok 0#usize := by
  simp only [lift]
  congr 1
  apply UScalar.eq_of_val_eq
  change (BitVec.setWidth _ i.bv).toNat = 0
  rw [BitVec.toNat_setWidth, show i.bv.toNat = 0 from zero, Nat.zero_mod]

theorem stopped : ∃ step g link, gate_tick (tickAt 5000#u64) 0#u64 0#usize g1 used s0 (some empty)
    DispatchProof.Small.compiled none = ok (.Ok (some step), g, link) := by
  iterate 3 apply Exists.intro
  evaluate [first_word, first_class]

theorem gate_applies : ∃ step g link, gate_tick (tickAt 5000#u64) 0#u64 0#usize g1 used s0 (some empty)
      DispatchProof.Small.compiled none = ok (.Ok (some step), g, link) ∧
    selectiveSenderState g used s0 =
      (onBlockedTick (selectiveConfig used s0 64) (rate used) (selectiveSenderState g1 used s0)).state := by
  obtain ⟨step, g, link, run⟩ := stopped
  have h := gate_refines 64 live1.valid.inv live1.valid.cursor rfl run
  exact ⟨step, g, link, run, h.2.2.2.2.2⟩

/-! ## The whole tick, with a free link -/

theorem ticked : ∃ g r s n m link, scalar.selective.tick g1 used s0 1#u64 0#u64 none DispatchProof.Small.compiled
    3#u64 8#u64 (tickAt 5000#u64) 0#u64 0#usize none =
    ok (.Ok { emission := some { psn := 0#u64, bytes := 1000#u64, retransmission := false, payload := 11#u64 }
              tick_ns := some 13000#u64, timer_ns := some 105000#u64, record := none }, g, r, s, n, m, link) := by
  iterate 6 apply Exists.intro
  evaluate [counted, first_word]

theorem tick_applies : ∃ g r s, Live g r s ∧ selectiveSenderState g r s =
    (onTick (selectiveConfig used s0 64) (rate used) 5000 (due used)
      (decide (5000 + used.pacer.pacing_interval_ns.val ≤ DispatchProof.Small.compiled.stop_time_ns.val))
      (selectiveSenderState g1 used s0)).state := by
  obtain ⟨g, r, s, n, m, link, run⟩ := ticked
  have h := (tick_refines 64 live1.valid rfl rfl rfl run).2 (by simp [Stops])
  exact ⟨g, r, s, h.live live1.ready, h.state⟩

end SelectiveProof.SenderWitness
