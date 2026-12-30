import Proof.Nscc.Release
import Proof.Selective.Admission
import Proof.Dispatch.OnSpec.NsccReceiver

/-!
# A pair with NSCC in the first image

`validate::selective::validate_sender` checks the controller of a pair with NSCC together with its selective recovery. For a pair that
has sent nothing, this file turns the successful call into the facts that the run starts from:

* a pair that may send stands for the sender of the specification with nothing charged (`Checked.holds`);
* a pair whose stage has not started has all that `NsccProof.release_refines` asks for (`Checked.dormant`, `Dormant.starts`).

A pair that is already sending in a saved image is not the subject of this file. Its history is not in the image.
-/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.validate RustTime.roce_selective
open SelectiveSpec (totalPackets)
open SelectiveProof (StateOk TimerOk PeerOk RingInv selectiveSenderState conf)
open RoceProof (rejectL rejectR Ready Inventory tokenOk reserved)
open CardProof (ran Kept)
open NsccProof (Good Holds Stands configOf stateOf mostEvents maxTimeNs)

variable {g g' : FlowGeneratorState} {r : RoceGenerator} {s : RoceSelectiveSenderState} {n : nscc.NsccSender}
  {p : RoceSelectiveReceiverState} {received rate stop : U64}

/-! ## The checks of the controller -/

/-- A comparison of all fields, one after the other. -/
theorem field {p : Prop} [Decidable p] {m : Result Bool} : (if p then m else ok false) = ok true ↔ p ∧ m = ok true := by
  split <;> simp_all

theorem not_ne {α : Type} {c : core.cmp.PartialEq α α} {a b : α} (run : core.cmp.PartialEq.ne.trait_default c a b = ok false) :
    c.eq a b = ok true := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default] at run
  obtain ⟨x, call, is⟩ := ran run
  rw [call]
  cases x <;> simp_all

theorem config_same {o : Option nscc.NsccConfig} {c : nscc.NsccConfig}
    (run : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      nscc.NsccConfig.Insts.CoreCmpPartialEqNsccConfig) o (some c) = ok false) : o = some c := by
  have run := not_ne run
  cases o with
  | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq] at run
  | some d =>
    obtain ⟨⟩ := c
    obtain ⟨⟩ := d
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, nscc.NsccConfig.Insts.CoreCmpPartialEqNsccConfig.eq, field,
      ok.injEq, decide_eq_true_eq] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    rfl

theorem state_same {a b : nscc.NsccState}
    (run : core.cmp.PartialEq.ne.trait_default nscc.NsccState.Insts.CoreCmpPartialEqNsccState a b = ok false) : a = b := by
  have run := not_ne run
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  simp only [nscc.NsccState.Insts.CoreCmpPartialEqNsccState.eq, field, ok.injEq, decide_eq_true_eq] at run
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
  rfl

/-- Words with no bit are zero. -/
theorem zeros_of_empty {words : Slice U64} (empty : RingInv words 0 0) : ∀ w ∈ words.val, w = 0#u64 := by
  intro w hw
  obtain ⟨i, less, at_⟩ := List.mem_iff_getElem.mp hw
  have none_ : ∀ b < 64, SelectiveProof.bitAt w.val b = false := by
    intro b hb
    cases on : SelectiveProof.bitAt w.val b with
    | false => rfl
    | true =>
      have : SelectiveProof.sliceBit words i b = true := by
        unfold SelectiveProof.sliceBit SelectiveProof.wordVal
        rw [List.getElem?_eq_getElem less, at_]
        exact on
      obtain ⟨_, _, no, _⟩ := empty.2.2.2.2 i less b hb this
      omega
  apply UScalar.eq_of_val_eq
  show w.val = 0
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 64
  · have := none_ b hb
    unfold SelectiveProof.bitAt at this
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    simp at this ⊢
    omega
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (NsccProof.u64_lt w)
      (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt hb)))]
    simp

/-- The loop over the two rings ends at the last word only if each word of the second is a part of the word of the first. -/
theorem subset_loop (often resent : Slice U64) (words : Usize) (l1 : words.val = resent.length) (l2 : words.val = often.length) :
    ∀ k (i : Usize), words.val - i.val = k → validate.selective.controller_loop0 resent often words i = ok words →
      ∀ j (h : j < resent.length) (h' : j < often.length), i.val ≤ j → often.val[j] &&& ~~~ resent.val[j] = 0#u64 := by
  intro k
  induction k with
  | zero => intro i hk _ j h _ low; have : resent.length = resent.val.length := rfl; omega
  | succ k ih =>
    intro i hk run j h h' low
    have inside : i.val < words.val := by omega
    rw [validate.selective.controller_loop0, ite_eq_left ((UScalar.lt_equiv _ _).mpr inside)] at run
    obtain ⟨a, ea, va⟩ := success (Slice.index_usize_spec often i (by omega))
    obtain ⟨b, eb, vb⟩ := success (Slice.index_usize_spec resent i (by omega))
    simp only [ea, eb, lift, bind_ok] at run
    by_cases zero : a &&& ~~~ b = 0#u64
    · rw [ite_eq_left zero] at run
      obtain ⟨i', e, v⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [e, bind_ok] at run
      by_cases here : i.val = j
      · subst here
        rw [va, vb] at zero
        exact zero
      · exact ih i' (by scalar_tac) run j h h' (by scalar_tac)
    · rw [ite_eq_right zero] at run
      obtain rfl := CardProof.same run
      omega

/-- **What `validate::selective::controller` has checked.** -/
structure Controlled (r : RoceGenerator) (s : RoceSelectiveSenderState) (n : nscc.NsccSender) (p : RoceSelectiveReceiverState)
    (received rate stop : U64) : Prop where
  early : stop.val ≤ maxTimeNs
  started : r.pacer.first_pacing_time_ns.val ≤ maxTimeNs
  initial : r.controller.config.initial_rate_bps = rate
  link : n.config.link_bps = rate
  mtu : n.config.mtu_bytes = r.pacer.mtu_bytes
  good : Good n.config (256 * NsccSpec.rcvdUnits r.pacer.total_bytes.val)
  packets : totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ 4294967295
  rings : n.resent.length = s.acked.length ∧ n.resent_often.length = s.acked.length
  /-- The bytes that a sender can send until the end of the run, and what they can add to the counters of NSCC. -/
  room : 4 * ((1 + stop.val / r.pacer.pacing_interval_ns.val) * min r.pacer.mtu_bytes.val r.pacer.total_bytes.val) + 255 < mostEvents
  /-- A pair that has sent nothing has the first state and empty rings, and its receiver has counted nothing. -/
  fresh : s.high_ord.val = 0 → nscc.NsccState.new n.config r.pacer.first_pacing_time_ns = ok n.state ∧
    (∀ w ∈ n.resent.val, w = 0#u64) ∧ ∀ w ∈ n.resent_often.val, w = 0#u64
  counted : p.expected_psn.val = 0 → p.expected_ord.val = p.high_ord.val → SelectiveProof.slicePopcount p.received = 0 → received.val = 0


/-- The next call has succeeded with this result. The old hypothesis goes. -/
local macro "called " h:ident " as " x:ident e:rcasesPat : tactic => `(tactic|
  (have both := ran $h; clear $h; obtain ⟨$x:ident, $e, $h:ident⟩ := both))

private theorem ok_mul {t : UScalarTy} {x y z : UScalar t} (h : x * y = ok z) : z.val = x.val * y.val := by
  have h' := UScalar.mul_equiv x y
  change UScalar.mul x y = ok z at h
  rw [h] at h'
  exact h'.2.1

private theorem ok_add {t : UScalarTy} {x y z : UScalar t} (h : x + y = ok z) : z.val = x.val + y.val := by
  have h' := UScalar.add_equiv x y
  rw [h] at h'
  exact h'.2.1

private theorem ok_div {x y z : U64} (h : x / y = ok z) : z.val = x.val / y.val := by
  by_cases zero : y.val = 0
  · obtain rfl : y = 0#u64 := UScalar.eq_of_val_eq (by rw [zero]; rfl)
    simp [HDiv.hDiv, UScalar.div] at h
  · obtain ⟨w, e, v⟩ := NsccProof.div64 x zero
    obtain rfl := CardProof.same (h.symm.trans e)
    exact v

private theorem wide_of (x : U64) : (core.convert.num.FromU128U64.from x).val = x.val := by
  simp only [core.convert.num.FromU128U64.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.U128_numBits_eq]
  have := x.hBounds
  simp only [UScalarTy.U64_numBits_eq] at this
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (by decide))

private theorem wide_of32 (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.U64_numBits_eq]
  have := x.hBounds
  simp only [UScalarTy.U32_numBits_eq] at this
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (by decide))

/-- The end of the controller check, after the rings: the sums, the counters and the first state. The two branches of the ring check
have the same end. -/
local macro "counters " run:ident : tactic => `(tactic|
  (called $run as turns split_
   called $run as turns1 one_
   called $run as sent total_
   called $run as four times4
   called $run as budget plus
   called $run as reported -
   called $run as waits -
   called $run as limit shifted
   rw [rejectL] at $run:ident
   obtain ⟨room, $run⟩ := $run
   have room : 4 * ((1 + stop.val / r.pacer.pacing_interval_ns.val) * min r.pacer.mtu_bytes.val r.pacer.total_bytes.val) + 255 <
       mostEvents := by
     obtain ⟨l, e, v, -⟩ := success (U128.ShiftLeft_IScalar_spec 1#u128 62#i32 (by decide) (by decide))
     have top : limit.val = 4611686018427387904 := by rw [CardProof.same (shifted.symm.trans e), v]; simp [IScalar.toNat, Nat.shiftLeft_eq, U128.size, U128.numBits]
     have less : budget.val < limit.val := by simpa using room
     rw [top, ok_add plus, ok_mul times4, ok_mul total_, wide_of, wide_of, ok_add one_, ok_div split_] at less
     simpa [mostEvents] using less
   refine ⟨room, fun none_ => ?_⟩
   have none_ : s.high_ord = 0#u64 := UScalar.eq_of_val_eq (by rw [none_]; rfl)
   rw [rejectL] at $run:ident
   obtain ⟨-, $run⟩ := $run
   called $run as fits -
   rw [rejectR] at $run:ident
   obtain ⟨-, $run⟩ := $run
   called $run as fits -
   rw [rejectR] at $run:ident
   obtain ⟨-, $run⟩ := $run
   rw [rejectL] at $run:ident
   obtain ⟨-, $run⟩ := $run
   called $run as low -
   rw [rejectL] at $run:ident
   obtain ⟨-, $run⟩ := $run
   by_cases over : s.exhausted = true
   · rw [ite_eq_left over, ite_eq_left none_] at $run:ident
     called $run as first_ new
     called $run as other differs
     rw [rejectL] at $run:ident
     obtain ⟨no, -⟩ := $run
     rw [show other = false by simpa using no] at differs
     rw [new, state_same differs]
   · rw [ite_eq_right over] at $run:ident
     called $run as a1 -
     called $run as a2 -
     rw [rejectL] at $run:ident
     obtain ⟨-, $run⟩ := $run
     rw [ite_eq_left none_] at $run:ident
     called $run as first_ new
     called $run as other differs
     rw [rejectL] at $run:ident
     obtain ⟨no, -⟩ := $run
     rw [show other = false by simpa using no] at differs
     rw [new, state_same differs]))

theorem controlled (words : p.received.length ≤ 510) (inside : 0 < s.acked.length) (few : s.acked.length ≤ 510)
    (run : validate.selective.controller r s p n received rate stop = ok (.Ok ())) : Controlled r s n p received rate stop := by
  unfold validate.selective.controller at run
  obtain ⟨m, em, vm⟩ := NsccProof.max_time_val
  simp only [em, bind_ok, rejectL, gt_iff_lt, UScalar.lt_equiv, not_lt, vm, bne_iff_ne, ne_eq, not_not] at run
  obtain ⟨early, started, initial, run⟩ := run
  called run as o made
  called run as b same_
  rw [rejectL] at run
  obtain ⟨no, run⟩ := run
  obtain rfl : b = false := by simpa using no
  obtain rfl := config_same same_
  obtain ⟨o, made', facts, -⟩ := NsccProof.config_new_refines rate r.pacer.mtu_bytes n.config.base_rtt_ns n.config.target_ns
    n.config.qa_threshold_ns
  obtain rfl := CardProof.same (made.symm.trans made')
  obtain ⟨link, mtu, -, -, -, valid, products⟩ := facts _ rfl
  called run as a admits
  obtain ⟨a', admits', admitted⟩ := NsccProof.admits_refines valid products r.pacer.total_bytes
  obtain rfl := CardProof.same (admits.symm.trans admits')
  called run as b refused
  rw [rejectL] at run
  obtain ⟨no, run⟩ := run
  have took : a = .Ok () := by
    cases a with
    | Ok _ => rfl
    | Err _ => cases CardProof.same refused; simp at no
  obtain ⟨admitted, packets⟩ := admitted.mp took
  clear refused no
  -- the bytes that the receiver has counted
  called run as i1 popped
  obtain ⟨i1', popped', count⟩ := SelectiveProof.bitmap_popcount_spec p.received words
  obtain rfl := CardProof.same (popped.symm.trans popped')
  simp only [lift, bind_ok] at run
  called run as i3 times
  called run as sum plus
  called run as bytes cut
  rw [rejectL] at run
  obtain ⟨is, run⟩ := run
  obtain rfl := not_not.mp is
  have counted : p.expected_psn.val = 0 → p.expected_ord.val = p.high_ord.val → SelectiveProof.slicePopcount p.received = 0 →
      bytes.val = 0 := by
    intro z1 z2 z3
    rw [ite_eq_right (by omega)] at cut
    obtain rfl := CardProof.same cut
    have e1 := CardProof.more plus
    have e2 := ok_mul times
    rw [wide_of32, count, z3, Nat.zero_mul] at e2
    omega
  clear cut plus times
  called run as units rounded
  rw [rejectL] at run
  obtain ⟨-, run⟩ := run
  called run as fits agreed
  rw [rejectR] at run
  obtain ⟨-, run⟩ := run
  rw [rejectL] at run
  obtain ⟨l1, run⟩ := run
  rw [rejectL] at run
  obtain ⟨l2, run⟩ := run
  have l1 : n.resent.length = s.acked.length := by simpa [UScalar.eq_equiv] using l1
  have l2 : n.resent_often.length = s.acked.length := by simpa [UScalar.eq_equiv] using l2
  called run as spots wide
  have wide_ : spots.val = s.acked.length * 64 := by
    rw [ok_mul wide, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
    · simp
    · have := Slice.len_val s.acked
      scalar_tac
  have ends : (4 * ((1 + stop.val / r.pacer.pacing_interval_ns.val) * min r.pacer.mtu_bytes.val r.pacer.total_bytes.val) + 255 <
      mostEvents) ∧ (s.high_ord.val = 0 → nscc.NsccState.new n.config r.pacer.first_pacing_time_ns = ok n.state) := by
    by_cases short : s.high_ord.val < spots.val
    · rw [ite_eq_left short] at run
      called run as empty -
      rw [rejectR] at run
      obtain ⟨-, run⟩ := run
      called run as last -
      rw [rejectL] at run
      obtain ⟨-, run⟩ := run
      counters run
    · rw [ite_eq_right short] at run
      called run as last -
      rw [rejectL] at run
      obtain ⟨-, run⟩ := run
      counters run
  refine ⟨early, started, initial.symm, link, mtu, products.good admitted, mtu ▸ packets, ⟨l1, l2⟩, ends.1, fun none_ => ⟨ends.2 none_, ?_⟩, counted⟩
  rw [ite_eq_left (by omega)] at run
  called run as empty found
  rw [rejectR] at run
  obtain ⟨rfl, run⟩ := run
  have empty := SelectiveProof.ring_zero_outside_sound n.resent 0#u64 s.high_ord (by rw [l1]; omega) found
  rw [none_] at empty
  have z1 := zeros_of_empty empty
  refine ⟨z1, ?_⟩
  called run as last looped
  rw [rejectL] at run
  obtain ⟨is, run⟩ := run
  clear run
  obtain rfl := not_not.mp is
  intro w hw
  obtain ⟨j, less, at_⟩ := List.mem_iff_getElem.mp hw
  have less' : j < n.resent.length := by rw [l1, ← l2]; exact less
  have := subset_loop n.resent_often n.resent _ (by rw [l1]; simp) (by rw [l2]; simp) _ 0#usize rfl looped j less' less (Nat.zero_le _)
  rw [at_, z1 _ (List.getElem_mem less')] at this
  apply UScalar.eq_of_val_eq
  have := congrArg UScalar.bv this
  have : w.bv &&& ~~~ (0#64) = 0#64 := this
  simp only [BitVec.not_zero, BitVec.and_allOnes] at this
  show w.bv.toNat = 0
  rw [this]; rfl

/-! ## The whole call -/

/-- **What the validator has checked about a pair with NSCC**, whether it has sent or not. -/
structure Checked (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (n : nscc.NsccSender)
    (p : RoceSelectiveReceiverState) (received rate : U64) (i : Inventory RoceSelectiveReceiverState) : Prop where
  state : StateOk g r s
  token : ∃ t, i.resident = some t ∧ tokenOk g r t = true
  /-- An armed pacer has one pending tick, at the departure of the generator. A pacer that is not armed has none. -/
  ticks : if r.pacer_armed then (i.ticks none).val = 1 ∧ (i.ticks (some g.next_emission.departure_time_ns)).val = 1
    else (i.ticks none).val = 0
  /-- The status of a sender that has started says what it does next. `needs`: what `nscc::need` says. -/
  scheduled : ∃ needs, nscc.need r s n = ok needs ∧ (i.gated = false → Kept (CardProof.needOf needs) g.next_emission r.pacer_armed)
  frames : reserved g.next_emission r.pacer_armed (i.first.map (·.val)) r.pacer.pacing_interval_ns.val i.stop.val < 2 ^ 64
  timeout : TimerOk r s (i.timers none) (i.timers (some r.rto_deadline_ns))
  unreleased : i.gated = true → SelectiveProof.Fresh g r s
  reverse : i.reverse = true
  peer : i.peer = some p
  receiver : PeerOk r s p
  controller : Controlled r s n p received rate i.stop

/-- **The call `validate::selective::validate_sender` for a pair with NSCC.** The premises say what the look-ups return. -/
theorem validated {T R : Type} (ft : core.ops.function.Fn T (Option U64) Usize) (fr : core.ops.function.Fn R (Option U64) U64)
    (i : Inventory RoceSelectiveReceiverState) (ticks : T) (timers : R)
    (clock : ∀ t, ft.call ticks t = ok (i.ticks t)) (rt : ∀ t, fr.call timers t = ok (i.timers t))
    (run : selective.validate_sender ft fr g r s i.gated i.stop i.first i.resident ticks timers i.reverse i.peer
      (some (n, received, rate)) = ok (.Ok ())) : ∃ p, Checked g r s n p received rate i := by
  unfold selective.validate_sender at run
  obtain ⟨_, state, run⟩ := ran run
  pass run as u₁
  obtain ⟨_, token, run⟩ := ran run
  pass run as u₂
  obtain ⟨m, pending, run⟩ := ran run
  obtain ⟨_, present, run⟩ := ran run
  pass run as p
  obtain ⟨_, paired, run⟩ := ran run
  pass run as u₃
  obtain ⟨_, control, run⟩ := ran run
  pass run as u₄
  obtain ⟨wants, asked, run⟩ := ran run
  obtain ⟨_, schedule, run⟩ := ran run
  pass run as u₅
  obtain ⟨_, opportunities, run⟩ := ran run
  pass run as k
  simp only [rt, bind_ok] at run
  obtain ⟨_, timeout, run⟩ := ran run
  pass run as u₆
  have peer : i.peer = some p := by
    cases at_ : i.peer <;> simp [at_, core.option.Option.ok_or] at present
    rw [present]
  have checked := SelectiveProof.state_spec state
  have readAt :
      (selective.validate_sender.closure.Insts.CoreOpsFunctionFnOnceTupleU64 ft fr).call_once
        (timers, r) () = ok (i.timers (some r.rto_deadline_ns)) := rt _
  have timer := SelectiveProof.timer_spec readAt timeout
  obtain ⟨inv, cursor⟩ := checked.inv timer
  obtain ⟨one, status⟩ := RoceProof.schedule_spec schedule
  have f := inv.facts
  have pair : PeerOk r s p := by
    obtain ⟨a, b, c, d, e, f, g, h⟩ := SelectiveProof.validate_selective_receiver_admits f.mtu f.total f.reorder f.reorderMax paired
    exact ⟨a, b, c, d, e, f, g, h⟩
  have words := inv.acked_ring_full
  have ends : (i.gated = true → SelectiveProof.Fresh g r s) ∧ i.reverse = true := by
    have last : ∀ {out}, (if i.reverse = true then ok (core.result.Result.Ok ()) else
        ok (core.result.Result.Err (qp.SenderRefusal.Invalid out))) = ok (.Ok ()) → i.reverse = true := by
      intro out h
      by_contra no
      simp [no] at h
    cases gated : i.gated
    · simp only [gated, Bool.false_eq_true, ite_false] at run
      exact ⟨by simp, last run⟩
    · simp only [gated, ite_true] at run
      obtain ⟨_, new, run⟩ := ran run
      pass run as u₇
      exact ⟨fun _ => SelectiveProof.unreleased_spec new, last run⟩
  refine ⟨p, checked, (SelectiveProof.token_refines i.resident).mp token, RoceProof.one_tick clock pending one,
    ⟨wants, asked, fun off => (status off).1⟩, ?_, timer, ends.1, ends.2, peer, pair,
    controlled pair.inv.2.2.2.2.2.2.2.2.1.2.1 words.1 words.2.1 control⟩
  rw [← RoceProof.opportunities_spec opportunities]
  have := U64.le_max k
  omega

variable {i : Inventory RoceSelectiveReceiverState}

/-- The sender of the specification for a pair that has sent nothing: the recovery as it is, the first state of the controller at the
start of the pair, and no record. -/
def firstSender (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (n : nscc.NsccSender) : NsccSpec.Sender :=
  ⟨selectiveSenderState g r s, NsccSpec.init (configOf n.config) r.pacer.first_pacing_time_ns.val, []⟩

/-- What `validate::qp::mode` and the choice of the controller mean for a pair with NSCC: no window of its own, and the controller of
DCQCN stays at the initial rate. -/
theorem still (mode : r.congestion_control = .Nscc) (checked : qp.mode r = ok (.Ok ())) :
    r.window_bytes = 0#u64 ∧ r.controller.current_rate_bps = r.controller.config.initial_rate_bps ∧
      r.controller.config.maximum_rate_bps = r.controller.config.initial_rate_bps := by
  obtain ⟨inert, window⟩ := (RoceProof.mode_refines r).mp checked
  obtain ⟨state, config, -⟩ := inert (by rw [mode]; simp)
  exact ⟨window mode, UScalar.eq_of_val_eq (congrArg LeanGuard.Days.Dcqcn.State.currentRateBps state),
    UScalar.eq_of_val_eq (congrArg LeanGuard.Days.Dcqcn.Config.maximumRateBps config)⟩

/-- **What the rest of `validate_roce_generator` gives for a pair with NSCC**, besides the call of `Checked`. -/
structure Paired (g : FlowGeneratorState) (r : RoceGenerator) : Prop where
  /-- The generator that the validator looks at: the integrator has it from the list of generators of the host. -/
  kind : g.kind = .Roce r
  /-- `validate_roce_generator` hands a controller of NSCC to `validate_sender` only for this choice, and refuses all other cases. -/
  mode : r.congestion_control = .Nscc
  /-- `validate_roce_generator` calls `validate::qp::mode`. -/
  checked : qp.mode r = ok (.Ok ())
  /-- `RoceProof.controller_ready`, from `mode` and the two checks of the controller of DCQCN. -/
  ready : Ready r

/-- **A pair that has sent nothing and may send is the first sender of the specification**, with nothing charged. -/
theorem Checked.holds (h : Checked g r s n p received rate i) (pair : Paired g r) (silent : s.high_ord.val = 0)
    (started : i.gated = false) :
    Holds g r s n (flowBytes r) 0 (firstSender g r s n) := by
  obtain ⟨kind, mode, checked, ready⟩ := pair
  obtain ⟨inv, cursor⟩ := h.state.inv h.timeout
  obtain ⟨window, current, -⟩ := still mode checked
  obtain ⟨new, -, zeros⟩ := h.controller.fresh silent
  have una : s.una_ord.val = 0 := by have := h.state.order; omega
  have stands : Stands g r s n (flowBytes r) 0 (firstSender g r s n) :=
    NsccProof.start_refines r.pacer.first_pacing_time_ns h.controller.good inv new h.controller.mtu una silent
      h.controller.rings.1 h.controller.rings.2 zeros
  obtain ⟨needs, asked, kept⟩ := h.scheduled
  obtain ⟨m, again, alike⟩ := NsccProof.need_refines SelectiveSpec.minAckSizeBytes stands (by decide)
  obtain rfl := CardProof.same (asked.symm.trans again)
  refine ⟨kind, stands, by decide, cursor, ready, mode, window, ?_, ?_, h.state.outstanding, h.state.unacknowledged⟩
  · rw [current, h.controller.initial, h.controller.link]
  · have := kept started
    rwa [alike] at this

/-- **A pair whose stage has not started**, as it stays until its stage starts: all that `NsccProof.release_refines` asks for. -/
structure Dormant (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (n : nscc.NsccSender) (bytes : Nat) :
    Prop where
  kind : g.kind = .Roce r
  checked : StateOk g r s
  timer : ∃ count due, TimerOk r s count due
  ready : Ready r
  fresh : SelectiveProof.Fresh g r s
  mode : r.congestion_control = .Nscc
  window : r.window_bytes = 0#u64
  line : r.controller.current_rate_bps.val = n.config.link_bps.val
  good : Good n.config bytes
  mtu : n.config.mtu_bytes = r.pacer.mtu_bytes
  rings : n.resent.length = s.acked.length ∧ n.resent_often.length = s.acked.length
  zeros : ∀ w ∈ n.resent_often.val, w = 0#u64

/-- **The validator gives a dormant pair.** -/
theorem Checked.dormant (h : Checked g r s n p received rate i) (pair : Paired g r) (waits : i.gated = true) :
    Dormant g r s n (flowBytes r) := by
  obtain ⟨kind, mode, checked, ready⟩ := pair
  obtain ⟨window, current, -⟩ := still mode checked
  have fresh := h.unreleased waits
  exact ⟨kind, h.state, ⟨_, _, h.timeout⟩, ready, fresh, mode, window, by rw [current, h.controller.initial, h.controller.link],
    h.controller.good, h.controller.mtu, h.controller.rings, (h.controller.fresh fresh.high).2.2⟩

/-- **The stage starts:** a dormant pair becomes the sender of the specification that starts now. `found` is the row of the pair in the
table of its host. -/
theorem Dormant.starts {bytes : Nat} {h : HostSelectiveRoceState} {pairs' : Option HostSelectiveRoceState} {host : NodeId} {now : U64}
    {child : Option scalar.ChildEmission} {back} (d : Dormant g r s n bytes)
    (found : scalar.selective.find_sender_mut (some h) g.flow = ok (some (s, some n), back))
    (run : scalar.stage.start_roce g (some h) host now = ok (child, g', pairs')) :
    ∃ r' n' h', g'.kind = .Roce r' ∧
      r' = { r with pacer := { r.pacer with first_pacing_time_ns := now }, pacer_armed := true } ∧ pairs' = some h' ∧ SelectiveProof.controlOf h' g.flow = some n' ∧ n'.config = n.config ∧
      (∀ f, f ≠ g.flow → SelectiveProof.controlOf h' f = SelectiveProof.controlOf h f) ∧
      (∀ f, SelectiveProof.receivedOf h' f = SelectiveProof.receivedOf h f) ∧
      Holds g' r' s n' bytes 0 (NsccSpec.initSender (configOf n.config) now.val false) ∧
      child = some ⟨host, .PacingTimer, r.pacing_timer_payload, now⟩ := by
  obtain ⟨count, due, timer⟩ := d.timer
  exact NsccProof.release_refines d.kind d.checked timer d.ready d.fresh d.mode d.window d.line d.good d.mtu d.rings d.zeros found run

/-- **The receiver of a pair that has sent nothing has nothing**, and it has counted nothing. -/
theorem Checked.receiver_empty (h : Checked g r s n p received rate i) (silent : s.high_ord.val = 0) :
    p.expected_ord.val = 0 ∧ p.high_ord.val = 0 ∧ received.val = 0 := by
  have high : p.high_ord.val = 0 := by have := h.receiver.high; omega
  have inv := h.receiver.inv
  have low : p.expected_ord.val = 0 := by have := inv.2.2.2.2.2.1; omega
  refine ⟨low, high, h.controller.counted ?_ (by omega) ?_⟩
  · rw [inv.2.2.2.2.2.2.2.1, low]
    simp [SelectiveSpec.frontierBytes]
  · have empty := inv.2.2.2.2.2.2.2.2.1
    rw [low, high] at empty
    have zeros := zeros_of_empty empty
    unfold SelectiveProof.slicePopcount
    generalize p.received.val = l at zeros
    induction l with
    | nil => rfl
    | cons w t ih =>
      rw [List.foldl_cons, zeros w List.mem_cons_self]
      exact ih fun x hx => zeros x (List.mem_cons_of_mem _ hx)

/-- The interval of the pacer is the time of a full packet on the line of the pair. -/
theorem Checked.interval (h : Checked g r s n p received rate i) (pair : Paired g r) :
    r.pacer.pacing_interval_ns.val = LeanGuard.Days.Turn.frameNs r.pacer.mtu_bytes.val n.config.link_bps.val := by
  obtain ⟨-, -, most⟩ := still pair.mode pair.checked
  rw [h.state.paced.interval, most, h.controller.initial, h.controller.link]

end DispatchProof.OnSpec.Nscc
