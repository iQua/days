import Proof.Card.Call
import Proof.Falcon.Start
import Proof.Swift.Validate

/-!
# What the validator asks of a pair that has sent nothing

`validate::falcon::flow` calls `validate::falcon::start` for each pair, and refuses the image if it fails. `start_ran` is about a call that
has returned: the parameters have passed their checks. If the pair has sent nothing, the sender is that of `new_sender` with a controller that
has seen nothing, the receiver is that of `new_receiver`, all counts are 0, no timeout is set, and the status fits.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.event
open CardProof (ran)

/-! ## Comparisons, one after the other -/

private theorem field {p : Prop} [Decidable p] {m : Result Bool} : (if p then m else ok false) = ok true ↔ p ∧ m = ok true := by
  split <;> simp_all

private theorem off {p : Prop} [Decidable p] {m : Result Bool} : (if p then ok false else m) = ok true ↔ ¬p ∧ m = ok true := by
  split <;> simp_all

private theorem and_then {x : Result Bool} {m : Result Bool} :
    (do let b ← x; if b then m else ok false) = ok true ↔ x = ok true ∧ m = ok true := by
  constructor
  · intro h
    obtain ⟨b, run, h⟩ := ran h
    cases b <;> simp_all
  · rintro ⟨rfl, h⟩; simpa using h

private theorem none_set {ty : UScalarTy} {a b : UScalar ty} (h : (a ||| b).val = 0) : a.val = 0 ∧ b.val = 0 := by
  rw [UScalar.val_or, Nat.or_eq_zero_iff] at h; exact h

private theorem zero {ty : UScalarTy} {a b : UScalar ty} (h : a.val = 0) (z : b.val = 0) : a = b :=
  UScalar.eq_of_val_eq (h.trans z.symm)

/-- `same` walks both slices. -/
theorem same_loop {α : Type} {inst : core.cmp.PartialEq α α} (told : ∀ a b, inst.ne a b = ok false → a = b) (l r : Slice α) :
    ∀ n (i : Usize), l.length - i.val = n → validate.falcon.same_loop inst l r i = ok true →
      l.length = r.length ∧ ∀ j, i.val ≤ j → l.val[j]? = r.val[j]? := by
  intro n
  induction n with
  | zero =>
    intro i left run
    have out : ¬i < l.len := by simp only [UScalar.lt_equiv, Slice.len_val]; omega
    rw [validate.falcon.same_loop] at run
    simp only [out, ↓reduceIte, ok.injEq, decide_eq_true_eq] at run
    have len : l.length = r.length := by simpa using congrArg UScalar.val run
    have l1 : l.length = l.val.length := rfl
    have r1 : r.length = r.val.length := rfl
    exact ⟨len, fun j low => by rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]⟩
  | succ n ih =>
    intro i left run
    have inside : i < l.len := by simp only [UScalar.lt_equiv, Slice.len_val]; omega
    rw [validate.falcon.same_loop] at run
    simp only [inside, ↓reduceIte] at run
    by_cases both : i < r.len
    · simp only [both, ↓reduceIte] at run
      obtain ⟨x, atl, run⟩ := ran run
      obtain ⟨y, atr, run⟩ := ran run
      obtain ⟨b, cmp, run⟩ := ran run
      cases b with
      | true => simp at run
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨i', next, run⟩ := ran run
        have step : i'.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize
          rw [next] at this
          simpa using this.2.1
        obtain ⟨len, rest⟩ := ih i' (by omega) run
        refine ⟨len, fun j low => ?_⟩
        by_cases here : j = i.val
        · subst here
          have lt1 : i.val < l.length := by simpa using inside
          have lt2 : i.val < r.length := by simpa using both
          obtain ⟨x', e1, v1⟩ := success (Slice.index_usize_spec l i lt1)
          obtain ⟨y', e2, v2⟩ := success (Slice.index_usize_spec r i lt2)
          cases CardProof.same (atl.symm.trans e1)
          cases CardProof.same (atr.symm.trans e2)
          have xy := told _ _ cmp
          rw [List.getElem?_eq_getElem lt1, List.getElem?_eq_getElem lt2]
          exact congrArg some (v1.symm.trans (xy.trans v2))
        · exact rest j (by omega)
    · simp only [both, ↓reduceIte, ok.injEq, decide_eq_true_eq] at run
      have lt1 : i.val < l.length := by simpa using inside
      have : r.length ≤ i.val := by simpa using both
      have : l.length = r.length := by simpa using congrArg UScalar.val run
      omega

theorem same_ran {α : Type} {copy : core.marker.Copy α} {inst : core.cmp.PartialEq α α} (told : ∀ a b, inst.ne a b = ok false → a = b)
    {l r : Slice α} (run : validate.falcon.same copy inst l r = ok true) : l = r := by
  unfold validate.falcon.same at run
  obtain ⟨-, all⟩ := same_loop told l r _ 0#usize rfl run
  exact Slice.ext _ _ (List.ext_getElem? fun j => all j (Nat.zero_le _))

private theorem u64_told (a b : U64) (h : core.cmp.PartialEqU64.ne a b = ok false) : a = b := by
  have h : a.val = b.val := by simpa [core.cmp.PartialEqU64] using h
  exact UScalar.eq_of_val_eq h

private theorem not_ne {α : Type} {c : core.cmp.PartialEq α α} {a b : α} (run : core.cmp.PartialEq.ne.trait_default c a b = ok false) :
    c.eq a b = ok true := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default] at run
  obtain ⟨x, call, is⟩ := ran run
  rw [call]
  cases x <;> simp_all

private theorem repeats_told (a b : falcon_window.FalconRepeats)
    (h : falcon_window.FalconRepeats.Insts.CoreCmpPartialEqFalconRepeats.ne a b = ok false) : a = b := by
  have h := not_ne (c := falcon_window.FalconRepeats.Insts.CoreCmpPartialEqFalconRepeats) h
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  simp only [falcon_window.FalconRepeats.Insts.CoreCmpPartialEqFalconRepeats.eq, field, ok.injEq, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

private theorem entry_told (a b : SwiftRxReservation) (h : SwiftRxReservation.Insts.CoreCmpPartialEqSwiftRxReservation.ne a b = ok false) :
    a = b := by
  have h := not_ne (c := SwiftRxReservation.Insts.CoreCmpPartialEqSwiftRxReservation) h
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  simp only [SwiftRxReservation.Insts.CoreCmpPartialEqSwiftRxReservation.eq, field, ok.injEq, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem config_same {a b : falcon.FalconConfig} (h : falcon.FalconConfig.Insts.CoreCmpPartialEqFalconConfig.eq a b = ok true) : a = b := by
  have kinds : ∀ x y : falcon.FalconRecovery, falcon.FalconRecovery.Insts.CoreCmpPartialEqFalconRecovery.eq x y = ok true → x = y := by
    intro x y; cases x <;> cases y <;> first | (intro _; rfl) | (intro h; exact absurd (CardProof.same h) (by with_unfolding_all decide))
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  simp only [falcon.FalconConfig.Insts.CoreCmpPartialEqFalconConfig.eq, field] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩ := h
  cases kinds _ _ h
  rfl

/-! ## The two ends -/

variable {q : SwiftGenerator} {f : falcon.FalconConfig} {s new : falcon.FalconSender} {r peer : falcon.FalconReceiver} {token : PayloadId}

/-- The fields that `new_sender` sets, whatever the parameters are. -/
theorem new_sender_ran (run : falcon.new_sender q f = ok new) :
    new = { new with
      control := { q with rto_ns := q.min_rto_ns, fcwnd_q16 := f.first_fcwnd_q16, ncwnd_q16 := f.first_ncwnd_q16 }, config := f
      window := { new.window with base := 0#u64, next := 0#u64, unacknowledged := 0#u64, lost := 0#u64, repeated := 0#u64 }
      rack_xmit_ns := 0#u64, rack_limit := 0#u64, rack_sent_ns := 0#u64, rack_rto_ns := 0#u64, tlp_pto_ns := 0#u64
      last_activity_ns := 0#u64, departures := 0#u64, probed := false, probe := false, failed := false } := by
  unfold falcon.new_sender at run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨w, made, run⟩ := ran run
  unfold falcon_window.new_window at made
  iterate 12 obtain ⟨_, _, made⟩ := ran made
  cases CardProof.same made
  cases CardProof.same run
  rfl

theorem new_receiver_ran (run : falcon.new_receiver q f token = ok peer) :
    peer = { peer with
      base := 0#u64, t1_ns := 0#u64, t2_ns := 0#u64, label := 0#u32, own := false, ack_due_ns := none, ack_timer_payload := token
      ack_timer_armed := false
      pool := { peer.pool with
        used_bytes := 0#u64, packets_ema_q16 := 0#u64, bytes_ema_q16 := 0#u128, last_finish_ns := 0#u64, head := 0#u32, held := 0#u32 } } := by
  unfold falcon.new_receiver at run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  obtain ⟨_, _, run⟩ := ran run
  cases CardProof.same run
  rfl

private theorem controls {c : SwiftGenerator} {a b d : U64} (rto : c.rto_ns = a) (fcwnd : c.fcwnd_q16 = b) (ncwnd : c.ncwnd_q16 = d) :
    c = { c with rto_ns := a, fcwnd_q16 := b, ncwnd_q16 := d } := by
  subst rto fcwnd ncwnd; rfl

private theorem windows {a b : falcon_window.FalconWindow} (base : a.base = 0#u64) (next : a.next = 0#u64)
    (open_ : a.unacknowledged = 0#u64) (lost : a.lost = 0#u64) (repeated : a.repeated = 0#u64) (o : a.open = b.open) (w : a.waiting = b.waiting)
    (d : a.departures = b.departures) (p : a.repeats = b.repeats) :
    a = { b with base := 0#u64, next := 0#u64, unacknowledged := 0#u64, lost := 0#u64, repeated := 0#u64 } := by
  obtain ⟨⟩ := a; dsimp only at *; subst_vars; rfl

/-- **`sender_is_new` accepts only the sender of the start**, with a controller that has seen nothing. -/
theorem sender_is_new_ran (made : falcon.new_sender s.control s.config = ok new) (run : validate.falcon.sender_is_new s new = ok true) :
    s = new ∧ Fresh s.control := by
  unfold validate.falcon.sender_is_new at run
  simp only [lift, bind_ok, field, off, and_then] at run
  obtain ⟨words, sample, sent, probed, probe, failed, direction, fcwnd, ncwnd, rto, packets, o, w, d, p⟩ := run
  have words := congrArg UScalar.val words
  obtain ⟨words, z20⟩ := none_set words
  obtain ⟨words, z19⟩ := none_set words
  obtain ⟨words, z18⟩ := none_set words
  obtain ⟨words, z17⟩ := none_set words
  obtain ⟨words, z16⟩ := none_set words
  obtain ⟨words, z15⟩ := none_set words
  obtain ⟨words, z14⟩ := none_set words
  obtain ⟨words, z13⟩ := none_set words
  obtain ⟨words, z12⟩ := none_set words
  obtain ⟨words, z11⟩ := none_set words
  obtain ⟨words, z10⟩ := none_set words
  obtain ⟨words, z9⟩ := none_set words
  obtain ⟨words, z8⟩ := none_set words
  obtain ⟨words, z7⟩ := none_set words
  obtain ⟨words, z6⟩ := none_set words
  obtain ⟨words, z5⟩ := none_set words
  obtain ⟨words, z4⟩ := none_set words
  obtain ⟨words, z3⟩ := none_set words
  obtain ⟨z1, z2⟩ := none_set words
  have o := same_ran u64_told o
  have w := same_ran u64_told w
  have d := same_ran u64_told d
  have p := same_ran repeats_told p
  refine ⟨?_, ⟨z1, z2, direction, z3, by simpa using sample, z4, z5, z6, by simpa using sent, by omega⟩⟩
  have is := new_sender_ran made
  have control : s.control = new.control := by
    rw [is] at fcwnd ncwnd rto ⊢
    exact controls rto fcwnd ncwnd
  have config : s.config = new.config := by rw [is]
  have window : s.window = new.window := by
    rw [is]; exact windows (zero z16 rfl) (zero z17 rfl) (zero z18 rfl) (zero z19 rfl) (zero z20 rfl) o w d p
  rw [is] at control config window packets ⊢
  obtain ⟨⟩ := s
  dsimp only at *
  simp only [falcon.FalconSender.mk.injEq]
  exact ⟨control, trivial, packets, window, zero z11 rfl, zero z12 rfl, zero z13 rfl, zero z14 rfl, zero z10 rfl, zero z15 rfl, zero z9 rfl,
    by simpa using probed, by simpa using probe, by simpa using failed⟩

/-- **`receiver_is_new` accepts only the receiver of the start.** -/
theorem receiver_is_new_ran (made : falcon.new_receiver q f token = ok peer) (own : r.ack_timer_payload = token)
    (run : validate.falcon.receiver_is_new r peer = ok true) : r = peer := by
  unfold validate.falcon.receiver_is_new at run
  simp only [lift, bind_ok, field, off, and_then] at run
  obtain ⟨words, average, dropped, armed, due, config, mtu, total, packets, ema, arrived, ring⟩ := run
  have words := congrArg UScalar.val words
  obtain ⟨words, z9⟩ := none_set words
  obtain ⟨words, z8⟩ := none_set words
  obtain ⟨words, z7⟩ := none_set words
  obtain ⟨words, z6⟩ := none_set words
  obtain ⟨words, z5⟩ := none_set words
  obtain ⟨words, z4⟩ := none_set words
  obtain ⟨words, z3⟩ := none_set words
  obtain ⟨z1, z2⟩ := none_set words
  have config := config_same config
  have arrived : r.arrived = peer.arrived := by
    have := congrArg Slice.val (same_ran u64_told arrived)
    apply Aeneas.Std.Array.ext
    simpa [Array.to_slice] using this
  have ring := same_ran entry_told ring
  have label : r.label = 0#u32 := zero (by simpa using z4) rfl
  have head : r.pool.head = 0#u32 := zero (by simpa using z8) rfl
  have held : r.pool.held = 0#u32 := zero (by simpa using z9) rfl
  have due : r.ack_due_ns = none := by simpa using due
  rw [new_receiver_ran made]
  obtain ⟨mtu', total', packets', ema', config', base, arrived', t1, t2, label', own', due', token', armed', pool⟩ := r
  obtain ⟨⟩ := pool
  dsimp only at *
  cases zero (b := 0#u64) z1 rfl
  cases zero (b := 0#u64) z2 rfl
  cases zero (b := 0#u64) z3 rfl
  cases zero (b := 0#u64) z5 rfl
  cases zero (b := 0#u64) z6 rfl
  cases zero (b := 0#u64) z7 rfl
  simp_all

/-! ## The whole call -/

variable {g : FlowGeneratorState} {h : FalconHandle} {stop : U64} {hops : U32} {waits : Bool}

/-- The card may skip an unreleased pair because its status really is Blocked. -/
theorem waiting_blocked (run : validate.falcon.start (stop, hops, true) g h s r = ok (.Ok new)) :
    g.next_emission.status = .Blocked := by
  unfold validate.falcon.start at run
  dsimp only at run
  obtain ⟨c, _, run⟩ := ran run
  cases c with
  | Err e => cases e; simp at run
  | Ok u =>
  dsimp only at run
  obtain ⟨c, _, run⟩ := ran run
  cases c with
  | Err e => obtain ⟨_, _, run⟩ := ran run; simp at run
  | Ok u' =>
  dsimp only at run
  obtain ⟨new', made, run⟩ := ran run
  simp only [lift, bind_ok, ite_true] at run
  split at run
  · simp at run
  split at run
  · simp at run
  cases status : g.next_emission.status <;> first | rfl | simp [status] at run

/-- **What a successful `start` says.** The parameters are valid, also for a pair that has sent. -/
theorem start_ran (run : validate.falcon.start (stop, hops, waits) g h s r = ok (.Ok new)) :
    RustSwift.validate.swift.validate_sender_config s.control hops stop = ok (.Ok ()) ∧ falcon.check_config s.control s.config = ok (.Ok ()) ∧
      falcon.new_sender s.control s.config = ok new ∧ (waits = true → s.window.next = 0#u64 ∧ h.pacer_armed = false) ∧
      (s.window.next = 0#u64 → s = new ∧ Fresh s.control ∧ falcon.new_receiver s.control s.config r.ack_timer_payload = ok r ∧
        g.packets_emitted = 0#u64 ∧ g.bytes_emitted = 0#u64 ∧ g.feedback.outstanding_bytes = 0#u64 ∧
        g.feedback.unacknowledged_bytes = 0#u64 ∧ h.timer_ns = none ∧
        (waits = false → ∃ n, falcon.need s = ok n ∧ validate.card.status g.next_emission h.pacer_armed n stop = ok (.Ok ()))) := by
  unfold validate.falcon.start at run
  dsimp only at run
  obtain ⟨c, sound, run⟩ := ran run
  cases c with
  | Err e => cases e; simp at run
  | Ok u =>
  dsimp only at run
  obtain ⟨c, checked, run⟩ := ran run
  cases c with
  | Err e => obtain ⟨_, _, run⟩ := ran run; simp at run
  | Ok u' =>
  dsimp only at run
  obtain ⟨new', made, run⟩ := ran run
  simp only [lift, bind_ok] at run
  have swift : RustSwift.validate.swift.validate_sender_config = validate.swift.validate_sender_config := by with_unfolding_all rfl
  have rest : new' = new ∧ (waits = true → s.window.next = 0#u64 ∧ h.pacer_armed = false) ∧ (s.window.next = 0#u64 →
      ∃ peer, falcon.new_receiver s.control s.config r.ack_timer_payload = ok peer ∧ validate.falcon.sender_is_new s new' = ok true ∧
        validate.falcon.receiver_is_new r peer = ok true ∧ ((g.packets_emitted ||| g.bytes_emitted) ||| g.feedback.outstanding_bytes |||
          g.feedback.unacknowledged_bytes) = 0#u64 ∧ h.timer_ns = none ∧
        (waits = false → ∃ n, falcon.need s = ok n ∧ validate.card.status g.next_emission h.pacer_armed n stop = ok (.Ok ()))) := by
    by_cases silent : s.window.next = 0#u64
    · have stays : ¬s.window.next > 0#u64 := by rw [silent]; exact lt_irrefl _
      simp only [stays, ↓reduceIte] at run
      have run : (h.pacer_armed = true → waits = false) ∧ (do
          let peer ← falcon.new_receiver s.control s.config r.ack_timer_payload
          let b ← validate.falcon.sender_is_new s new'
          if b then
            let b1 ← validate.falcon.receiver_is_new r peer
            if b1 then
              if (g.packets_emitted ||| g.bytes_emitted ||| g.feedback.outstanding_bytes ||| g.feedback.unacknowledged_bytes) != 0#u64 then
                ok (core.result.Result.Err (toStr "has sent nothing but is not as at its start"))
              else if core.option.Option.is_some h.timer_ns then
                ok (core.result.Result.Err (toStr "has sent nothing but is not as at its start"))
              else if waits then ok (core.result.Result.Ok new')
              else do
                let n ← falcon.need s
                let r2 ← validate.card.status g.next_emission h.pacer_armed n stop
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf with
                | .Continue _ => ok (core.result.Result.Ok new')
                | .Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual falcon.FalconSender (core.convert.FromSame Str) residual
            else ok (core.result.Result.Err (toStr "has sent nothing but is not as at its start"))
          else ok (core.result.Result.Err (toStr "has sent nothing but is not as at its start"))) = ok (.Ok new) := by
        cases waits
        · exact ⟨fun _ => rfl, run⟩
        · cases armed : h.pacer_armed
          · rw [armed] at run
            refine ⟨nofun, ?_⟩
            cases status : g.next_emission.status <;> simp [status] at run <;> simpa using run
          · rw [armed] at run; simp at run
      obtain ⟨apart, run⟩ := run
      obtain ⟨peer, theirs, run⟩ := ran run
      obtain ⟨b, one, run⟩ := ran run
      cases b with
      | false => simp at run
      | true =>
      simp only [↓reduceIte] at run
      obtain ⟨b, two, run⟩ := ran run
      cases b with
      | false => simp at run
      | true =>
      simp only [↓reduceIte] at run
      split at run
      · simp at run
      rename_i counts
      split at run
      · simp at run
      rename_i timer
      have timer : h.timer_ns = none := by simpa using timer
      have counts : g.packets_emitted ||| g.bytes_emitted ||| g.feedback.outstanding_bytes ||| g.feedback.unacknowledged_bytes = 0#u64 := by
        simpa only [bne_iff_ne, ne_eq, not_not] using counts
      have last : new' = new ∧ (waits = false → ∃ n, falcon.need s = ok n ∧
          validate.card.status g.next_emission h.pacer_armed n stop = ok (.Ok ())) := by
        cases waits with
        | true => exact ⟨by simpa using run, nofun⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨n, asked, run⟩ := ran run
          obtain ⟨m, status, run⟩ := ran run
          cases m with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          | Ok u => exact ⟨by simpa [core.result.Result.Insts.CoreOpsTry.branch] using run, fun _ => ⟨n, asked, status⟩⟩
      refine ⟨last.1, fun on => ⟨silent, ?_⟩, fun _ => ⟨peer, theirs, one, two, counts, timer, last.2⟩⟩
      cases armed : h.pacer_armed with
      | false => rfl
      | true => rw [apart armed] at on; cases on
    · have moves : s.window.next > 0#u64 := by
        have : s.window.next.val ≠ 0 := fun h => silent (zero h rfl)
        show (0#u64).val < _
        simp; omega
      simp only [moves, ↓reduceIte] at run
      cases waits with
      | true => simp at run
      | false => exact ⟨by simpa using run, nofun, fun off => absurd off silent⟩
  obtain ⟨rfl, stage, rest⟩ := rest
  refine ⟨by rw [swift]; exact sound, checked, made, stage, fun silent => ?_⟩
  obtain ⟨peer, theirs, one, two, counts, timer, status⟩ := rest silent
  obtain ⟨first, fresh⟩ := sender_is_new_ran made one
  have both := receiver_is_new_ran theirs rfl two
  have words := congrArg UScalar.val counts
  obtain ⟨words, z4⟩ := none_set words
  obtain ⟨words, z3⟩ := none_set words
  obtain ⟨z1, z2⟩ := none_set words
  exact ⟨first, fresh, both ▸ theirs, zero z1 rfl, zero z2 rfl, zero z3 rfl, zero z4 rfl, timer, status⟩

end FalconProof
