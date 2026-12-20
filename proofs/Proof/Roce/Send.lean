import Proof.Roce.Write
import Proof.Roce.Answer

/-! Relate actual pacing updates to the first half of onTick. In
particular the high-water mark and the replay cursor need not coincide. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def afterSend (r : RoceGenerator) (q : U128) (pos d : U64) : RoceGenerator :=
  {advanced r q pos with rto_deadline_ns := d}

theorem Debit.outstanding {g : FlowGeneratorState} {r : RoceGenerator}
    {n pos packets : U64} {q : U128} (h : Debit g r n pos packets q)
    (ord : Sequence g r) (hp : r.next_psn.val < r.pacer.total_bytes.val) :
    r.snd_una.val < (firstSend g r pos packets).bytes_emitted.val := by
  have hn := h.size
  simp only [packetSize, senderConfig] at hn
  have hc := h.cursor
  have ha := ord.una
  have hm := ord.mtu
  unfold firstSend
  split <;> (try dsimp only) <;> omega

theorem paid_refines (g : FlowGeneratorState) (r : RoceGenerator) (id : PayloadId)
    (now n pos packets d : U64) (q : U128) (debit : Debit g r n pos packets q)
    (ord : Sequence g r) (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (fund : Funds r)
    (timer : if armOnSend g r then d.val = now.val + r.rto_ns.val
      else d = r.rto_deadline_ns) :
    (senderState (firstSend g r pos packets) (afterSend r q pos d),
      some (emitted (sentPacket g r n id))) =
      pay (senderConfig r) r.controller.current_rate_bps.val now.val (senderState g r) := by
  have okCost := fund.1
  have hi := debit.outstanding ord hp
  have front := ord.una
  have val := debit.size
  have cursor := debit.cursor
  have credit := debit.credit
  simp only [price, credited] at credit okCost
  simp only [pay, senderState, afterSend, advanced, deposit, emitted, sentPacket,
    show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl,
    show (senderConfig r).rtoNs = r.rto_ns.val from rfl, okCost, hp, ite_true,
    withDeadline, hi, and_true, credit, cursor, val]
  by_cases replay : r.next_psn.val < g.bytes_emitted.val
  · have ho := front.trans_lt replay
    simp [armOnSend, ho] at timer
    simp [firstSend, replay, ho, timer]
  · have ho : r.snd_una.val < r.next_psn.val + packetSize (senderConfig r) r.next_psn.val := by
      simpa [firstSend, replay, cursor, val] using hi
    simp only [firstSend, replay, ite_false, debit.count replay, decide_false, ho, cursor, val]
    by_cases on : r.rto_ns.val = 0 <;> by_cases active : r.snd_una.val < g.bytes_emitted.val <;>
      simp [armOnSend, on, active] at timer <;> simp [on, active, timer]

def sendFits (g : FlowGeneratorState) (r : RoceGenerator) (next sourced : U64)
    (node : NodeId) (count now : U64) : Prop :=
  credited r ≤ maxU128 ∧ (price r ≤ credited r →
    space node count next sourced ∧ (armOnSend g r → now.val + r.rto_ns.val ≤ maxU64))

structure Sent (g : FlowGeneratorState) (r : RoceGenerator) (next sourced : U64)
    (node : NodeId) (count now : U64) (g' : FlowGeneratorState) (r' : RoceGenerator)
    (k v : U64) (e : Option RoceEmission) (timer : Option U64) : Prop where
  view : (senderState g' r', e.map emitted) =
    pay (senderConfig r) r.controller.current_rate_bps.val now.val (senderState g r)
  fresh : charged node count next sourced k v (e.map RoceEmission.payload)
  deadline : timer.map UScalar.val = if e.isSome then sendTimer g r now else none
  config : senderConfig r' = senderConfig r
  control : r'.controller = r.controller
  kind : g'.kind = g.kind
  flow : g'.flow = g.flow
  token : r'.pacing_timer_payload = r.pacing_timer_payload
  armed : r'.pacer_armed = r.pacer_armed
  floor : r'.window_parked = r.window_parked
  una : r'.snd_una = r.snd_una
  before : r'.snd_una.val ≤ g'.bytes_emitted.val
  live : e.isSome = true → r'.snd_una.val < g'.bytes_emitted.val

theorem send_refines (g : FlowGeneratorState) (r : RoceGenerator)
    (next sourced : U64) (node : NodeId) (count now : U64) (flow : FlowId)
    (ord : Sequence g r) (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (fits : sendFits g r next sourced node count now) :
    ∃ e t g' r' k v, qp.send g r next sourced node count now flow =
      ok (.Ok (e, t), g', r', k, v) ∧ Sent g r next sourced node count now g' r' k v e t := by
  by_cases enough : price r ≤ credited r
  · obtain ⟨room, time⟩ := fits.2 enough
    obtain ⟨id, k, v, ha, fresh⟩ := allocate_refines node count next sourced room
    have fund : Funds r := ⟨enough, fits.1⟩
    obtain ⟨n, pos, packets, q, debit, step⟩ :=
      send_paid g r next sourced node count now flow ord hp fund id k v ha
    have hi := debit.outstanding ord hp
    have kind : (firstSend g r pos packets).kind = g.kind := by unfold firstSend; split <;> rfl
    have flowId : (firstSend g r pos packets).flow = g.flow := by unfold firstSend; split <;> rfl
    by_cases start : armOnSend g r
    · have hd := check_add now r.rto_ns
      rw [ite_eq_left (time start)] at hd
      obtain ⟨d, hd, vd⟩ := hd
      rw [startRto, ite_eq_left start, hd] at step
      exact ⟨_, _, _, _, _, _, step,
        paid_refines g r id now n pos packets d q debit ord hp fund (by simpa [start]),
        fresh, by simp [sendTimer, start, vd], rfl, rfl, kind, flowId, rfl, rfl, rfl, rfl, hi.le, fun _ => hi⟩
    · rw [startRto, ite_eq_right start] at step
      exact ⟨_, _, _, _, _, _, step,
        paid_refines g r id now n pos packets r.rto_deadline_ns q debit ord hp fund (by simp [start]),
        fresh, by simp [sendTimer, start], rfl, rfl, kind, flowId, rfl, rfl, rfl, rfl, hi.le, fun _ => hi⟩
  · obtain ⟨q, step, vq⟩ :=
      send_unfunded g r next sourced node count now flow hp fits.1 (Nat.lt_of_not_ge enough)
    refine ⟨_, _, _, _, _, _, step, ?_, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ord.una.trans ord.high, by simp⟩
    simp only [price, credited] at enough vq
    simp [pay, senderState, deposit, vq, hp, enough,
      show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl]
    exact ⟨rfl, rfl⟩

/-- Completeness on the checked-error side of the boundary. Only the
credit sum, payload allocation or deadline can be exhausted here. -/
theorem send_refused (g : FlowGeneratorState) (r : RoceGenerator)
    (next sourced : U64) (node : NodeId) (count now : U64) (flow : FlowId)
    (ord : Sequence g r) (hp : r.next_psn.val < r.pacer.total_bytes.val)
    (bad : ¬sendFits g r next sourced node count now) :
    ∃ err g' r' k v, qp.send g r next sourced node count now flow = ok (.Err err, g', r', k, v) ∧
      (err = .CounterOverflow node ∨ err = .PayloadSequenceOverflow node ∨
        err = .GeneratorTimeOverflow flow) := by
  by_cases fits : credited r ≤ maxU128
  · have enough : price r ≤ credited r :=
      Classical.byContradiction fun low => bad ⟨fits, fun h => (low h).elim⟩
    have fund : Funds r := ⟨enough, fits⟩
    by_cases room : space node count next sourced
    · have hd : ¬(armOnSend g r → now.val + r.rto_ns.val ≤ maxU64) :=
        fun good => bad ⟨fits, fun _ => ⟨room, good⟩⟩
      obtain ⟨start, late⟩ := not_imp.mp hd
      obtain ⟨id, k, v, ha, _⟩ := allocate_refines node count next sourced room
      obtain ⟨_, _, _, _, _, step⟩ :=
        send_paid g r next sourced node count now flow ord hp fund id k v ha
      have hc := check_add now r.rto_ns
      rw [ite_eq_right late] at hc
      rw [startRto, ite_eq_left start, hc] at step
      exact ⟨_, _, _, _, _, step, Or.inr (Or.inr rfl)⟩
    · have ha := allocate_exhausted node count next sourced room
      split at ha
      · obtain ⟨_, ha, _⟩ := ha
        obtain ⟨_, step, _⟩ := send_no_payload g r next sourced node count now flow hp fund _ _ _ ha
        exact ⟨_, _, _, _, _, step, Or.inl rfl⟩
      · obtain ⟨_, step, _⟩ := send_no_payload g r next sourced node count now flow hp fund _ _ _ ha
        exact ⟨_, _, _, _, _, step, Or.inr (Or.inl rfl)⟩
  · exact ⟨_, _, _, _, _, send_overflow g r next sourced node count now flow
      (Nat.lt_of_not_ge fits), Or.inl rfl⟩

end RoceProof
