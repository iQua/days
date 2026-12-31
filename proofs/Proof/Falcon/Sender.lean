import Proof.Falcon.Lose

/-!
# The sender of Falcon: its state, what may leave, and a packet that leaves
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec

/-- The time of the last event is `T`. The tick and the label of PLB are the caller's. -/
structure Sends (T : Nat) (s : falcon.FalconSender) (c : Config) (k : Nat) (m : FalconSpec.Sender) : Prop where
  params : Params s.config c
  packets : s.packets.val = c.packets
  control : Controls s.control c m.control
  window : Holds s.window k m.base m.packets
  room : min c.packets (min c.txWindow c.swift.maxCwndPackets) ≤ 2 ^ k
  next : m.base + m.packets.length ≤ c.packets
  /-- Only the base can wait as a probe. -/
  probe : ∀ (i : Nat) (p : Packet) (pr : Bool), m.packets[i]? = some p → p.place = .waiting pr → pr = (s.probe && decide (i = 0))
  probeOff : s.probe = true → ∃ p, m.packets[0]? = some p ∧ p.place ≠ .inFlight
  /-- One time for all timers of RACK. A sum above 64 bits is stored as the largest number. -/
  rack : ∃ R, s.rack_rto_ns.val = min R never ∧ ∀ (i : Nat) (p : Packet), m.packets[i]? = some p → p.place ≠ .acked →
    p.rackDueNs = if p.place = .inFlight ∧ m.base + i < s.rack_limit.val ∧ p.sentNs ≤ s.rack_sent_ns.val then some (p.sentNs + R)
      else none
  rackLimit : s.rack_limit.val ≤ m.base + 128
  rackSent : s.rack_sent_ns.val ≤ s.rack_xmit_ns.val
  rackOld : s.rack_limit.val = 0 ∨ s.rack_sent_ns.val < T
  rackXmit : s.rack_xmit_ns.val = m.rackXmitNs
  rackXmitLt : m.rackXmitNs = 0 ∨ m.rackXmitNs < T
  tlp : s.tlp_pto_ns.val = min m.tlpPtoNs never
  lastActivity : s.last_activity_ns.val = m.lastActivityNs
  sent : ∀ (i : Nat) (p : Packet), m.packets[i]? = some p → p.place = .inFlight → p.sentNs ≤ T
  departures : s.departures.val = m.departures
  lastSend : s.control.last_send_ns.val = m.lastSendNs
  hasSent : s.control.has_sent = decide (m.departures ≠ 0)
  probed : s.probed = m.probed
  failed : s.failed = m.failed
  time : T ≤ SwiftSpec.maxSwiftTimeNs

variable {T k : Nat} {s : falcon.FalconSender} {c : Config} {m : FalconSpec.Sender}

theorem max_time : swift.SWIFT_MAX_TIME_NS = ok (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)) := by
  have h := SwiftProof.swift_max_time_ns_ok
  rwa [show RustSwift.swift.SWIFT_MAX_TIME_NS = swift.SWIFT_MAX_TIME_NS by with_unfolding_all rfl] at h

theorem max_time_val : (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)).val = 2 ^ 56 - 1 := rfl

theorem lowestWaiting_index {ps : List Packet} {base psn : Nat} {probe : Bool} (h : lowestWaiting base ps = some (psn, probe)) :
    ∃ (i : Nat) (p : Packet), ps[i]? = some p ∧ p.place = .waiting probe ∧ psn = base + i := by
  induction ps generalizing base with
  | nil => simp [lowestWaiting] at h
  | cons p rest ih =>
    unfold lowestWaiting at h
    split at h
    · rename_i pr hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨0, p, by simp, by rw [hp, h.2], by omega⟩
    · obtain ⟨i, q, h1, h2, h3⟩ := ih h
      exact ⟨i + 1, q, by simpa using h1, h2, by omega⟩

/-! ## What may leave -/

def ChoiceIs (s : falcon.FalconSender) (k : Nat) (c : Config) (m : FalconSpec.Sender) : falcon.FalconChoice → Choice → Prop
  | .Again x, .again psn pr => x.val = psn ∧ pr = (s.probe && decide (x.val = m.base)) ∧
      ∃ (i : Nat) (p : Packet), m.packets[i]? = some p ∧ p.place = .waiting pr ∧ psn = m.base + i
  | .First, .first => m.packets.length < 2 ^ k ∧ m.next < c.packets
  | .Nothing, .nothing => True
  | _, _ => False

theorem limit_le {w n : Nat} (h : w ≤ n * SwiftSpec.Q16) (hn : 1 ≤ n) : FalconSpec.limit w ≤ n := by
  unfold FalconSpec.limit SwiftSpec.allowedPackets
  have : w / SwiftSpec.Q16 ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred (by decide), Nat.mul_comm]; omega
  omega

theorem choice_spec (h : Sends T s c k m) (hc : TxConfig c) :
    falcon.choice s ⦃ r => ChoiceIs s k c m r (choice c m) ⦄ := by
  unfold falcon.choice
  obtain ⟨f, hf, fv⟩ := SwiftProof.allowed_packets_refines s.control.fcwnd_q16
  obtain ⟨n, hn, nv⟩ := SwiftProof.allowed_packets_refines s.control.ncwnd_q16
  rw [allowed_same] at hf hn
  rw [hf, bind_ok, hn, bind_ok]
  rw [h.control.fcwnd] at fv
  rw [h.control.ncwnd] at nv
  have fv : f.val = limit m.control.fcwndQ16 := fv
  have nv : n.val = limit m.control.ncwndQ16 := nv
  have fle := limit_le h.control.fcwndHi hc.max_pos
  have hmax := hc.max_le
  have hmb : SwiftSpec.maxCwndPacketsBound = 65536 := rfl
  have hbase := h.window.baseEq
  have hnext := h.window.nextEq
  have hbd := h.window.bound
  have hpk := h.packets
  have htx := h.params.txWindow
  have hroom := h.room
  have ht := hc.txWindow
  step with lowest_waiting_spec h.window as ⟨o, ho⟩
  unfold choice
  rcases hl : lowestWaiting m.base m.packets with _ | ⟨psn, pr⟩
  · rw [hl] at ho
    cases o with
    | some x => simp at ho
    | none =>
      dsimp only
      have hu := h.window.unacknowledged
      have hcast : (UScalar.cast .U64 s.config.tx_window).val = c.txWindow := by
        rw [← htx]; simp
      simp only [lift, bind_ok]
      refine WP.spec_bind (Pₘ := fun r : U64 => r.val = min (limit m.control.fcwndQ16) c.txWindow) ?_ ?_
      · split
        case isTrue hlt =>
          have : f.val < (UScalar.cast .U64 s.config.tx_window).val := hlt
          simp only [WP.spec_ok]; omega
        case isFalse hge =>
          have : ¬ f.val < (UScalar.cast .U64 s.config.tx_window).val := hge
          simp only [WP.spec_ok]; omega
      intro most hmost
      have hfirst : mayLeaveFirst c m = (decide (m.base + m.packets.length < c.packets) &&
          decide (m.base + m.packets.length < m.base + most.val) && decide (dorc m.packets < n.val)) := by
        unfold mayLeaveFirst FalconSpec.Sender.next
        rw [hmost, nv]
      rw [hfirst]
      split
      case isFalse hge =>
        have : ¬ s.window.next.val < s.packets.val := hge
        simp only [WP.spec_ok]
        rw [show decide (m.base + m.packets.length < c.packets) = false by simp; omega]
        trivial
      case isTrue hlt =>
        have hlt : s.window.next.val < s.packets.val := hlt
        step as ⟨x, hx⟩
        rw [show decide (m.base + m.packets.length < c.packets) = true by simp; omega]
        split
        case isFalse hge =>
          have : ¬ s.window.next.val < x.val := hge
          simp only [WP.spec_ok]
          rw [show decide (m.base + m.packets.length < m.base + most.val) = false by simp; omega]
          trivial
        case isTrue h2 =>
          have h2 : s.window.next.val < x.val := h2
          rw [show decide (m.base + m.packets.length < m.base + most.val) = true by simp; omega]
          split
          case isFalse hge =>
            have : ¬ s.window.unacknowledged.val < n.val := hge
            simp only [WP.spec_ok]
            rw [show decide (dorc m.packets < n.val) = false by simp; omega]
            trivial
          case isTrue h3 =>
            have h3 : s.window.unacknowledged.val < n.val := h3
            simp only [WP.spec_ok]
            rw [show decide (dorc m.packets < n.val) = true by simp; omega]
            refine ⟨?_, by unfold FalconSpec.Sender.next; omega⟩
            omega
  · rw [hl] at ho
    cases o with
    | none => simp at ho
    | some x =>
      simp only [Option.map_some, Option.some.injEq] at ho
      dsimp only
      have hr := h.window.repeated
      obtain ⟨i, p, p1, p2, p3⟩ := lowestWaiting_index hl
      have hpr := h.probe i p pr p1 p2
      have hi : i < m.packets.length := (List.getElem?_eq_some_iff.mp p1).1
      step as ⟨y, hy⟩
      have hagain : mayLeaveAgain m psn = (decide (x.val < y.val) && decide (dorrc m.packets < n.val)) := by
        unfold mayLeaveAgain
        rw [nv, hy, hbase, fv, ho]
      rw [hagain]
      split
      case isFalse hge =>
        have : ¬ x.val < y.val := hge
        simp only [WP.spec_ok]
        rw [show decide (x.val < y.val) = false by simp; omega]
        trivial
      case isTrue h2 =>
        have h2 : x.val < y.val := h2
        rw [show decide (x.val < y.val) = true by simp; omega]
        split
        case isFalse hge =>
          have : ¬ s.window.repeated.val < n.val := hge
          simp only [WP.spec_ok]
          rw [show decide (dorrc m.packets < n.val) = false by simp; omega]
          trivial
        case isTrue h3 =>
          have h3 : s.window.repeated.val < n.val := h3
          simp only [WP.spec_ok]
          rw [show decide (dorrc m.packets < n.val) = true by simp; omega]
          refine ⟨ho, ?_, i, p, p1, p2, p3⟩
          rw [hpr]
          congr 1
          rw [decide_eq_decide]; omega

/-- What the card asks. -/
theorem need_spec (h : Sends T s c k m) (hc : TxConfig c) :
    falcon.need s ⦃ r => r = match need c m with
      | .finished => .Finished | .exhausted => .Exhausted | .rest => .Rest | .send => .Send ⦄ := by
  unfold falcon.need need
  have h1 := h.packets
  have h2 := h.window.baseEq
  have h3 := h.failed
  split
  case isTrue hle =>
    have : s.packets.val ≤ s.window.base.val := hle
    rw [ite_eq_left (show c.packets ≤ m.base by omega)]
    simp
  case isFalse hgt =>
    have : ¬ s.packets.val ≤ s.window.base.val := hgt
    rw [ite_eq_right (show ¬ c.packets ≤ m.base by omega), ← h3]
    split
    case isTrue => simp
    case isFalse =>
      step with choice_spec h hc as ⟨r, hr⟩
      revert hr
      cases r <;> cases choice c m <;> simp [ChoiceIs]

/-! ## A packet leaves -/

theorem ack_request_spec (h : Sends T s c k m) (hc : TxConfig c) (w : FalconWindow) (psn : U64) (hpsn : psn.val < 2 ^ 32)
    (hd : m.departures < 2 ^ 64 - 1) (probe : Bool) :
    falcon.ack_request { s with window := w } psn probe ⦃ r => r = ackRequest c m psn.val probe ⦄ := by
  unfold falcon.ack_request ackRequest
  have h1 := h.packets
  have h2 := h.control.fcwnd
  have h3 := h.params.arThreshold
  have h4 := h.params.arRate
  have h5 := h.departures
  have h6 := hc.arRate
  split
  case isTrue hp => simp [hp]
  case isFalse hp =>
    have hp : probe = false := by simpa using hp
    step as ⟨i, hi⟩
    split
    case isTrue he =>
      have he : i.val = s.packets.val := by rw [he]
      simp only [WP.spec_ok]
      rw [show decide (psn.val + 1 = c.packets) = true by simp; omega]; simp
    case isFalse he =>
      have he : i.val ≠ s.packets.val := fun hx => he (UScalar.eq_of_val_eq hx)
      rw [show decide (psn.val + 1 = c.packets) = false by simp; omega]
      split
      case isTrue ht =>
        have ht : s.control.fcwnd_q16.val ≤ s.config.ar_threshold_q16.val := ht
        simp only [WP.spec_ok]
        rw [show decide (m.control.fcwndQ16 ≤ c.arThresholdQ16) = true by simp; omega]; simp
      case isFalse ht =>
        have ht : ¬ s.control.fcwnd_q16.val ≤ s.config.ar_threshold_q16.val := ht
        rw [show decide (m.control.fcwndQ16 ≤ c.arThresholdQ16) = false by simp; omega]
        step as ⟨d, hd'⟩
        have hpow : 2 ^ c.arRate ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h6
        have hpos : 0 < 2 ^ c.arRate := Nat.pow_pos (by decide)
        obtain ⟨e, he', ev⟩ := success (U64.ShiftLeft_spec 1#u64 s.config.ar_rate (by rw [h4]; exact Nat.lt_of_le_of_lt h6 (by decide)))
        rw [he', bind_ok]
        have ev : e.val = 2 ^ c.arRate := by
          rw [ev.1, h4, Nat.shiftLeft_eq, show (1#u64).val = 1 from rfl, Nat.one_mul]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpow (by scalar_tac))
        step as ⟨g, hg⟩
        simp only [lift, bind_ok, WP.spec_ok, hp, Bool.false_or]
        have hand : (d &&& g).val = (m.departures + 1) % 2 ^ c.arRate := by
          rw [UScalar.val_and, show g.val = 2 ^ c.arRate - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, hd', h5]
        rw [decide_eq_decide, ← hand]
        constructor
        · intro hx; rw [hx]; rfl
        · intro hx; exact UScalar.eq_of_val_eq hx

/-- The bytes of a packet. -/
theorem bytes_spec (h : Sends T s c k m) (hc : TxConfig c) (psn : U64) (hp : psn.val < c.packets) :
    ∃ i r, psn * s.control.mtu_bytes = ok i ∧ swift.packet_size s.control.mtu_bytes s.control.total_bytes i = ok r ∧
      r.val = c.bytesOf psn.val := by
  have e1 : s.control.mtu_bytes.val = c.swift.mtuBytes := by rw [← h.control.config]; rfl
  have e2 : s.control.total_bytes.val = c.swift.totalBytes := by rw [← h.control.config]; rfl
  have hm := hc.mtu
  have hle : psn.val * c.swift.mtuBytes ≤ c.swift.totalBytes := by
    unfold Config.packets SwiftSpec.packetsForBytes SwiftSpec.divCeil at hp
    rw [ite_eq_right (by omega), Nat.lt_div_iff_mul_lt hm] at hp
    rw [Nat.mul_comm] at hp ⊢
    omega
  have hmax : s.control.total_bytes.val ≤ U64.max := by scalar_tac
  obtain ⟨i, hi, iv⟩ := success (U64.mul_spec (x := psn) (y := s.control.mtu_bytes) (by rw [e1]; omega))
  obtain ⟨r, hr, rv⟩ := SwiftProof.packet_size_refines s.control.mtu_bytes s.control.total_bytes i (by rw [iv, e1, e2]; exact hle)
  rw [show RustSwift.swift.packet_size = swift.packet_size by with_unfolding_all rfl] at hr
  exact ⟨i, r, hi, hr, by rw [rv, iv, e1, e2]; rfl⟩

/-- A repetition has a PSN below the first unsent packet before this step. The label comes from PLB. -/
def FrameIs (f : falcon.FalconFrame) (d : DataPacket) (next : Nat) : Prop :=
  f.bytes.val = d.bytes ∧ f.header.psn.val = d.psn ∧ f.header.t1_ns.val = d.t1Ns ∧ f.header.ack_request = d.ackRequest ∧
    f.header.eack_request = d.eackRequest ∧ f.repeated = decide (d.psn < next)

/-- What the step of the code gives: a refusal without a change, or the packet and the new state. -/
def FrameStep (T : Nat) (s : falcon.FalconSender) (c : Config) (k next : Nat)
    (r : core.result.Result falcon.FalconFrame falcon.FalconRefusal × falcon.FalconSender) :
    Except Refusal (FalconSpec.Sender × DataPacket) → Prop
  | .error _ => r = (.Err .Invalid, s)
  | .ok (m', d) => ∃ f, r.1 = .Ok f ∧ FrameIs f d next ∧ Sends T r.2 c k m'

theorem on_frame_spec (h : Sends T s c k m) (hc : TxConfig c) (pair : PlbSpec.Pair) (stop endNs : Nat) (now : U64)
    (hT : T ≤ now.val) (hnow : now.val ≤ SwiftSpec.maxSwiftTimeNs) (hd : m.departures < 2 ^ 64 - 1) :
    falcon.on_frame s now ⦃ r => FrameStep now.val s c k m.next r (onFrame c pair m stop now.val endNs) ⦄ := by
  unfold falcon.on_frame
  rw [max_time, bind_ok]
  have hmt : SwiftSpec.maxSwiftTimeNs = 2 ^ 56 - 1 := rfl
  have hnv : now.val < never := by unfold never; omega
  split
  case isTrue hgt =>
    have : (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)).val < now.val := hgt
    rw [max_time_val] at this; omega
  case isFalse _ =>
  step with choice_spec h hc as ⟨ch, hch⟩
  unfold onFrame
  have hbase := h.window.baseEq
  have hnext := h.window.nextEq
  have hbd := h.window.bound
  have hdep := h.departures
  have hpk := hc.packets
  have hnx := h.next
  obtain ⟨R, r1, r2⟩ := h.rack
  have hrackNow : ∀ x, ¬ (x < s.rack_limit.val ∧ now.val ≤ s.rack_sent_ns.val) := by
    intro x hx
    rcases h.rackOld with ho | ho <;> omega
  have hcontrol : Controls { s.control with last_send_ns := now, has_sent := true } c m.control :=
    { config := h.control.config, fcwnd := h.control.fcwnd, ncwnd := h.control.ncwnd, fabricMarker := h.control.fabricMarker
      nicMarker := h.control.nicMarker, direction := h.control.direction, directionLe := h.control.directionLe, gap := h.control.gap
      hasSample := h.control.hasSample, srtt := h.control.srtt, sdelay := h.control.sdelay, rto := h.control.rto
      fcwndLo := h.control.fcwndLo, fcwndHi := h.control.fcwndHi, ncwndLo := h.control.ncwndLo, ncwndHi := h.control.ncwndHi
      srttLe := h.control.srttLe, bytes := h.control.bytes }
  have hrackOld : s.rack_limit.val = 0 ∨ s.rack_sent_ns.val < now.val := by
    rcases h.rackOld with ho | ho
    · exact .inl ho
    · exact .inr (by omega)
  have hxlt : m.rackXmitNs = 0 ∨ m.rackXmitNs < now.val := by have := h.rackXmitLt; omega
  revert hch
  cases ch with
  | Nothing =>
    cases choice c m <;> simp [ChoiceIs]
    rfl
  | First =>
    cases choice c m <;> simp only [ChoiceIs, false_implies]
    rintro ⟨hroom, hlt⟩
    unfold FalconSpec.Sender.next at hlt
    step with ack_request_spec h hc s.window s.window.next (by omega) hd false as ⟨ar, har⟩
    step with send_first_spec h.window now hroom (by omega) hnv as ⟨w, hw, _⟩
    step as ⟨d, hd'⟩
    obtain ⟨i, sz, hi, hsz, szv⟩ := bytes_spec h hc s.window.next (by omega)
    rw [hi, bind_ok, hsz, bind_ok]
    simp only [lift, bind_ok, WP.spec_ok]
    have hcast : (UScalar.cast .U32 s.window.next).val = s.window.next.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; omega
    have hnn : s.window.next.val = m.next := hnext
    refine ⟨_, rfl, ⟨by rw [szv, hnn], by rw [hcast, hnn], rfl, by rw [har, hnn], rfl, by simp⟩, ?_⟩
    have hprobe : s.probe = true → m.packets ≠ [] := by
      intro hp hc
      obtain ⟨p, hp1, _⟩ := h.probeOff hp
      rw [hc] at hp1; simp at hp1
    constructor
    case params => exact h.params
    case packets => exact h.packets
    case control => exact hcontrol
    case window => exact hw
    case room => exact h.room
    case next => show m.base + (m.packets ++ _).length ≤ _; rw [List.length_append]; simp; omega
    case probe =>
      intro i p pr hp hw
      rcases getElem?_snoc hp with ⟨_, hp⟩ | ⟨_, rfl⟩
      · exact h.probe i p pr hp hw
      · cases hw
    case probeOff =>
      intro hp
      obtain ⟨p, p1, p2⟩ := h.probeOff hp
      refine ⟨p, ?_, p2⟩
      show (m.packets ++ _)[0]? = _
      rw [List.getElem?_append_left (List.length_pos_iff.mpr (hprobe hp))]; exact p1
    case rack =>
      refine ⟨R, r1, fun i p hp ha => ?_⟩
      rcases getElem?_snoc hp with ⟨_, hp⟩ | ⟨rfl, rfl⟩
      · exact r2 i p hp ha
      · dsimp only
        rw [ite_eq_right (fun hc => hrackNow _ hc.2)]
    case rackLimit => exact h.rackLimit
    case rackSent => exact h.rackSent
    case rackOld => exact hrackOld
    case rackXmit => exact h.rackXmit
    case rackXmitLt => exact hxlt
    case tlp => exact h.tlp
    case lastActivity => rfl
    case sent =>
      intro i p hp hf
      rcases getElem?_snoc hp with ⟨_, hp⟩ | ⟨_, rfl⟩
      · have := h.sent i p hp hf; omega
      · exact Nat.le_refl _
    case departures => show d.val = m.departures + 1; omega
    case lastSend => rfl
    case hasSent => show true = decide (m.departures + 1 ≠ 0); simp
    case probed => rfl
    case failed => exact h.failed
    case time => exact hnow
  | Again psn =>
    cases choice c m <;> simp only [ChoiceIs, false_implies]
    rename_i x pr
    rintro ⟨hx, hpr, i, p, p1, p2, p3⟩
    have hi : i < m.packets.length := (List.getElem?_eq_some_iff.mp p1).1
    have hpv : psn.val = m.base + i := by omega
    have hw0 := h.window.places
    -- Whether it leaves as a probe.
    have hprobe : (if s.probe = true then ok (s.window, decide (psn = s.window.base)) else ok (s.window, false)) =
        ok (s.window, pr) := by
      have : (psn = s.window.base) ↔ psn.val = m.base := by
        rw [← hbase]; exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
      rw [hpr]
      split
      case isTrue hp => simp [hp, this]
      case isFalse hp => simp [hp]
    rw [hprobe, bind_ok]
    step with ack_request_spec h hc s.window psn (by omega) hd pr as ⟨ar, har⟩
    step with send_again_spec h.window p1 p2 psn now hpv hnv as ⟨w, hw⟩
    have hb2 : (if pr = true then ok false else ok s.probe : Result Bool) = ok (s.probe && !pr) := by
      cases pr <;> cases s.probe <;> simp
    rw [hb2, bind_ok]
    step as ⟨d, hd'⟩
    obtain ⟨b, sz, hb, hsz, szv⟩ := bytes_spec h hc psn (by omega)
    rw [hb, bind_ok, hsz, bind_ok]
    simp only [lift, bind_ok, WP.spec_ok]
    have hcast : (UScalar.cast .U32 psn).val = psn.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp; omega
    have hrepeat : x < m.next := by unfold FalconSpec.Sender.next; omega
    refine ⟨_, rfl, ⟨by rw [szv, hx], by rw [hcast, hx], rfl, by rw [har, hx], rfl, (decide_eq_true hrepeat).symm⟩, ?_⟩
    have hmod : m.packets.modify (x - m.base) (fun p => { p with place := .inFlight, sentNs := now.val }) =
        m.packets.set i { p with place := .inFlight, sentNs := now.val } := by
      rw [show x - m.base = i by omega]
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_modify, List.getElem?_set]
      by_cases hj : i = j
      · subst hj; rw [p1, ite_eq_left rfl, ite_eq_left hi]; simp
      · simp [hj]
    have hprack : p.rackDueNs = none := by
      rw [r2 i p p1 (by rw [p2]; exact fun hc => by cases hc), ite_eq_right (fun hc => by rw [p2] at hc; cases hc.1)]
    show Sends now.val _ c k { m with packets := m.packets.modify _ _, lastActivityNs := _, probed := _, departures := _, lastSendNs := _
                                      pacer := _ }
    rw [hmod]
    constructor
    case params => exact h.params
    case packets => exact h.packets
    case control => exact hcontrol
    case window => exact hw
    case room => exact h.room
    case next => show m.base + (m.packets.set _ _).length ≤ _; rw [List.length_set]; exact hnx
    case probe =>
      intro j q qr hq hqw
      rcases getElem?_set' p1 hq with ⟨_, rfl⟩ | ⟨hj, hq⟩
      · cases hqw
      · have h1 := h.probe j q qr hq hqw
        have h2 := h.probe i p pr p1 p2
        show qr = (s.probe && !pr && decide (j = 0))
        rw [h1, h2]
        by_cases h0 : j = 0
        · have : i ≠ 0 := by omega
          simp [h0, this]
        · simp [h0]
    case probeOff =>
      intro hp
      have hp : (s.probe && !pr) = true := hp
      rw [Bool.and_eq_true] at hp
      obtain ⟨q, q1, q2⟩ := h.probeOff hp.1
      have hpri := h.probe i p pr p1 p2
      have hi0 : i ≠ 0 := by
        intro h0; rw [hpri, hp.1, h0] at hp; simp at hp
      refine ⟨q, ?_, q2⟩
      show (m.packets.set _ _)[0]? = _
      rw [List.getElem?_set, ite_eq_right hi0]; exact q1
    case rack =>
      refine ⟨R, r1, fun j q hq ha => ?_⟩
      rcases getElem?_set' p1 hq with ⟨_, rfl⟩ | ⟨hj, hq⟩
      · dsimp only
        rw [hprack, ite_eq_right (fun hc => hrackNow _ hc.2)]
      · exact r2 j q hq ha
    case rackLimit => exact h.rackLimit
    case rackSent => exact h.rackSent
    case rackOld => exact hrackOld
    case rackXmit => exact h.rackXmit
    case rackXmitLt => exact hxlt
    case tlp => exact h.tlp
    case lastActivity => rfl
    case sent =>
      intro j q hq hf
      rcases getElem?_set' p1 hq with ⟨_, rfl⟩ | ⟨hj, hq⟩
      · exact Nat.le_refl _
      · have := h.sent j q hq hf; omega
    case departures => show d.val = m.departures + 1; omega
    case lastSend => rfl
    case hasSent => show true = decide (m.departures + 1 ≠ 0); simp
    case probed => rfl
    case failed => exact h.failed
    case time => exact hnow

end FalconProof
