import Proof.Dispatch.BbrBoards
import Proof.Dispatch.TcpInside

/-! # The first packet of a sender with BBR

A constant-rate source and a TCP sender have one packet in the image, which leaves with the event that starts the flow. `tcp::initial` counts
it, and then the start of BBR follows in the same call. Between the two there is data in flight without a timer, so the sender is `Kept` and
not yet `Steady`. -/

namespace DispatchProof.BbrCall

open Aeneas Aeneas.Std Result RustTime
open Completion HostArm
open SackProof (Gen Rep senderOf controlOf segmentOf)
open BbrProof.Host
open RustTime.image (HostState)
open RustTime.scalar.host.bbr (Step Input)

/-- The first packet moves SND.NXT by one whole packet. -/
theorem Kept.charged {s t : Gen} {b : SackProof.Board} (k : Kept s b) (within : s.next_sequence.val ≤ s.total_bytes.val)
    (next : t.next_sequence.val = s.next_sequence.val + min s.mss_bytes.val (s.total_bytes.val - s.next_sequence.val))
    (same : t = { s with next_sequence := t.next_sequence, bytes_in_flight := t.bytes_in_flight, last_attempt := t.last_attempt }) :
    Kept t b := by
  obtain ⟨rep, ⟨r, reno, point⟩, limited, edge⟩ := k
  rw [same]
  refine ⟨fun tm => ?_, ⟨r, reno, by dsimp only; omega⟩, limited, ?_⟩
  · have R := rep tm
    have st : (senderOf { s with next_sequence := t.next_sequence } b tm).Sound ∧ s.next_sequence.val ≤ t.next_sequence.val := by
      refine ⟨?_, by omega⟩
      by_cases more : s.next_sequence.val < s.total_bytes.val
      · have new : (senderOf s b tm).sendNew = some (senderOf { s with next_sequence := t.next_sequence } b tm,
            ⟨s.next_sequence.val, t.next_sequence.val - s.next_sequence.val, false⟩) := by
          have eq : (senderOf s b tm).sendNew = some ({ senderOf s b tm with nxt := min (s.next_sequence.val + (senderOf s b tm).smss) s.total_bytes.val },
              ⟨s.next_sequence.val, min (s.next_sequence.val + (senderOf s b tm).smss) s.total_bytes.val - s.next_sequence.val, false⟩) :=
            ite_eq_left more
          have stop : min (s.next_sequence.val + (senderOf s b tm).smss) s.total_bytes.val = t.next_sequence.val := by
            have : (senderOf s b tm).smss = s.mss_bytes.val := R.mss.symm
            rw [this]; omega
          rw [eq, stop]; rfl
        exact (SackSpec.Sender.sendNew_step R.sound new).1.sound
      · have eq : t.next_sequence = s.next_sequence := UScalar.eq_of_val_eq (by omega)
        rw [eq]; exact R.sound
    refine ⟨R.good, st.1, R.ready, R.mss, R.room, ?_⟩
    have m : (senderOf { s with next_sequence := t.next_sequence } b tm).mode = (senderOf s b tm).mode := SackSpec.Sender.mode_congr rfl rfl
    change b.again.val = if (senderOf { s with next_sequence := t.next_sequence } b tm).mode = .ordinary then 0 else _
    rw [m, R.again]
    split_ifs with o
    · rfl
    · exact (SackSpec.bare_beyond (R.sound.high o) st.2 R.sound.una).symm
  · change BbrProof.Edge s.mss_bytes.val s.total_bytes.val t.next_sequence.val
    by_cases more : s.next_sequence.val < s.total_bytes.val
    · obtain ⟨k, start⟩ := edge.start more
      rw [show t.next_sequence.val = min (k * s.mss_bytes.val + s.mss_bytes.val) s.total_bytes.val by omega]
      exact BbrProof.Edge.stop
    · rw [show t.next_sequence.val = s.next_sequence.val by omega]; exact edge

variable {src : Source} {host host' : HostState} {pos : Usize} {step : Step}

/-- **The step that begins a flow after its first packet.** The host has the sender of the packet, and the rows of the image. -/
theorem first_went {gen g0 : Generator} {s g : Tcp} (position : host.generators.val[pos.val]? = some gen) (flow : gen.flow = src.flow)
    (kind : gen.kind = .Tcp g) (kind0 : g0.kind = .Tcp s) (flow0 : g0.flow = src.flow) (within : s.next_sequence.val ≤ s.total_bytes.val)
    (next : g.next_sequence.val = s.next_sequence.val + min s.mss_bytes.val (s.total_bytes.val - s.next_sequence.val))
    (same : g = { s with next_sequence := g.next_sequence, bytes_in_flight := g.bytes_in_flight, last_attempt := g.last_attempt })
    (active : ∀ t, g.active_timer = some t → g.highest_ack.val < g.next_sequence.val)
    (boards : Boarded [g0] (scores host.tcp_receivers)) (run : scalar.host.bbr.step src host pos .Start = ok (.Ok step, host')) :
    ∃ a o out, a.gen = gen ∧ a.tcp = g ∧
      Went src host pos a a.tcp.active_timer a.table.live 0 none step host' o out ∧ o.tcp.highest_ack = a.tcp.highest_ack ∧
      step.superseded = none := by
  obtain ⟨a, at', rfl, rfl⟩ := at_of_ran position flow kind run
  have kept : Kept s a.board := by
    obtain ⟨t, bbr, entries⟩ := at'.bbr
    obtain ⟨alone, _, paced⟩ := boards ⟨a.table.senders, a.table.bbr⟩ (by rw [at'.mode]; rfl)
    obtain ⟨_, each⟩ := paced t bbr
    obtain ⟨b, own, steady⟩ := each g0 (by simp) s a.row kind0 (by rw [flow0, entries]; simp)
    dsimp only at own alone
    rw [flow0, at'.senders] at own
    rw [at'.senders] at alone
    exact sole alone own ▸ steady.kept
  have kept := kept.charged within next same
  obtain ⟨o, out, L, H, una, none'⟩ := start_held at' kept active run
  exact ⟨a, o, out, rfl, rfl, ⟨at', L, H, fun _ => id, kept⟩, una, none'⟩

end DispatchProof.BbrCall
