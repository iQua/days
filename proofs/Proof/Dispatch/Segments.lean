import Proof.Dispatch.Fitting

/-! # The recorded TCP segments at the start of a run

`new` records the TCP segments of the image and drops what the receivers have
acknowledged. Each segment that stays has at least one byte and ends within its flow, and its flow has a
sender. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime HostArm
open TcpLedger (Ordered)

variable {im : Image} {mode : scalar.ObservationMode} {x : State}

/-- **The table of sent segments at the start.** The validator refuses an empty packet and a
    TCP segment that ends after its flow. -/
theorem Starts.segments (h : Starts im mode x) (sequenced : Sequenced im)
    (full : ∀ q ∈ im.initial_packets.val, ∀ d, q.kind = .TcpData d → 1 ≤ q.size_bytes.val) :
    HostArm.Segments im x.tcp_sent_segments where
  order := h.sorted
  sender := by
    intro e mem some'
    obtain ⟨s, inside⟩ := List.exists_mem_of_ne_nil _ some'
    obtain ⟨q, inQ, ⟨d, kind⟩, flow⟩ := h.segmented (P := fun l => ∀ e ∈ l.entries, ∀ s ∈ e.2.entries, ∃ q ∈ im.initial_packets.val,
      (∃ d, q.kind = .TcpData d) ∧ q.flow = e.1) (fun {l l' flow ack r} old run e mem s inside => by
        rcases TcpLedger.acknowledged_adds run e mem s inside with ⟨f, mf, same, t, it, _⟩ | ⟨p, none', _⟩
        · obtain ⟨q, mq, tcp, at'⟩ := old f mf t it
          exact ⟨q, mq, tcp, at'.trans same⟩
        · cases none') (fun l none' e mem => by rw [none'] at mem; cases mem) (fun q mq l l' r old run e mem s inside => by
        by_cases tcp : ∃ d, q.kind = .TcpData d
        · rcases TcpLedger.seeded_adds run e mem s inside with ⟨f, mf, same, t, it, _⟩ | ⟨q', mq', _, flow, _⟩
          · obtain ⟨p, mp, tcp', at'⟩ := old f mf t it
            exact ⟨p, mp, tcp', at'.trans same⟩
          · obtain rfl := List.mem_singleton.mp mq'
            exact ⟨q', mq, tcp, flow⟩
        · unfold tcp_ledger.seed_segment at run
          split at run
          case h_3 d kind => exact absurd ⟨d, kind⟩ tcp
          all_goals cases same run; exact old e mem s inside) e mem s inside
    obtain ⟨host, inH, g, sends, own⟩ := sequenced.2 q inQ d kind
    exact ⟨host, inH, g, sends, own.trans flow⟩
  within := by
    have ends : ∀ q ∈ im.initial_packets.val, ∀ d, q.kind = .TcpData d → ∀ s ∈ im.host_states.val,
        ∀ g ∈ s.generators.val, g.flow = q.flow → ∃ t, g.kind = .Tcp t ∧
          d.sequence.val + q.size_bytes.val ≤ t.total_bytes.val := by
      intro q mem d kind s host g sends flow
      have tcp := sequenced.1 q mem s host g sends flow
      cases sender : g.kind <;> simp only [sender] at tcp
      case Tcp t =>
        rcases tcp with none' | ⟨_, _, _, _, _, reads, inside, run⟩
        · simp [SwitchArm.edgeOf, kind] at none'
        · obtain ⟨r, run', iff⟩ := TcpProof.Admit.sequences t g.next_emission reads
          cases same (run'.symm.trans run)
          have allowed := iff.mp rfl q inside
          simp only [TcpProof.Admit.Allowed, kind, TcpHost.PacketAllowed] at allowed
          exact ⟨t, rfl, allowed.1⟩
      all_goals exact absurd kind (tcp d)
    -- One statement for each flow and each bound that the flow's packets of the image meet.
    have bounded : ∀ (flow : event.FlowId) (total : U64),
        (∀ q ∈ im.initial_packets.val, ∀ d, q.kind = .TcpData d → q.flow = flow →
          d.sequence.val + q.size_bytes.val ≤ total.val) → TcpLedger.Within flow total x.tcp_sent_segments := by
      intro flow total fits
      refine (h.segmented (P := fun l => Ordered l.entries ∧ TcpLedger.Within flow total l)
        (fun old run => ⟨(TcpLedger.acknowledged old.1 run).2, TcpLedger.acknowledged_within old.2 run⟩)
        (fun l none' => ⟨by rw [none']; exact .nil, fun e mem => by rw [none'] at mem; cases mem⟩) ?_).2
      intro q mem l l' r old run
      obtain ⟨aside, sorted⟩ := TcpLedger.seeded old.1 run
      refine ⟨sorted, ?_⟩
      by_cases tcp : ∃ d, q.kind = .TcpData d
      · obtain ⟨d, kind⟩ := tcp
        by_cases own : q.flow = flow
        · exact TcpLedger.seeded_within old.2 ⟨full q mem d kind, d, kind, fits q mem d kind own⟩ run
        · intro e inside is
          have kept := aside (fun f => decide (f = flow)) (by simpa using own)
          have there : e ∈ l'.entries.filter (fun e => decide (e.1 = flow)) := List.mem_filter.mpr ⟨inside, by simpa using is⟩
          exact old.2 e (List.mem_filter.mp (kept ▸ there)).1 is
      · unfold tcp_ledger.seed_segment at run
        split at run
        case h_3 d kind => exact absurd ⟨d, kind⟩ tcp
        all_goals cases same run; exact old.2
    intro e mem s inside
    refine ⟨?_, fun host inH g sends flow => ⟨?_, fun t kind => ?_⟩⟩
    · refine (bounded e.1 18446744073709551615#u64 (fun q inQ d kind _ => ?_) e mem rfl s inside).1
      obtain ⟨host, inH, g, sends, flow⟩ := sequenced.2 q inQ d kind
      obtain ⟨t, _, le⟩ := ends q inQ d kind host inH g sends flow
      have := t.total_bytes.hBounds
      scalar_tac
    · intro mtu total grid'
      have empty := bounded e.1 0#u64 (fun q inQ d kind own => by
        obtain ⟨t, sender, _⟩ := ends q inQ d kind host inH g sends (flow.trans own.symm)
        simp only [HostArm.grid, sender, reduceCtorEq] at grid') e mem rfl s inside
      have none' : s.1.val + s.2.size_bytes.val ≤ 0 := empty.2
      have := empty.1
      omega
    · refine (bounded e.1 t.total_bytes (fun q inQ d kind' own => ?_) e mem rfl s inside).2
      obtain ⟨t', kind'', le⟩ := ends q inQ d kind' host inH g sends (flow.trans own.symm)
      cases kind.symm.trans kind''
      exact le

end DispatchProof.Start
