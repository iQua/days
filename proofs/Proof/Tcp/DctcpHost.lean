import Proof.Tcp.Send
import Proof.Queue.Service

/-! RFC 8257 §3.3 at the TCP host. The observation is indexed by the actual
sender byte interval. Feedback moves its left edge, sending moves its right
edge, and a timeout changes neither. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpSpec TcpHost Ledger Bank
open Aeneas.Std.alloc.vec (Vec)

set_option maxHeartbeats 1000000

/-- The single-threshold profile is an admitted Q1 ramp. Overflow drops
first. On a TCP data attempt the decision is independent of the random
draw, including at exactly K bytes waiting after admission. -/
theorem dctcp_data_action (p : model.EcnRampPolicy) (capacity k : ℕ)
    (step : QueueProof.ramp (EcnProof.cfg p) = Dctcp.stepPort capacity k)
    (positive : 1 ≤ k) (space : k ≤ capacity)
    (q : U64) (pkt : Packet) (h : image.TcpDataHeader) (data : pkt.kind = .TcpData h)
    (seed node slot payload : U64) :
    let depth := q.val + pkt.size_bytes.val
    scalar.ecn_ramp_action p q pkt seed node slot payload =
      ok (QueueProof.answer (if QueueSpec.maxWord < depth ∨ capacity < depth then .drop
        else if depth < k then .enqueue else .mark)) := by
  intro depth
  have valid := (QueueProof.policy_spec p).mpr (by
    rw [step]
    simp [Dctcp.stepPort, QueueSpec.Ramp.admissible, positive, space]
    exact positive.trans space)
  have capable : EcnProof.data pkt.kind = true := by rw [data]; rfl
  let u := QueueSpec.variate seed.val node.val slot.val payload.val
  have bound : u < QueueSpec.word := QueueProof.mix_lt _
  have hi : (u : ℚ) / (QueueSpec.word : ℚ) < 1 := by
    rw [div_lt_one (by norm_num [QueueSpec.word])]
    exact_mod_cast bound
  have lo : 0 ≤ (u : ℚ) / (QueueSpec.word : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [QueueProof.ecn_action_spec p valid, step, capable]
  have cap : (Dctcp.stepPort capacity k).capacity = capacity := rfl
  simp only [QueueSpec.Ramp.decide, cap, dctcp_threshold, true_and]
  unfold depth
  unfold u at hi lo
  by_cases low : q.val + pkt.size_bytes.val < k
  · simp only [low, ↓reduceIte, not_lt.mpr lo]
  · simp only [low, ↓reduceIte, hi]

/-- A DCTCP ACK's stored bit denotes ECE. Even on an ECN ramp the queue
cannot turn it on or clear it. The AQM record preserves both values,
including when capacity forces a drop. -/
theorem dctcp_ack_unmarked (p : model.EcnRampPolicy)
    (valid : ecn_ramp.ecn_ramp_policy_check p = ok (.Ok ()))
    (q : U64) (pkt : Packet) (h : image.TcpAckHeader) (ack : pkt.kind = .TcpAck h)
    (seed slot : U64) (e : event.Event) :
    ∃ a r, scalar.ecn_ramp_action p q pkt seed e.target slot e.payload = ok (QueueProof.answer a) ∧
      a ≠ .mark ∧ (QueueRole.packetOf pkt).after a = QueueRole.packetOf pkt ∧
      scalar.queue.aqm_record e slot q pkt p (QueueProof.answer a) = ok r ∧
      r.action = QueueRole.traceAction a ∧ r.ecn_before = pkt.ecn_marked ∧
      r.ecn_after = pkt.ecn_marked := by
  let a := (QueueProof.ramp (EcnProof.cfg p)).decide (EcnProof.data pkt.kind) q.val
    pkt.size_bytes.val (QueueSpec.variate seed.val e.target.val slot.val e.payload.val)
  have nonData : EcnProof.data pkt.kind = false := by rw [ack]; rfl
  have no : a ≠ .mark := by
    simp only [a, QueueSpec.Ramp.decide, nonData, Bool.false_eq_true, false_and, ↓reduceIte]
    split <;> intro eq <;> cases eq
  have unchanged : (QueueRole.packetOf pkt).after a = QueueRole.packetOf pkt := by
    cases choice : a with
    | enqueue => rfl
    | drop => rfl
    | mark => exact False.elim (no choice)
  obtain ⟨r,run,_,_,_,_,_,action,fields⟩ := QueueRole.aqm_record_spec e slot q pkt p a
  simp only [QueueSpec.aqmRow, unchanged, Option.some.injEq] at fields
  exact ⟨a,r,QueueProof.ecn_action_spec p valid _ _ _ _ _ _,no,unchanged,run,action,
    (congrArg QueueSpec.AqmRow.ceBefore fields).symm, (congrArg QueueSpec.AqmRow.ceAfter fields).symm⟩

structure Observes (s : Sender) (d : Dctcp.State) : Prop where
  controller : controlOf s.control = .dctcp d
  window : d.window.Valid s.highest_ack.val s.next_sequence.val

/-- Exactly the observation premise supplied by the extracted validator
when the receiver echoes CE. Each preserved observation re-establishes it. -/
theorem observes_iff (s : Sender) :
    validate.tcp.dctcp s true = ok true ↔ ∃ d, Observes s d := by
  obtain ⟨b,run,accepted⟩ := dctcp_admission s true
  rw [run, ok.injEq, accepted]
  constructor
  · intro valid
    cases eq : s.control with
    | Reno _ => simp [EchoValid, eq] at valid
    | Cubic _ => simp [EchoValid, eq] at valid
    | Dctcp r w =>
      rw [EchoValid, eq] at valid
      exact ⟨⟨renoOf r,windowOf w⟩,by simp only [eq, controlOf],valid.2⟩
  · rintro ⟨d,ctrl,win⟩
    cases eq : s.control with
    | Reno _ => simp [eq, controlOf] at ctrl
    | Cubic _ => simp [eq, controlOf] at ctrl
    | Dctcp r w =>
      simp only [eq, controlOf, Control.dctcp.injEq] at ctrl
      subst d
      rw [EchoValid, eq]
      exact ⟨rfl,win⟩

/-- On progress the pre-ACK flight and the credited bytes recover SND.NXT,
including when the wire ACK was clipped. A duplicate can signal loss, but
neither a duplicate nor an old ACK contributes to the observation. -/
theorem ActionResult.dctcp {s t : Sender} {a : Action} {h : AckHeader} {now : U64}
    {d : Dctcp.State} (p : ActionResult s t a now.val (onAck s h now)) (obs : Observes s d) :
    let out := Dctcp.feedback d s.highest_ack.val s.next_sequence.val h.acknowledgment.val
      now.val h.echoed_sent_time_ns.val h.ece
    Observes t out.1 ∧ update s now.val (onAck s h now) = (.dctcp out.1, out.2) := by
  intro out
  have hist := p.detail
  have enabled := mode_of_admission s true ((observes_iff s).mpr ⟨d,obs⟩)
  have step : update s now.val (onAck s h now) = (.dctcp out.1, out.2) ∧
      out.1.window.Valid t.highest_ack.val t.next_sequence.val := by
    rw [p.frame.next]
    simp only [out, Dctcp.feedback, onAck, TcpHost.feedback, enabled, Bool.true_and] at hist ⊢
    by_cases adv : s.highest_ack.val < min h.acknowledgment.val s.next_sequence.val
    · have sent := min_le_right h.acknowledgment.val s.next_sequence.val
      have nxt := dctcp_nxt adv sent (fits _)
      simp only [adv, ↓reduceIte, History] at hist
      simp only [adv, ↓reduceIte]
      constructor
      · simp only [update, reaction, obs.controller, Control.newAck, nxt]
      · rw [hist.1]
        exact dctcp_progress_valid (s := d) obs.window adv sent (fits _) h.ece
    simp only [adv, ↓reduceIte] at hist ⊢
    by_cases dup : min h.acknowledgment.val s.next_sequence.val = s.highest_ack.val ∧
        s.highest_ack.val < s.next_sequence.val
    · simp only [ite_eq_left dup, History] at hist
      simp only [ite_eq_left dup]
      constructor
      · simp only [update, reaction, obs.controller, Control.dupAck]
      · rw [hist.1]
        exact obs.window
    · simp only [ite_eq_right dup, History] at hist
      simp only [ite_eq_right dup]
      constructor
      · simp only [update, obs.controller]
      · rw [hist]
        exact obs.window
  exact ⟨⟨p.ctrl.trans (congrArg Prod.fst step.1), step.2⟩, step.1⟩

/-- Actual feedback and commit, including the observation, timer retirement,
ledger, retry, fill, stage and optional typed transition record. -/
theorem dctcp_feedback {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
    {read : L → Flow → Option S}
    (c : Contract ops view read) (l : L) (cs : Vec Cancel) (rs : Vec Record) (node : Node)
    (key : Key) (h : AckHeader) (stage full : Bool) (g : Gen) (s : Sender) (d : Dctcp.State)
    (kind : g.kind = .Tcp s) (v : Valid s) (time : Timed s) (obs : Observes s d)
    (tiled : Tiled s.highest_ack.val s.next_sequence.val (reservedSize s g.next_emission)
      (content view read l g.flow))
    (count : g.feedback.arrivals.val < Host.word) (room : cs.length < Usize.max)
    (space : rs.length < Usize.max) :
    ∃ a t n l' cs' rs',
      let reserved := Admit.scheduled g.next_emission.status
      let note := report node key g.flow s t a reserved stage
      let i := onAck s h key.time_ns
      let out := Dctcp.feedback d s.highest_ack.val s.next_sequence.val h.acknowledgment.val
        key.time_ns.val h.echoed_sent_time_ns.val h.ece
      let expected := respond s.highest_ack.val s.total_bytes.val out.2
        out.1.reno.phase out.1.reno.recover i
      scalar.tcp.feedback true node key g.flow h stage g = ok (.Ok note, stored (arrived g n) t) ∧
      scalar.tcp.commit ops l cs rs node g.flow full note = ok (.Ok (),l',cs',rs') ∧
      n.val = g.feedback.arrivals.val + 1 ∧ ActionResult s t a key.time_ns.val i ∧
      Observes t out.1 ∧ update s key.time_ns.val i = (.dctcp out.1, out.2) ∧
      Timed t ∧ Admit.Balanced t (stored (arrived g n) t).feedback ∧
      content view read l' = trimmed (content view read l) g.flow note.through ∧
      Tiled t.highest_ack.val t.next_sequence.val (reservedSize t g.next_emission)
        (content view read l' g.flow) ∧
      cs'.val = cs.val ++ (note.superseded.map (cancel node)).toList ∧
      rs'.val = rs.val ++ (if full then note.transition.toList else []) ∧
      (∀ r ∈ note.request, (∀ k ∈ r.retry, Gap t k) ∧
        ((reservedSize t g.next_emission).isSome → r.fill = false)) ∧
      note.through.map UScalar.val = expected.retire ∧
      note.superseded = (if expected.cancel then s.active_timer else none) ∧
      note.request.map requestOf = plan reserved i expected ∧
      (∀ r ∈ note.request, r.reserved = reserved) ∧
      note.stage_completed = (stage && expected.retire.any (fun k => decide (s.total_bytes.val ≤ k))) ∧
      note.transition.map (fun r => input r.input) = i := by
  obtain ⟨a,t,n,l',cs',rs',call,cmd,inc,p,live,bal,ledger,tile,cancels,rows,requests⟩ :=
    ack_arrival c l cs rs node key h stage full g s kind v time tiled count room space
  rw [mode_of_admission s true ((observes_iff s).mpr ⟨d,obs⟩)] at call
  obtain ⟨state,step⟩ := p.dctcp obs
  have result := effect s t a _ node key g.flow (Admit.scheduled g.next_emission.status) stage p
  simp only [response, step, Control.phase, Control.recover] at result
  exact ⟨a,t,n,l',cs',rs',call,cmd,inc,p,state,step,live,bal,ledger,tile,cancels,rows,requests,result⟩

/-- A stale timer leaves the entire generator intact. A live expiry invokes
NewReno loss handling and backoff while retaining the observation. -/
theorem dctcp_timeout (g : Gen) (node : Node) (e : Expiry) (s : Sender) (d : Dctcp.State)
    (kind : g.kind = .Tcp s) (v : Valid s) (time : Timed s) (obs : Observes s d) :
    ∃ event g', scalar.tcp.timeout g node e = ok (event,g') ∧
      match event with
      | none => fires e g = false ∧ g' = g
      | some r => fires e g = true ∧ LossResult g node e r g' ∧
        ∃ t, g'.kind = .Tcp t ∧ Valid t ∧ Timed t ∧
          Observes t (Dctcp.expiry d s.bytes_in_flight.val s.next_sequence.val) := by
  by_cases fired : fires e g = true
  · have good : Good g := by
      intro u eq
      rw [kind, image.FlowGeneratorKind.Tcp.injEq] at eq
      exact eq ▸ v
    obtain ⟨r,g',run,result⟩ := timeout g node e good fired
    obtain ⟨u,tm,c,rto,eq,timer,_,_,_,after,backoff,ctrl,valid⟩ := result.effect
    rw [kind, image.FlowGeneratorKind.Tcp.injEq] at eq
    subst u
    rw [obs.controller] at ctrl
    exact ⟨some r,g',run,fired,result,expired s c rto,by rw [after],valid,
      time.expired timer backoff c,ctrl,obs.window⟩
  · have miss := Bool.eq_false_iff.mpr fired
    exact ⟨none,g,timeout_miss g node e miss,miss,rfl⟩

/-- A reserved send or any other advance of SND.NXT preserves the same window. -/
theorem Observes.advance {s : Sender} {d : Dctcp.State} (obs : Observes s d)
    (seq flight id : U64) (mono : s.next_sequence.val ≤ seq.val) :
    Observes (Host.advance s seq flight id) d := by
  obtain ⟨alpha,marked,acked,lo,hi⟩ := obs.window
  exact ⟨obs.controller,alpha,marked,acked,lo,hi.trans mono⟩

/-- Applies to every batch produced by `prepare_and_record`, including a
retransmission, a fill with new data and installation of the next timer. -/
theorem BatchResult.dctcp {x : Source} {s t : Sender} {c a c' a' : U64} {ps : Packets}
    {r : Retry} {fill : Bool} {d : Dctcp.State}
    (b : BatchResult x s c a r fill t c' a' ps) (obs : Observes s d) (tm : Option Timer) :
    Observes (armed t tm) d := by
  have mono : s.next_sequence.val ≤ t.next_sequence.val := by rw [b.seq]; omega
  have state := obs.advance t.next_sequence t.bytes_in_flight t.last_attempt mono
  rw [← b.frame] at state
  cases tm <;> exact ⟨state.controller,state.window⟩

end TcpProof.Host
