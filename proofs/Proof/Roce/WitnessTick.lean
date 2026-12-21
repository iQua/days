import Proof.Roce.WitnessEntry
import Proof.Roce.Trace
import Proof.Roce.HostTimeout

/-! Run the host theorems on the two observed ticks and the intervening
live deadline. Match controller counts at the half-open phase-one cut. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std Result RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open DcqcnProof LeanGuard.Days LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)
open PfcControl.HostRole (Advanced Armed frozen phase_one_refines snapshot_refines)

theorem same_controller {c d : DcqcnController}
    (same : c.config = d.config) (h : state c = state d) : c = d := by
  cases c
  cases d
  simp only [state, Dcqcn.State.mk.injEq] at h
  simp only [DcqcnController.mk.injEq, UScalar.eq_equiv]
  exact ⟨same, h⟩

def priority : ClassRead Unit := ⟨fun _ _ => ok (.Ok flow.priority)⟩

def phase (p : Pair) (e : Event) :=
  Dcqcn.materialize (cfg p.r.controller.config) (state p.r.controller)
    (Dcqcn.later e.key.time_ns.val 1)

def Ticked (p q : Pair) (e : Event) (packet : PacketDescriptor) (data : RoceDataHeader)
    (diagnostic : Dcqcn.Counts) (deadline : Nat) : Prop :=
  let r := consumed p.r q.r.controller
  let result := hostTick p.g p.r q.r.controller e stop false
  phase p e = (state q.r.controller, diagnostic) ∧
  freshPayload e.target nodes p.src.next p.src.sourced packet.id q.src.next q.src.sourced ∧
  packet.kind = .RoceData data ∧ data.sent_time_ns = e.key.time_ns ∧
  result.state = senderState q.g q.r ∧
  result.emission = some ⟨data.psn.val, packet.size_bytes.val, data.retransmission⟩ ∧
  windowFloor q.g q.r = RoceSpec.tickFloor (senderConfig p.r) e.key.time_ns.val false false result ∧
  RoceSpec.children (pendingTick result.state) (sendTimer p.g r e.key.time_ns) =
    [.timeout deadline] ∧
  ∃ before row t g a k v,
    pfc.host.phase_one e p.g.flow true (frozen p.r) p.r.controller = ok (row, q.r.controller) ∧
    qp.pace priority p.g r p.src.next p.src.sourced e.target nodes e p.g.flow stop () =
      ok (.Ok t, g, a, k, v) ∧
    Paced p.g r p.src.next p.src.sourced e.target nodes e.key.time_ns flow.priority result t g a k v ∧
    observed priority () e flow.priority true row before g a t result ∧ Dispatch e p.g.flow t result

theorem ticked {p q : Pair} {e : Event} {packet : PacketDescriptor} {data : RoceDataHeader}
    {diagnostic : Dcqcn.Counts} {deadline : Nat}
    (okState : Good p) (armed : Armed e p.g p.r) (active : frozen p.r = false)
    (clear : p.r.window_parked = false) (same : q.r.controller.config = p.r.controller.config)
    (fits : tickFits p.g (consumed p.r q.r.controller) p.src.next p.src.sourced e.target
      nodes e.key.time_ns)
    (update : phase p e = (state q.r.controller, diagnostic))
    (payload : freshPayload e.target nodes p.src.next p.src.sourced packet.id q.src.next q.src.sourced)
    (header : packet.kind = .RoceData data) (time : data.sent_time_ns = e.key.time_ns)
    (view : hostTick p.g p.r q.r.controller e stop false =
      ⟨senderState q.g q.r, some ⟨data.psn.val, packet.size_bytes.val, data.retransmission⟩,
        windowFloor q.g q.r⟩)
    (floor : windowFloor q.g q.r = RoceSpec.tickFloor (senderConfig p.r) e.key.time_ns.val false
      false (hostTick p.g p.r q.r.controller e stop false))
    (timers : RoceSpec.children (pendingTick (senderState q.g q.r))
      (sendTimer p.g (consumed p.r q.r.controller) e.key.time_ns) = [.timeout deadline]) :
    Ticked p q e packet data diagnostic deadline := by
  obtain ⟨before, _, startView⟩ := snapshot_refines true p.g p.r
  obtain ⟨c, row, run, advanced⟩ :=
    phase_one_refines e p.g.flow true (frozen p.r) p.r.controller (fun _ => okState.ready.when_due _)
  have value := advanced.2.1
  rw [ite_eq_right (Bool.eq_false_iff.mp active)] at value
  have eq := same_controller (advanced.1.trans same.symm) (value.trans (congrArg Prod.fst update))
  subst c
  obtain ⟨t, g, a, k, v, call, paced, _, _, _, obs, sent⟩ := pacing_timer_refines priority ()
    p.g p.r p.src.next p.src.sourced nodes e stop flow.priority true before q.r.controller row
    okState.kind armed startView advanced okState.state.cursor clear okState.maximum
    (fun _ => rfl) (fun _ => fits)
  exact ⟨update, payload, header, time, congrArg SenderResult.state view,
    congrArg SenderResult.emission view, floor, by rw [view]; exact timers,
    before, row, t, g, a, k, v, run, call, paced, obs, sent⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem first_tick : Ticked start sent tick1 data1 firstData {} 30000 := by
  refine ticked (checkpoints _ (by simp [states])) ⟨rfl,rfl,rfl⟩ rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold tickFits sendFits advanceFits space
    decide +kernel
  · decide +kernel
  · exact ⟨rfl,rfl,rfl⟩
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem last_tick : Ticked acknowledged lastSent tick2 data2 lastData tickCounts 80000 := by
  refine ticked (checkpoints _ (by simp [states])) ⟨rfl,rfl,rfl⟩ rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold tickFits sendFits advanceFits space
    decide +kernel
  · decide +kernel
  · exact ⟨rfl,rfl,rfl⟩
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem expired :
    let s := sent
    let n := alarm1.key.time_ns
    expires s.g s.r alarm1 = true ∧
    (alarm s.g s.r n stop).state = senderState rewound.g rewound.r ∧
    RoceSpec.children (alarm s.g s.r n stop).stopQuery (some (n.val + s.r.rto_ns.val)) =
      [.pace tick2.key.time_ns.val, .timeout 60000] ∧
    ∃ d tick j a, qp.timeout s.g s.r s.g.flow n stop = ok (.Ok (d, tick), j, a) ∧
      Response alarm1 none s.g j s.r a (withinGrid s.r n stop) := by
  have h := checkpoints sent (by simp [states])
  have live : expires sent.g sent.r alarm1 = true := by decide +kernel
  obtain ⟨_, _, c, d, t, j, a, _, _, _, phaseOne, run, _, _, response⟩ :=
    host_timeout_refines sent.g sent.r alarm1 stop true
      ((live_timeout_refines _ _ _).trans (congrArg ok live)) h.state.period h.maximum
      (h.ready.when_due _) (by unfold timeoutFits; decide +kernel)
  have same : c = sent.r.controller := same_controller phaseOne.1 (phaseOne.2.1.trans (by
    rw [Dcqcn.materialize, dite_eq_left (by decide +kernel)]
    rfl))
  subst c
  exact ⟨live, by decide +kernel, by decide +kernel, d, t, j, a, run, response⟩

end RoceProof.Witness
