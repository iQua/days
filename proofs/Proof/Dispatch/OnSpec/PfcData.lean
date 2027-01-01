import Proof.Dispatch.OnSpec.PfcMetered
import Proof.Dispatch.OnSpec.PfcOrdinary

/-! # A data step on any physical output of the switch -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

variable {H M A Y : Type} {r : Setting H M A Y}

/-- Facts at the addressed output. They come from synchronization, the
    persistent port invariants and the static checks on the image. -/
structure PortFacts (r : Setting H M A Y) (s : View) (a : Raw) (site : Site)
    (j : Nat) (q : image.SwitchQueueState) : Prop where
  atIndex : s.privateState.rest.queues[j]? = some q
  one : (localAt s j).privateState.rest.queues = [q]
  port : OnSpec.Port a.key.time_ns.val (localAt s j)
  busy : (localAt s j).committedService.length ≤ 1
  length : (localAt s j).privateState.waiting.length = (localAt s j).serviceQueue.length
  totals : Totals (localAt s j).privateState.rest (localAt s j).privateState.waiting
  sound : SoundAt (localAt s j).privateState.rest
  classes : Classed (localAt s j).privateState.rest.net
  channels : ∀ p, pfcOf q.pfc = some p → Channels r.image (localAt s j).privateState.rest.net a site p
  noTrim : trimOf q.pfc = none
  credit : onCredit (localAt s j).privateState.rest = false

variable {st : State} {sw : AdaptiveSpec.Switch} {site : Site} {n src : Node} {s : View}
    {a : Raw} {mark : Bool} {b : Landing Kept} {q : image.SwitchQueueState}
    {d : image.PacketDescriptor} {j : Nat} {seq : U64} {time : Option Nat}
    {flow : image.FlowDescriptor} {link : event.LinkId} {res : TransitionResult Rows .switch}
    {f : SpraySpec.Fabric} {seed : Nat} {target : AdaptiveSpec.Target}

theorem PortFacts.empty (at' : PortFacts r s a site j q) : high q.pfc = [] := by
  rw [AdaptiveArm.high_list, at'.noTrim]; rfl

theorem PortFacts.low (at' : PortFacts r s a site j q) :
    SwitchArm.headers (localAt s j).privateState.rest = 0 := by
  simp [SwitchArm.headers, at'.one, at'.empty]

theorem received_data (mark : Bool) (gate : Received r s a seq res j b)
    (facts : PortFacts r s a site j q)
    (reads : Reads st (HostArm.pathsOf r.values.chosen) n q (localAt s j))
    (cursor : seq.val = st.cursor) (stored : st.cursor = s.privateState.cursor)
    (input : Ingress (HostArm.pathsOf r.values.chosen) (localAt s j) a q d flow link)
    (data : headerOf (r.values.content a.payload.val a.target.val) = none)
    (copy : r.values.content a.payload.val a.target.val = some (time, d))
    (scan : Scan st site s.privateState.rest.queues) (port : site.ports[j]? = some n)
    (route : st.base.route f seed target = some (n, sw)) (same : sw.port = st.base.port)
    (source : site.into src = link.val) :
    ∃ next act wake sent, st.step f seed (policies site s) site (.arrival (wire a mark) src target
      (arrivalPacket q d) d.flow.val (PfcControl.Admission.packetClass flow d.kind) (draw site s a)
      (b.place.getD 0)) = some (next, ⟨n, some (.arrived n act wake), sent, res.children⟩) ∧
      Matches next (HostArm.pathsOf r.values.chosen) n (localAt res.nextState j) ∧
      DifferentPort st next n ∧ next.base.memory = sw.memory ∧ next.base.decisions = sw.decisions ∧
      b.place.isSome = QueueSpec.kept act ∧ b.mark = decide (act = .mark) ∧
      Emitted s.privateState.rest.net a seq res.children sent := by
  have step := gate.gate
  simp only [gateAt, data] at step
  simp only [copy, queueingAt, SwitchReady.paused, facts.one] at step
  have decision : ∃ act wake u, Decision st site n (localAt s j) q j a mark seq d flow link b act wake u := by
    cases control : pfcOf q.pfc with
    | none =>
      simp only [control, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at step
      exact ordinary site mark reads cursor facts.one facts.empty facts.noTrim control
        facts.length facts.totals input step
    | some p =>
      simp only [control, Option.isSome_some, ↓reduceIte] at step
      exact monitored mark reads cursor facts.one facts.empty control (facts.sound _ p facts.one control)
        facts.classes facts.length facts.totals input scan port (facts.channels p control) step
  obtain ⟨act, wake, u, answer⟩ := decision
  obtain ⟨next, eq, here, others, mem, count⟩ :=
    answer.step input gate.post facts.length gate.within reads (stored.trans (local_cursor s j).symm)
      route same source scan.distinct port facts.atIndex (local_net s j)
  rw [gate.children]
  refine ⟨next, act, wake, _, eq, here, others, mem, count, answer.write.place, answer.write.mark, ?_⟩
  rw [← local_net s j]
  exact answer.control

end DispatchProof.OnSpec.Adaptive.Pause
