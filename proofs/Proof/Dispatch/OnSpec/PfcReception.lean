import Proof.Dispatch.OnSpec.PfcGate
import Proof.Dispatch.OnSpec.PfcControl
import Proof.Dispatch.OnSpec.PortMeter

/-! # Installed control frames at a switch port -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive
open AdaptivePfcSpec (Site State)
open RailSpec (Node)

variable {H M A Y : Type} {r : Setting H M A Y} {s v w : View} {a : Raw} {seq : U64}
    {res : TransitionResult Rows .switch} {j : Nat} {b : Landing Kept}
    {st : State} {site : Site} {n : Node} {via : HostArm.Paths}
    {q : image.SwitchQueueState} {p : image.PfcQueueState} {sets : Paused}

theorem local_cursor (s : View) (j : Nat) :
    (localAt s j).privateState.cursor = s.privateState.cursor := by
  unfold localAt
  split
  · rfl
  · rename_i ps _
    cases ps[j]? <;> rfl

theorem local_net (s : View) (j : Nat) :
    (localAt s j).privateState.rest.net = s.privateState.rest.net := by
  unfold localAt
  split
  · rfl
  · rename_i ps _
    cases ps[j]? <;> rfl

theorem reserve_other (st : State) (n : Node) (sets : Paused) (ready : Bool) (spent : Nat) :
    DifferentPort st (reserve st n sets ready spent) n := by
  intro other apart
  simp [reserve, AdaptiveSpec.Switch.setPort, apart]

private theorem installed (reads : Reads st via n q v) (which : pfcOf q.pfc = some p)
    (post : Applied v w a b) (cursor : st.cursor = v.privateState.cursor)
    (place : b.place = none) (drop : b.rest.dropped = v.privateState.rest.dropped)
    (write : b.rest.queues =
      [{q with pfc := withPfc q.pfc {p with paused_by_controller := sets}}]) :
    Matches (reserve st n sets b.wake b.rows.length) via n w := by
  have same := post.kept (via := via) (q := q) place
    (u := {q with pfc := withPfc q.pfc {p with paused_by_controller := sets}}) rfl
  refine ⟨?_, ⟨_, post.fields _ write, reads.traffic.trans same.symm, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [reserve, AdaptiveSpec.Switch.setPort, ↓reduceIte, reads.traffic, reads.port,
      sizes, lengthsOf, same_packets, List.Perm.refl]
  · simp only [reserve, ↓reduceIte, held, pfcOf_with]; rfl
  · funext l i
    simp only [reserve, reads.cells, monitor, which, pfcOf_with]; rfl
  · simp only [reserve, AdaptiveSpec.Switch.setPort, ↓reduceIte, reads.port, service_size, post.busy,
      post.serving]
  · simp only [reserve, AdaptiveSpec.Switch.setPort, ↓reduceIte, post.wake]
  · simp only [reserve, AdaptiveSpec.Switch.setPort, ↓reduceIte, reads.port, post.dropped, drop]; rfl
  · simp only [reserve, AdaptiveSpec.Switch.setPort, ↓reduceIte, reads.port, post.departed]; rfl
  · rw [post.cursor, ← cursor]; rfl

theorem received_control {header : image.PfcHeader}
    (fabric : SpraySpec.Fabric) (seed : Nat) (policy : Node → QueueSpec.Policy)
    (gate : Received r s a seq res j b)
    (reads : Reads st via n q (localAt s j)) (one : (localAt s j).privateState.rest.queues = [q])
    (cursor : seq.val = st.cursor) (stored : st.cursor = s.privateState.cursor)
    (port : OnSpec.Port a.key.time_ns.val (localAt s j))
    (arrives : a.kind = .RemoteArrival) (phase : a.key.phase.val = 0)
    (busy : (localAt s j).committedService.length ≤ 1)
    (good : SoundAt (localAt s j).privateState.rest)
    (control : headerOf (r.values.content a.payload.val a.target.val) = some header)
    (locate : q.egress_link = some header.controlled_link → site.port header.controlled_link.val = some n) :
    ∃ next, st.step fabric seed policy site (.control (frameAt a header)) =
        some (next, ⟨n, none, none, res.children⟩) ∧
      Matches next via n (localAt res.nextState j) ∧ DifferentPort st next n ∧
      next.base.memory = st.base.memory ∧ next.base.decisions = st.base.decisions := by
  have run := gate.gate
  simp only [gateAt, control, first_busy busy] at run
  obtain ⟨t, d, u, h, p, change, sets, came, at', kind, which, link, command, eq⟩ := pause_effect run
  rw [came, headerOf, kind] at control
  cases Option.some.inj control
  cases List.singleton_inj.mp (one.symm.trans at')
  have step := control_step fabric seed policy reads (locate link) cursor port arrives phase
    which (good _ _ one which) command
  refine ⟨reserve st n sets b.wake b.rows.length, ?_, ?_, reserve_other st n sets b.wake b.rows.length, rfl, rfl⟩
  · rw [gate.children, eq]
    simpa only [rung, List.length_map, firstPort] using! step
  · apply installed reads which gate.post (stored.trans (local_cursor s j).symm)
    all_goals rw [eq]; rfl

end DispatchProof.OnSpec.Adaptive.Pause
