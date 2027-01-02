import Proof.Dispatch.OnSpec.PfcFiring
import Proof.Dispatch.OnSpec.PfcReports

/-! # A step on the fixed physical site of an accepted switch -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady SwitchArrive
open AdaptiveProof AdaptiveArm
open AdaptivePfcSpec (Input Output)
open RailSpec (Node)
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {node : image.NodeDescriptor} {x y : Rust} {before : MachineState Rows} {a : Raw}
    {s : View} {seq : U64} {res : TransitionResult Rows .switch} {j : Nat}
    {q : image.SwitchQueueState} {n : Node} {ps : List PortRow}

/-- Compare a step to the actual transition at position `j`. The before
    state reads every queue. The result is compared to the installation
    on this output. The other indices have the frame property on both
    sides. The event cursor and the two traffic counters belong to the
    process, so the comparison reads them only once. The concrete
    monitor tables determine when the switch must issue a frame. -/
def Step (r : Setting H M A Y) (plan : spray.SprayImage) (x y : Rust)
    (node : image.NodeDescriptor) (a : Raw) (s : View) (seq : U64)
    (res : TransitionResult Rows .switch) (j : Nat) : Prop :=
  let site := siteOf r plan a.target.val node.state_slot.val
  let via := HostArm.pathsOf r.values.chosen
  ∃ engine result q input output next,
    let st := current site via node.state_slot engine s
    engineAt x node.state_slot = some engine ∧ engineAt y node.state_slot = some result ∧
    s.privateState.rest.queues[j]? = some q ∧ site.ports[j]? = some output.out ∧
    Reads st via output.out q (localAt s j) ∧
    seq.val = st.cursor ∧ Firing r plan x y node a s seq res j q input output ∧
    st.step (model plan.fabric) r.net.seed.val (policies site s) site input = some (next, output) ∧
    Matches next via output.out (localAt res.nextState j) ∧
    next.base.memory = result.memory.map UScalar.val ∧ next.base.decisions = result.decisions.val ∧
    DifferentPort st next output.out ∧
    (∀ ps, s.privateState.layout = some ps → Neighbours s res.nextState ps j) ∧
    Scan next site res.nextState.privateState.rest.queues ∧ Reports s res.nextState output.control

/-- The facts at entry and the fixed width of the installed table. -/
structure VisitAt (r : Setting H M A Y) (plan : spray.SprayImage) (x : Rust) (before : MachineState Rows)
    (node : image.NodeDescriptor) (a : Raw) (s : View) (res : TransitionResult Rows .switch) : Prop where
  net : Network r plan
  setup : Setup r
  routes : Routes r
  point : Point r.net plan node
  owner : node.id = a.target
  member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ r.image.nodes
  sync : Synced r.image r.shape x before
  pending : project r.c.marks a ∈ before.pending
  state : s = before.localState ⟨a.target.val, .switch, node.state_slot.val⟩
  counts : BalancedPorts s
  single : SingleTotal s
  sound : SoundPorts s
  width : res.nextState.privateState.rest.queues.length = s.privateState.rest.queues.length

namespace VisitAt

variable (h : VisitAt r plan x before node a s res)
include h

theorem wired : WiredAt r.net node.state_slot.val s :=
  wired_at h.net h.sync h.member h.state

theorem distinct : (siteOf r plan a.target.val node.state_slot.val).ports.Nodup :=
  ports_distinct h.net.ids h.point.shape h.net.woven.joined _ _

theorem facts (at' : s.privateState.rest.queues[j]? = some q) :
    PortFacts r s a (siteOf r plan a.target.val node.state_slot.val) j q :=
  port_facts h.setup (siteAddress _ _ _ _) h.sync h.member h.state h.pending h.counts h.single h.sound at'

theorem located (at' : s.privateState.rest.queues[j]? = some q) :
    ∃ n, (siteOf r plan a.target.val node.state_slot.val).ports[j]? = some n := by
  obtain ⟨_, _, link⟩ := h.wired.link at'
  exact ⟨_, h.wired.named at' link⟩

theorem netHere : s.privateState.rest.net = r.net := by
  rw [h.state]; exact (layout_of h.sync _ h.member).1

theorem one (layout : s.privateState.layout = none) : SinglePort a.key.time_ns.val s := by
  rw [h.state] at layout ⊢
  exact single_port h.net.switching h.net.on h.sync h.member h.pending layout

theorem many (layout : s.privateState.layout = some ps) : LocalPorts r a.key.time_ns.val s ps := by
  rw [h.state] at layout ⊢
  exact local_ports h.net.switching h.sync h.member h.pending layout

theorem pairs : PortPairs s := h.state ▸ paired h.sync h.member

theorem shared {engine : adaptive.AdaptiveState} {input : Input} {next : AdaptivePfcSpec.State} {output : Output}
    {f : SpraySpec.Fabric} {seed : Nat} {policy : Node → QueueSpec.Policy}
    (port : (siteOf r plan a.target.val node.state_slot.val).ports[j]? = some n)
    (step : let site := siteOf r plan a.target.val node.state_slot.val
      (current site (HostArm.pathsOf r.values.chosen) node.state_slot engine s).step f seed policy site input =
        some (next, output))
    (post : Matches next (HostArm.pathsOf r.values.chosen) n (localAt res.nextState j))
    (away : DifferentPort
      (current (siteOf r plan a.target.val node.state_slot.val)
        (HostArm.pathsOf r.values.chosen) node.state_slot engine s) next n)
    (others : ∀ ps, s.privateState.layout = some ps → Neighbours s res.nextState ps j) :
    Scan next (siteOf r plan a.target.val node.state_slot.val) res.nextState.privateState.rest.queues ∧
      Reports s res.nextState output.control := by
  have len := h.wired.length plan a.target.val
  have pre := scan (via := HostArm.pathsOf r.values.chosen) (slot := node.state_slot)
    (engine := engine) h.distinct len
  have single : s.privateState.layout = none → s.privateState.rest.queues.length = 1 := by
    intro layout
    obtain ⟨_, sole⟩ := (h.one layout).port.single
    rw [sole]; rfl
  have table := pre.installed h.width single port post away others
  exact ⟨table, reports pre table (ported len) step⟩

end VisitAt

end DispatchProof.OnSpec.Adaptive.Pause
