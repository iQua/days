import Proof.Dispatch.OnSpec.PfcRow

/-! # Reading the selected ready port

The payload of a wake locates the port. It need not be the payload
that wins service. Use the same successful lookup for the dispatch
slot and for the scheduler in the Rust call. -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly SwitchReady
open AdaptivePfcSpec (Site)
open scoped HostArm

variable {H M A Y : Type} {r : Setting H M A Y} {x y : Rust} {before : MachineState Rows}
    {s : View} {a : Raw} {mark : Bool} {node : image.NodeDescriptor} {site : Site}
    {blank out : Children}

def ReadyPort (r : Setting H M A Y) (s : View) (a : Raw) (site : Site) : Prop :=
  let j := r.values.slot a
  let v := localAt s j
  (s.privateState.layout = none → j = 0) ∧
    ∃ q, PortFacts r s a site j q ∧ RoundAnswer q v.privateState.rest v.privateState.waiting

theorem ready_port (setup : Setup r) (address : Address r a site)
    (quiet : r.HPCC = false) (ids : UniqueNodeIds r.image)
    (sync : Synced r.image r.shape x before) (member : descriptor node ∈ r.image.nodes)
    (switch : node.kind = .Switch) (owner : node.id = a.target)
    (state : s = before.localState ⟨a.target.val, .switch, node.state_slot.val⟩)
    (pending : wire a mark ∈ before.pending) (kind : a.kind = .TxReady)
    (lookup : Into.emptied (beforeEvent r.x₀ r.log a) = Into.emptied x)
    (counts : BalancedPorts s) (single : SingleTotal s) (sound : SoundPorts s)
    (run : step false true r.TRIM x node a blank = ok (.Ok (), y, out)) :
    ReadyPort r s a site := by
  have here : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ r.image.nodes := by
    simpa only [descriptor, switch, role, owner] using member
  have real : Real (hostStorage r.values.sent) x := sync.valid.2.2.1
  have trace : r.During x before := sync.valid.2.2.2.2.2.2.2.2.2
  have off := SwitchReady.Uncontrolled.of_image setup.checked.uncontrolled setup.mode trace.still
  obtain ⟨port, sw, q, served, z, home, picked, read, found, _, serve, _⟩ :=
    arm_served_at real.whole (fun s _ q h i =>
      SwitchArrive.credit_none false (off _ (List.mem_of_getElem? h) _ (List.mem_of_getElem? i))) run
  have slot : r.values.slot a = port.queue_slot.val := by
    change portRead r.SPRAY r.net (beforeEvent r.x₀ r.log a) a = _
    have at' := portRead_ready (spray := r.SPRAY) ids setup.checked.nodes member owner sync.valid.1 kind picked
    unfold portRead at at' ⊢
    rw [lookup]; exact at'
  have atSwitch : x.switch_states.val[node.state_slot.val]? = some sw := home ▸ read
  obtain ⟨snap, known⟩ := snapshot setup.checked sync here state atSwitch found
  obtain ⟨w, index, queues, _⟩ := switch_at sync here
  cases index.symm.trans atSwitch
  rw [← state] at queues
  have hit : s.privateState.rest.queues[port.queue_slot.val]? = some (erase q) := by
    rw [queues, List.getElem?_map, found]; rfl
  have facts := port_facts setup address sync here state pending counts single sound hit
  dsimp only [ReadyPort]
  rw [slot]
  refine ⟨fun one => ?_, _, facts, ?_⟩
  · have len : s.privateState.rest.queues.length = 1 := by
      rw [state] at one ⊢
      exact (layout_of sync _ here).2.1.trans ((layout_of sync _ here).2.2.mp one)
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    omega
  · have low : high q.pfc = [] := (high_erase q).symm.trans facts.empty
    have line := snap.copies
    have names := identified facts.port facts.length
    have order := facts.port.lined
    rw [waits_low low] at line
    unfold Identified at names
    rw [line, snap.ids, waits_low low] at names
    rw [line] at order ⊢
    rw [quiet] at known
    exact round_answer real.store read found facts.one snap.net low known names order serve

end DispatchProof.OnSpec.Adaptive.Pause
