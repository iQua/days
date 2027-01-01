import Proof.Dispatch.ReadyInput
import Proof.Dispatch.ReadyTransmit
import Proof.Dispatch.AdaptiveLanding

/-! # A switch ready event in an adaptive fabric -/

namespace DispatchProof.SwitchReady

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof
open SwitchArrive (localPort ported_bare credit_none)
open HostArm (Paths)
open scoped HostArm

variable {bits : SentBits} {hpcc sprayed trim : Bool} {via : Paths} {x y : Rust} {node : image.NodeDescriptor}
    {a : Raw} {blank out : alloc.vec.Vec event.Event} {j : Nat}

def Selected (x : Rust) (node : image.NodeDescriptor) (a : Raw) (j : Nat) : Prop :=
  ∀ s i, scalar.TransitionState.switch_port x node a.payload = ok (.Ok (s, i)) → j = i.val

theorem Selected.one (selected : Selected x node a j)
    (real : Real (hostStorage bits) x) (ordinary : Routing.adaptive x.image = false)
    (run : step hpcc sprayed trim x node a blank = ok (.Ok (), y, out)) : j = 0 := by
  unfold step at run
  obtain ⟨⟨r, _, _, _⟩, run, eq⟩ := bound run
  cases r with
  | Err e => cases (Prod.mk.inj (same eq)).1
  | Ok bit =>
  unfold scalar.switch.TransitionState.switch_tx_ready_with at run
  obtain ⟨r, port, run⟩ := bound run
  replace run := passed run
  rcases run with ⟨⟨s, i⟩, rfl, _⟩ | ⟨e, rfl, run⟩
  · exact (selected s i port).trans (port_found real.whole (real.one ordinary) port).2.1
  · failed run

theorem adaptive_ready {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}
    (off : Uncontrolled x) (real : Real (hostStorage bits) x) (switch : node.kind = .Switch)
    (selected : Selected x node a j)
    (before : ∀ r, ((hostStorage bits).rows x .switch)[node.state_slot.val]? = some r →
      ReadyInput bits true trim (Ported false trim image net) via x a r)
    (ahead : AheadAt bits true x node)
    (run : step false true trim x node a blank = ok (.Ok (), y, out)) :
    ∃ R N p L K, ReadyAt bits false true trim (disciplined via) x y node a blank out node.state_slot.val j R N p L K := by
  obtain ⟨port, s, q, served, z, home, address, read, found, egress, serve, rest⟩ :=
    arm_served_at real.whole (fun s _ q here hit =>
      credit_none false (off _ (List.mem_of_getElem? here) _ (List.mem_of_getElem? hit)).2) run
  rw [← home, selected _ _ address]
  let r := priorRow bits x port.state_slot.val s
  let k := localPort bits x port.state_slot.val port.queue_slot.val s
  have F := before r (home ▸ row_at (sentBits := bits) (hosts := HostArm.hosts bits) read)
  have hit : r.ports[port.queue_slot.val]? = some (portRow bits port.state_slot.val q) := SwitchArm.port_read found
  have queue : k.queues = [erase q] := (atPort_read found).1
  have order : k.order = orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val :=
    (atPort_read found).2.2.1
  have old : k.bytes = counter s port.queue_slot.val x.switch_queue_bytes.val[port.state_slot.val]? := by
    unfold k localPort
    rw [atPort_eq found]
  have line := F.ports _ _ hit
  obtain ⟨pfc, credit⟩ := off _ (List.mem_of_getElem? read) _ (List.mem_of_getElem? found)
  have bare' : Bare k := (ported_bare line.configured
    (by change onCredit k = false; simp [onCredit, queue, erase, credit])
    (by change paused k = false; simp [paused, queue, erase, pfc])).1
  have unique := (List.nodup_append.mp F.unique).1
  have fit := F.fitted _ _ hit
  obtain ⟨free, effect⟩ := scheduled_at (via := via) real.store read found queue old order bare' fit
    (queue_unique unique hit) (names_at F.ports hit) line.lined serve
  cases served with
  | none =>
    obtain ⟨nothing, u, states, update, shape, rfl, written⟩ := effect
    obtain ⟨rfl, rfl⟩ := rest
    obtain ⟨N, K, T⟩ := ready_idle (trim := trim) (policy := disciplined via) (node := node) (parent := a) (blank := out)
      real read found free nothing update shape written
    exact ⟨_, N, _, _, K, T⟩
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨plan, orders, link, start, sends, settled⟩, packet, T⟩ := effect
    obtain ⟨z2, wire, decides, z3, z4, z5, bag, suffix, note, pass, launch, publish⟩ := rest
    rw [packet] at decides
    rw [plan] at publish
    obtain ⟨N, K, ready⟩ := started_at (policy := disciplined via)
      real switch read found home free egress rfl fit unique ahead T picks orders link start sends settled
      decides (observed note) pass launch publish
    exact ⟨_, N, _, _, K, ready⟩

end DispatchProof.SwitchReady
