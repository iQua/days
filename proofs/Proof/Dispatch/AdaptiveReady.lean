import Proof.Dispatch.ReadyInput
import Proof.Dispatch.ReadyTransmit
import Proof.Dispatch.AdaptiveLanding
import Proof.Dispatch.PortPfcSchedule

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

/-- A waiting packet and its committed path agree on the class and
    previous link at each egress of this switch. -/
def LanesAt (bits : SentBits) (sprayed : Bool) (via : Paths) (x : Rust)
    (node : image.NodeDescriptor) (a : Raw) : Prop :=
  ∀ {r : Row Kept} {j : Nat} {p : PortRow} {link : event.LinkId} {l : image.LinkDescriptor},
    ((hostStorage bits).rows x .switch)[node.state_slot.val]? = some r →
    r.ports[j]? = some p → HostArm.linkOf x.image link = some l → l.source = a.target →
    LaneChosen sprayed via x p.queue link

theorem adaptive_ready {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}
    (off : Uncontrolled x) (real : Real (hostStorage bits) x) (switch : node.kind = .Switch)
    (selected : Selected x node a j) (still : HostArm.Still net x) (rooted : SwitchArrive.Rooted image net)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (lanes : LanesAt bits true via x node a)
    (before : ∀ r, ((hostStorage bits).rows x .switch)[node.state_slot.val]? = some r →
      ReadyInput bits true trim (Ported false trim image net) via x a r)
    (ahead : AheadAt bits true x node)
    (run : step false true trim x node a blank = ok (.Ok (), y, out)) :
    ∃ R N p L K, ReadyAt bits false true trim ((disciplined via).atRow R j) x y node a blank out node.state_slot.val j R N p L K ∧
      ConfirmedAt via ((disciplined via).atRow R j) false x R j L a := by
  obtain ⟨port, s, q, served, z, home, address, read, found, egress, serve, rest⟩ :=
    arm_served_at real.whole (fun s _ q here hit =>
      credit_none false (off _ (List.mem_of_getElem? here) _ (List.mem_of_getElem? hit))) run
  rw [← home, selected _ _ address]
  let r := priorRow bits x port.state_slot.val s
  let k := localPort bits x port.state_slot.val port.queue_slot.val s
  have oldRow : ((hostStorage bits).rows x .switch)[node.state_slot.val]? = some r :=
    home ▸ row_at (sentBits := bits) (hosts := HostArm.hosts bits) read
  have F := before r oldRow
  have hit : r.ports[port.queue_slot.val]? = some (portRow bits port.state_slot.val q) := SwitchArm.port_read found
  have queue : k.queues = [erase q] := (atPort_read found).1
  have order : k.order = orderAt x.switch_pfc_orders port.state_slot.val port.queue_slot.val :=
    (atPort_read found).2.2.1
  have old : k.bytes = counter s port.queue_slot.val x.switch_queue_bytes.val[port.state_slot.val]? := by
    unfold k localPort
    rw [atPort_eq found]
  have line := F.ports _ _ hit
  have credit := off _ (List.mem_of_getElem? read) _ (List.mem_of_getElem? found)
  have free : onCredit k = false := by simp [onCredit, queue, erase, creditOf_unrecorded, credit]
  have plain := line.configured.1.free free
  have unique := (List.nodup_append.mp F.unique).1
  have fit := F.fitted _ _ hit
  have scheduled : ScheduledAt via (disciplined via) x z port a s q k served := by
    cases pc : paused k with
    | false =>
      exact (scheduled_at (via := via) real.store read found queue old order (plain.free pc) fit
        (queue_unique unique hit) (names_at F.ports hit) line.lined serve).extend pc order
    | true =>
      have watched : Watched false (erase q).pfc := by
        rcases plain.paused pc with held | held <;> exact (held.1 _ queue).1
      have monitored : (erase q).pfc.isSome = true := by
        obtain ⟨⟨u, is⟩, _⟩ := watched
        cases h : (erase q).pfc <;> simp [h, pfcOf] at is ⊢
      obtain ⟨link, l, home', found', source⟩ := rooted.homed_at still member oldRow hit _ queue monitored
      obtain rfl : link = port.egress_link := Option.some.inj (home'.symm.trans egress)
      rw [← still.image] at found'
      exact scheduled_controlled real.store read found egress queue (atPort_read found).2.1 old order
        free fit watched (queue_unique unique hit) (names_at F.ports hit) line.lined
        (lanes oldRow hit found' source) serve
  obtain ⟨free, effect⟩ := scheduled
  cases served with
  | none =>
    obtain ⟨nothing, u, states, update, shape, rfl, written⟩ := effect
    obtain ⟨rfl, rfl⟩ := rest
    obtain ⟨N, K, T⟩ := ready_idle (trim := trim) (policy := (disciplined via).atRow r port.queue_slot.val) (node := node) (parent := a) (blank := out)
      real read found free nothing update shape written
    refine ⟨_, N, _, _, K, T, ?_⟩
    intro i first pick
    cases nothing.symm.trans pick
  | some v =>
    obtain ⟨i, q', payload, e, picks, ⟨link, orders, start, sends, settled, proposed⟩, packet, T⟩ := effect
    obtain ⟨z2, wire, decides, z3, z4, z5, bag, suffix, note, pass, launch, publish⟩ := rest
    rw [packet] at decides
    obtain ⟨N, K, ready⟩ := started_at (policy := disciplined via)
      real switch read found home free egress rfl fit unique ahead T picks orders link start sends settled proposed
      decides (observed note) pass launch publish
    exact ⟨_, N, _, _, K, ready⟩

end DispatchProof.SwitchReady
