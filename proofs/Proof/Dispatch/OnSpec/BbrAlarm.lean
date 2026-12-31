import Proof.Dispatch.OnSpec.BbrOwn
import Proof.Dispatch.OnSpec.FalconOtherTimeout

/-! # The timers of a host, seen from a flow with BBR -/

namespace DispatchProof.OnSpec.Bbr

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Sizes

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {p : Flow} {m u : MachineState Rows} {b : Book}
  {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host} {g g' : image.FlowGeneratorState}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {req : Option scalar.SupersededTimer}

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

variable (ops : ∀ op ∈ plan.ops, Arises u op)
include ops

/-- **A resend timer of a TCP sender.** -/
theorem tcpTimeout (kind : a.kind = .RetransmissionTimeout) (does : TcpTimeout.Timeouts input a plan) : MovedTo run p u b id slot a input plan.rest plan.waiting plan.ops := by
  cases does with
  | stale plain => exact c.quiet (.alarm kind fun _ => .inr (by rw [← Sack.expired_spec plain]; exact nofun))
  | @paced flow i position nodes step next ready R =>
    obtain ⟨rows, _, _, W, at', gens⟩ := R.went c.now.occurs
    have side := (bbr_unheard _ _ _ _ _ R.steps).1
    by_cases own : flow = p.flow
    swap
    · exact c.others (.alarm kind fun _ => .inr (by rw [← Sack.expired_spec R.expires]; exact fun is => own (Option.some.inj is))) rfl rfl W own rfl rfl (by rw [W.left.frame]; rfl) side rfl rfl
    refine c.owned rfl rfl W.rows own rfl rfl (by rw [W.left.frame]; rfl) side rfl rfl (.timeout kind (by rw [← Sack.expired_spec R.expires, own])) fun reads node here => ?_
    have due : BbrProof.Host.deadline rows.tcp = some a.key.time_ns.val := by
      obtain ⟨_, g, mem, _, _, named, fires, _⟩ := TcpTimeout.found R.expires
      obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨_, one, _⟩ := c.loc.unique at' (W.rows.flow.trans own)
      obtain ⟨_, two, _⟩ := c.loc.unique there (named.trans own)
      rw [two, ← one, at'] at there
      obtain rfl := Option.some.inj there
      obtain ⟨e, armed, at_⟩ := TcpTimeout.armed_of W.rows.kind fires
      rw [BbrProof.Host.deadline, armed, ← at_]; rfl
    cases b with
    | asleep =>
      cases reads.phase with
      | asleep ready =>
        have none' : rows.tcp.active_timer = none := ready.timer
        rw [BbrProof.Host.deadline, none'] at due
        cases due
    | over => exact absurd rfl c.on
    | running last n s =>
    have on : ¬OnSpec.Dormant input.privateState.rest.state.stages.val p.place := by cases reads.phase with | running on _ => exact on
    exact reads.expires c.step rfl own node W.rows (fun op set => ops op (List.mem_append_right _ (Option.mem_toList.mpr set))) here on due R.steps
  | @repairs flow i position nodes step next packet ready free R _ =>
    obtain ⟨g, g', s, _, s', _, d, L⟩ := TcpTimeout.lapsed
      (fun g s at' kind => ((TcpCounts.counted_tcp kind).mp (c.now.occurs.counted g (List.mem_of_getElem? at'))).1.valid.control) R.steps
    have named := c.now.occurs.named R.index R.finds L.sender
    have off := c.free L.sender (named ▸ free)
    have aside := sack_aside (flow := p.flow) R.steps (by exact named ▸ off)
    obtain rfl := (List.cons.inj (L.one.symm.trans R.one)).1
    obtain ⟨_, _, _, _, _, mode, gens, rfl⟩ := L.frame
    refine c.beside (ids := input.serviceQueue) (ds := [d]) (.alarm kind fun _ => .inr (by
      rw [← Sack.expired_spec R.expires]; exact fun is => off (named.trans (Option.some.inj is)))) (fun home => ?_) (fun _ => aside) rfl (congrArg receiverSide mode).symm (fun _ _ _ => rfl) rfl (fun pkt mem => ?_)
      fun _ => calm_issues
    · exact gens ▸ .set (c.elsewhere L.sender off home)
    · obtain rfl := List.mem_singleton.mp mem
      exact .foreign (by rw [L.carries.2.1]; exact named ▸ off)
  | @due hit gs choice i q g1 g2 nodes plan o ready plain R _ =>
    obtain ⟨r, gs', run, first⟩ := TcpProof.Host.expire _ a.target a
      (fun g mem s kind => ((TcpCounts.counted_tcp kind).mp (c.now.occurs.counted g mem)).1.valid)
    have eq := same (R.expires.symm.trans run)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨position, g, g', _, sender, fires, shrinks, rfl⟩ := first
    have sender : input.privateState.rest.state.generators.val[position.val]? = some g := sender
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := shrinks.effect
    have off : g.flow ≠ p.flow := by
      intro own
      obtain ⟨home, _⟩ := c.loc.unique sender own
      obtain ⟨_, _, _, _, _, _, _, board, _⟩ := c.old.sender home
      have on := boardOf.on board
      obtain ⟨rows, x, is, mem⟩ := sacked_sender.mp on
      exact TcpTimeout.unexpired plain (List.mem_of_getElem? sender) fires rows x is (own ▸ mem)
    obtain rfl : q = position := c.now.occurs.lone c.position.one sender R.index R.finds (by
      have := (List.getElem?_eq_some_iff.mp R.sender).1
      rwa [Slice.set_val_eq, List.length_set] at this)
    have named := c.now.occurs.named R.index R.finds sender
    refine c.beside (ids := input.serviceQueue) (ds := [o.packet]) (.alarm kind fun _ => .inr (by rw [← Sack.expired_spec plain]; exact nofun)) (fun home => ?_) (fun _ => .refl) rfl rfl (fun _ _ _ => rfl) rfl (fun pkt mem => ?_)
      fun _ => calm_issues
    · have wrote : o.generators.val = input.privateState.rest.state.generators.val.set q.val g2 := by
        rw [R.stores, Slice.set_val_eq, List.set_set]; rfl
      change Stays p _ o.generators.val
      rw [wrote]
      exact .set (c.elsewhere sender off home)
    · obtain rfl := List.mem_singleton.mp mem
      exact .foreign (by rw [((TcpMade.prepared R.prepares).1.each 0 _ (by rw [R.one]; rfl)).2.1]; exact named ▸ off)

end AtCall

end DispatchProof.OnSpec.Bbr
