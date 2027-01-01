import Proof.Local.AdaptiveStore
import Proof.Local.AdaptiveLoad
import Proof.Dispatch.AdaptiveDecision

/-! # The common suffix of the worker and serial comparisons

The local selector uses the physical switch number for its samples and
slot zero for the reads and write. The previous rank is still current at
this worker because it is receiving the packet, not transmitting it. -/

namespace LocalProof.Adaptive

open Aeneas Aeneas.Std Result RustTime DispatchProof AdaptiveProof
open DispatchProof.Completion (Joined)
open DispatchProof.SwitchArm (packets)
open DispatchProof.AdaptiveArm (Write Poll)
open StoreProof (storeMap)
open scalar.adaptive.TransitionState

/-- What admission uses immediately after routing. -/
structure Before (n : Node) (p : event.PayloadId) (g l w v : State) : Prop where
  twin : Twin n (arrival p) (g, l) w v
  table : packets v = packets l
  switches : v.switch_states = l.switch_states
  plain : Plain w v p

def worker (a : Arrival) (l : State) (rt : scalar.SprayRuntime) : Arrival :=
  { a with x := l, runtime := rt, slot := 0#usize }

variable {a : Arrival} {l w v : State} {rt : scalar.SprayRuntime} {i j p m r rank : U32}
  {next : adaptive.AdaptiveState} {x y z : U64}

/-- Agreement is needed only at an actual candidate. In particular its
    physical link exists by the fabric check, also for the third read. -/
theorem sample (P : Part a.node a.x l) (W : Service a.x l) (slot : a.slot = home a.node)
    (h : Poll a i j p next) (joins : Joined a.x.image a.plan.fabric) (shape : Shape a.plan.fabric)
    (seen : AdaptiveArm.Asked a i j m) {b b' : U64}
    (serial : a.measure m = ok (.Ok b)) (local' : (worker a l rt).measure m = ok (.Ok b')) : b = b' := by
  obtain ⟨_, link, _⟩ := h.cable joins shape seen
  unfold Arrival.measure at serial
  rw [slot] at serial
  exact load P W link _ _ serial local' _ _ rfl rfl

theorem compared (T : Twin a.node (arrival a.id) (a.x, l) a.x l)
    (mode : Routing.adaptive a.x.image = true) (switch : a.node.kind = .Switch)
    (slot : a.slot = home a.node) (here : packets l a.id.val ≠ none)
    (plain : Plain a.x l a.id) (has : l.spray = some rt) (row : rt.switches.val[0]? = some a.st)
    (write : Write a w i j p next r rank)
    (pick : adaptive.choose a.st i j x y z = ok (some (p, next)))
    (run : adaptive_choice a.x a.node a.id = ok (.Ok (), w))
    (local' : AdaptiveArm.commit (worker a l rt) i j x y z = ok (.Ok (), v)) :
    Before a.node a.id a.x l w v := by
  have before : picked a.x.spray a.id.val = some ⟨a.id, r⟩ := by
    rw [write.runtime]
    exact write.ranks.2
  have same := T.sprays.current here (T.current (p := a.id.val) (.inl rfl))
  have localRank : storeMap entryId rt.packets a.id.val = some ⟨a.id, r⟩ := by
    rw [has] at same
    exact same.trans before
  have valid := T.sprays.lstore _ has
  have read : l.spray_packet_choice a.id = ok (some r) := by
    simp [scalar.TransitionState.spray_packet_choice, has,
      StoreProof.store_get rankInst rankCopy entryId rank_reads _ valid, localRank, core.option.Option.map,
      scalar.TransitionState.spray_packet_choice.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SprayPacketEntryU32.call_once]
  obtain ⟨ps, install, inv, effect⟩ := install_rank a.id rank has valid (by
    rw [localRank]; intro no; cases no)
  have update := StoreProof.vindex_mut rt.switches 0#usize (List.getElem?_eq_some_iff.mp row).1
  simp only [AdaptiveArm.commit, worker, pick, bind_ok, uncurry_apply_pair, read, write.refined, install, update,
    ok.injEq, Prod.mk.injEq, true_and] at local'
  subst v
  obtain ⟨gs, globalInv, globalEffect, eq⟩ := write.changed
  rw [slot] at eq
  subst w
  have atSlot := write.record
  rw [slot] at atSlot
  refine ⟨advance T switch mode here write.runtime has atSlot row before globalInv globalEffect
    inv effect run, rfl, rfl, ?_⟩
  intro e stored control
  cases before.symm.trans (plain e stored control)

end LocalProof.Adaptive
