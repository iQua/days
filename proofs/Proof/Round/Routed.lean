import Proof.Dispatch.RemoteOpen
import Proof.Dispatch.SprayPaths

/-! # Which packets have a choice of a path

In a run with spraying some flows may have a static route: queue pairs with go-back-N beside flows with a PLB label. The handlers of go-back-N end a packet
without its choice, so a packet of such a pair may have none. `Routed` says this of a state of the serial run: a packet with a choice belongs to a flow
that has more than one path. It holds at the start, because the validator lists a choice only for a packet that needs one, and each call keeps it
on ordinary plans. Adaptive replies start at zero. The validator excludes Go-back-N in that case (`CoversPairs`). -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof DispatchProof
open DispatchProof.Assembly
open DispatchProof.Completion
open DispatchProof.HostArm (Unsteered)
open DispatchProof.SwitchArm (packets)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {x y : scalar.TransitionState} {net : image.SimulationImage}

/-- **A packet with a choice belongs to a flow with more than one path.** -/
def Routed (r : Setting HeapT M A Y) (x : scalar.TransitionState) : Prop :=
  ∀ p : U64, drawnFor x p ≠ none → ∀ flow : event.FlowId, (r.image.packetIdentity p.val).flow = flow.val → ¬Unsteered r.net flow

/-- For each ordinary policy the full `Routed` invariant holds. A plan
    that resets replies instead has no Go-back-N pair anywhere. -/
def CoversPairs (r : Setting HeapT M A Y) (x : scalar.TransitionState) : Prop :=
  Routed r x ∨ Routing.adaptive r.net = true ∧ ∀ flow, ¬GoBackN r.net flow

theorem CoversPairs.ordinary (h : CoversPairs r x) (off : Routing.adaptive r.net = false) :
    Routed r x := h.resolve_right fun yes => Bool.noConfusion (off.symm.trans yes.1)

theorem CoversPairs.pair (h : CoversPairs r x) {flow} (pair : GoBackN r.net flow) :
    Routed r x := h.resolve_right fun yes => yes.2 flow pair

/-- The entry of a flow with a static route has no paths. -/
theorem unsteered_entry {flow : event.FlowId} (choosing : Choosing x) (net : x.image.spray.isSome = true) (un : Unsteered x.image flow) (f : spray.SprayFlowState)
    (here : entryNow x flow = some f) : usesPaths f ≠ true := by
  obtain ⟨plan, is⟩ := Option.isSome_iff_exists.mp net
  obtain ⟨runtime, has, here⟩ := Option.bind_eq_some_iff.mp here
  obtain ⟨flows, caches, dense, _, aims, _⟩ := choosing.steered plan runtime is has
  rw [dense] at here
  obtain ⟨g, at', eq⟩ := (aimed aims _).2 f here
  rw [← (aim_fields eq).1, un plan g is at']
  exact Bool.false_ne_true

/-- **The injections of a call draw choices for flows with paths only.** -/
theorem drawn_routed {ps : List image.PacketDescriptor} (charted : ∀ plan, net.spray = some plan → Charted plan) (sprayed : net.spray.isSome = true) :
    ∀ {x : scalar.TransitionState}, x.image = net → Choosing x → (∀ d ∈ ps, drawnFor x d.id = none) → (ps.map (·.id.val)).Nodup → DrawsEach x y ps →
      ∀ p, drawnFor y p ≠ none → drawnFor x p ≠ none ∨ ∃ d ∈ ps, d.id = p ∧ ¬Unsteered net d.flow := by
  have same' : ∀ {a b : scalar.TransitionState}, a.spray = b.spray → ∀ p, drawnFor a p = drawnFor b p := fun eq p => by unfold drawnFor; rw [eq]
  induction ps with
  | nil => exact fun _ _ _ _ draws p now => .inl (by rw [← same' draws.2]; exact now)
  | cons d ps ih =>
    rintro x rfl choosing fresh distinct ⟨z, step, rest⟩ p now
    obtain ⟨own, distinct⟩ := List.nodup_cons.mp distinct
    have other : ∀ e ∈ ps, e.id ≠ d.id := fun e mem eq => own (List.mem_map.mpr ⟨e, mem, congrArg UScalar.val eq⟩)
    rcases step with ⟨image, draws⟩ | ⟨_, image, spray⟩
    · rw [ite_eq_left rfl] at draws
      obtain ⟨w, z', t, image', spray', run, eq⟩ := draws
      have before : Choosing w := choosing.of image' spray'
      have I := injected before (image'.symm ▸ charted) ((same' spray' _).trans (fresh d List.mem_cons_self)) run
      obtain ⟨_, whole⟩ := I.rest
      have after : Choosing z := I.choosing.of (by rw [image, whole, ← image']) eq
      rcases ih image after (fun e mem => by rw [same' eq, I.keeps _ (other e mem), same' spray']; exact fresh e (List.mem_cons_of_mem _ mem)) distinct rest p now with here | ⟨e, mem, named, paths⟩
      · rw [same' eq] at here
        by_cases is : p = d.id
        · subst is
          refine .inr ⟨d, List.mem_cons_self, rfl, fun un => here ?_⟩
          rw [(I.idle (unsteered_entry before (image'.symm ▸ sprayed) (image'.symm ▸ un))).2, same' spray']
          exact fresh d List.mem_cons_self
        · rw [I.keeps p is, same' spray'] at here; exact .inl here
      · exact .inr ⟨e, List.mem_cons_of_mem _ mem, named, paths⟩
    · rcases ih image (choosing.of image spray) (fun e mem => by rw [same' spray]; exact fresh e (List.mem_cons_of_mem _ mem)) distinct rest p now with here | ⟨e, mem, named, paths⟩
      · rw [same' spray] at here; exact .inl here
      · exact .inr ⟨e, List.mem_cons_of_mem _ mem, named, paths⟩

/-- The model records the flow of each packet, also of a cut one. -/
theorem observed_flow {S : StateFamily} {image : SimulationImage S} {e : Event} {d : PacketDescriptor} (at' : ObservationAt image e d) : (image.packetIdentity d.id).flow = d.flow := by
  have named : d.identity.flow = d.flow := rfl
  unfold ObservationAt at at'
  split at at'
  · rw [← at', named]
  · split at at'
    · next own =>
      rw [← named, at', own.1]
      unfold SimulationImage.wirePacket SimulationImage.copyAt
      split
      · rfl
      · split <;> rfl
    · rw [← at'.1, named]

/-- Even when a duplicate starts a delayed ACK after completion, the
    receiver can echo its saved label only on a flow with paths. -/
private theorem label_routed {flow} (woven : ∀ plan, net.spray = some plan → Woven net plan)
    (image : x.image = net) (label : x.has_label flow = ok true) : ¬Unsteered net flow := by
  intro un
  unfold scalar.TransitionState.has_label at label
  rw [image] at label
  cases is : net.spray with
  | none => rw [is] at label; cases same label
  | some plan =>
  rw [is] at label
  simp only [alloc.vec.Vec.deref, lift, core.slice.Slice.get, bind_ok] at label
  cases at' : plan.flows.val[(UScalar.cast .Usize flow).val]? with
  | none => simp at at'; simp [at'] at label
  | some f =>
  have checked := woven plan is
  obtain ⟨_, _, flows⟩ := checked.flows
  obtain ⟨_, _, run⟩ := flows f (List.mem_of_getElem? at')
  have plain : f.plb = none := by
    rcases SprayProof.validate_flow_spray_state_sound _ _ _ _ _ _ checked.joined.wired.params_match run with
      ⟨_, no, _⟩ | ⟨_, ok⟩
    · exact no
    split at ok
    · exact ok.2.2.2
    · have routed := ok.1
      rw [HostArm.routed_read, un plan f is at'] at routed
      cases same routed
  simp at at'
  simp [at', plain] at label

/-- **Each call keeps it.** -/
theorem routed_kept (listed : HostArm.Listed r.image r.values.identity) (still : HostArm.Still r.net x) (still' : HostArm.Still r.net y)
    (known : ∀ p t, r.facts.identity x p = some t → r.values.identity p = some t)
    (woven : ∀ plan, r.net.spray = some plan → Woven r.net plan) {e : Event} {seen : List PacketDescriptor} (observed : ∀ d ∈ seen, ObservationAt r.image e d)
    (drew : SwitchArm.Drew x y e seen) (before : CoversPairs r x) : CoversPairs r y := by
  cases active : Routing.adaptive r.net with
  | true =>
    obtain ⟨plan, has, mode⟩ := Routing.adaptive_iff.mp active
    exact .inr ⟨active, fun _ pair => by cases mode.symm.trans ((woven plan has).neighbour pair).1⟩
  | false =>
  have routed := before.ordinary active
  left
  intro p now flow named un
  have on : x.spray.isSome = true := by
    rw [still.sprays, ← still'.sprays]
    cases has : y.spray with
    | none => exact absurd (by unfold drawnFor; rw [has]; rfl) now
    | some _ => rfl
  obtain ⟨w, ds, undrawn', choosing, noted, fresh, distinct, each, all⟩ := drew on still.choosing
  rcases drawn_routed (fun plan is => (woven plan is).charted) (still.sprays ▸ on) (undrawn'.1.trans still.image) choosing fresh distinct each p now with had | ⟨d, mem, rfl, paths⟩
  · rcases noted p had with had | ⟨q, inside, id, _, own, eq, reply, replyEq, s, here, same', had⟩
    · exact routed p had flow named un
    · have flows : flow.val = s.descriptor.flow.val := by rw [← named, ← id, observed_flow (observed q inside), replyEq]; exact congrArg UScalar.val same'
      rcases had with old | saved
      · have chosen := old.resolve_right fun yes => Bool.noConfusion (active.symm.trans (still.image ▸ yes))
        refine routed own chosen flow ?_ un
        rw [eq, listed.packet (known e.payload ((SwitchArm.factsOf s.descriptor).original r.net) (by change (packets x e.payload).map _ = _; rw [← eq, here]; rfl)),
          SwitchArm.Facts.original_flow, flows]
        rfl
      · have sameFlow := same'.trans (UScalar.eq_of_val_eq flows.symm)
        exact label_routed woven still.image saved.2.2 (sameFlow.symm ▸ un)
  · have inside : Trace.descriptor HostArm.kindOf d ∈ seen := List.mem_of_mem_filter (all ▸ List.mem_map_of_mem mem)
    have flows := observed_flow (observed _ inside)
    refine paths ?_
    rwa [show d.flow = flow from UScalar.eq_of_val_eq (flows.symm.trans named)]

end RoundProof
