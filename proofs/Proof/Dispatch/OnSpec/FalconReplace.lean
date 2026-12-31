import Proof.Dispatch.OnSpec.FalconPass

/-! # Keeping an arm versus replacing it

A retained arm keeps its own pending carrier. A new arm takes its
carrier from this call. Expiry starts with no arm and must supply a
fresh carrier even if the next deadline is the same. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

open FelProof
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m u v : MachineState Rows} {id : Nat} {frame : Frame Rows} {frames : List (Frame Rows)}
  {arm : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}


open Protocols
variable {tx tx' : falcon.FalconSender} {ends ends' : Option image.SwiftHostReceivers}
  {k stop : Nat} {h' : image.FalconHandle} {f : event.FlowId} {time : U64}
  {owner : NodeDescriptor} {node : event.NodeId}

def Posted (id : Nat) (res : TransitionResult Rows .host) (pin : event.PayloadId) (deadline : Option U64) : Prop :=
  ∀ t, deadline = some t → ∃ e ∈ res.children, Carrier id pin.val t.val e

theorem Posted.asks {tick deadline : Option U64} {pin : event.PayloadId} {seq : Nat}
    (own : a.target.val = id)
    (children : ∀ e ∈ emits a seq (HostArm.asks a.target pin tick deadline), e ∈ res.children) :
    Posted id res pin deadline := by
  rintro t rfl
  let e : DaysExecutor.Event := ⟨⟨t.val, eventPhase .retransmissionTimeout, a.target.val, seq + tick.toList.length⟩,
    a.target.val, .retransmissionTimeout, pin.val, false⟩
  refine ⟨e, children _ ?_, own, rfl, rfl, rfl⟩
  have mem : e ∈ ((emits a seq (HostArm.asks a.target pin tick (some t))).filter fun e => e.kind == .retransmissionTimeout) := by
    rw [asked_timer]
    exact List.mem_singleton_self _
  exact (List.mem_filter.mp mem).1

theorem Posted.alarm {tick deadline : Option U64} {seq : Nat} (own : a.target.val = id)
    (children : ∀ e ∈ Alarm.sends a seq (Alarm.timers tick deadline), e ∈ res.children) :
    Posted id res a.payload deadline := by
  rintro t rfl
  cases tick with
  | none => exact ⟨_, children _ List.mem_cons_self, own, rfl, rfl, rfl⟩
  | some _ => exact ⟨_, children _ (List.mem_cons_of_mem _ List.mem_cons_self), own, rfl, rfl, rfl⟩

/-- Replacing just one generator changes no timer or endpoint at another position. -/
def Hits (r : Setting HeapT M A Y) (a : Raw) (g : image.FlowGeneratorState) : Prop :=
  a.kind = .RetransmissionTimeout → g.flow.val = tokenFlow r.image a

theorem Hits.other (off : a.kind ≠ .RetransmissionTimeout) : Hits run a g :=
  fun eq => (off eq).elim

namespace AtHost

variable (c : AtHost run m u id slot a mark input res)
include c

theorem safe_ne {j : Nat} (hit : Hits run a g)
    (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (there : input.privateState.rest.state.generators.val[j]? = some g') (ne : j ≠ i)
    (kind : g'.kind = .Falcon h') : Safe id a mark h' := by
  intro t _ carrier
  have source := hit (kind_injective carrier.2.1)
  have eq : a.payload.val = h'.pacing_timer_payload.val := carrier.2.2.1
  unfold tokenFlow at source
  rw [eq, (c.pin there kind).1.names] at source
  exact ne (c.current.now.single c.p.one there at' (UScalar.eq_of_val_eq source.symm))

theorem replace (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (hit : Hits run a g) (kind : g'.kind = .Falcon h') (new : senderAt ends g'.flow = some tx')
    (same : ∀ f, f ≠ g.flow → senderAt ends f = senderAt input.privateState.rest.state.swift_receivers f)
    (done : Armed run id slot res g' h' → Sender u id run.net.stop_time_ns.val g' h' tx') :
    Updated run u id slot res (input.privateState.rest.state.generators.val.set i g') ends := by
  intro j gen present handle tag post
  rcases at_place at' present with ⟨rfl, rfl⟩ | ⟨ne, old⟩
  · cases tag.symm.trans kind
    exact ⟨tx', new, done post⟩
  · exact c.stays old tag (c.safe_ne hit at' old ne tag)
      (same _ (fun eq => ne (c.current.now.single c.p.one old at' eq))) post

theorem installed {before : image.FalconHandle} {t : scalar.qp.Timers}
    (at' : input.privateState.rest.state.generators.val[i]? = some g)
    (kind : g.kind = .Falcon h) (old : Sender m id run.net.stop_time_ns.val g h tx)
    (settled : FalconSettled g'' before tx' a.key.time_ns run.net.stop_time_ns t g' h')
    (token : before.pacing_timer_payload = h.pacing_timer_payload)
    (initial : before.timer_ns = none ∨ (before.timer_ns = h.timer_ns ∧ Safe id a mark h))
    (flow : g''.flow = g.flow) (stream : SameStream h' tx') (bound : Window.Bounded tx' k)
    (idle : Idle g'' → FalconCovered tx') (children : Posted id res h.pacing_timer_payload t.timer_ns)
    (post : Armed run id slot res g' h') : Sender u id run.net.stop_time_ns.val g' h' tx' := by
  refine ⟨stream, ⟨k, bound⟩, (settled.finished idle).mp, ⟨a.key.time_ns.val, c.step.later, settled.due⟩, ?_⟩
  intro time due
  have eq : h'.pacing_timer_payload = h.pacing_timer_payload := by rw [settled.handle]; exact token
  rw [eq]
  by_cases same : h'.timer_ns = before.timer_ns
  · rcases initial with clear | ⟨was, safe⟩
    · cases (clear.symm.trans (same.symm.trans due))
    have active := was.symm.trans (same.symm.trans due)
    have prior := lookup (id := id) (slot := slot) c.basis c.one at' kind
    unfold Armed at post
    rw [settled.flow, flow, eq, due] at post
    rw [active] at prior
    exact Ringing.kept (frame := hostFrame id slot a mark input res) (f := g.flow.val)
      (old.alarm _ active) c.step c.action c.valid prior post (safe time active)
  · obtain ⟨e, mem, carrier⟩ := children time (settled.replaces.timer.trans ((ite_eq_right same).trans due))
    exact Ringing.sent c.step mem carrier

end AtHost

end DispatchProof.OnSpec.Falcon
