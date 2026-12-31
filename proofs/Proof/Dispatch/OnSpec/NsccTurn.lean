import Proof.Dispatch.OnSpec.NsccCall
import Proof.Dispatch.OnSpec.WrongSteps

/-! # The service of the selected sender and service beside it -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}
    {id slot : Nat} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {seq : U64} {timer : Option ArmedTimer} {plan : Plan HostArm.Kept}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}
/-- The optional Swift write affects only Swift headers. -/
def Preserves (write : U64 → image.PacketDescriptor → image.PacketDescriptor) : Prop :=
  ∀ {p H d} t, Travels p H d → Travels p H (write t d)

theorem preserves_plain : Preserves fun _ d => d := fun _ good => good

theorem preserves_swift : Preserves HostArm.stamped := by
  intro p H d t good own
  have before := good own
  change Words p H none (departedAt t d.kind)
  cases eq : d.kind <;> rw [eq] at before <;> first | exact before | (simp only [departedAt]; split <;> trivial)

/-- A sender's other children are timers. -/
theorem asked_not_remote {cursor : Nat} {host : event.NodeId} {token : event.PayloadId} {tick limit : Option U64}
    {e : DaysExecutor.Event} (mem : e ∈ emits a cursor (asks host token tick limit)) : e.kind ≠ .remoteArrival := by
  obtain ⟨o, inside, eq, _⟩ := emitted mem
  rw [eq]
  have away : ∀ o ∈ asks host token tick limit, EventProof.kind o.kind ≠ .remoteArrival := by
    cases tick <;> cases limit <;> simp [asks, EventProof.kind]
  exact away _ inside

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

theorem turn {write} (keeps : Preserves write) (row : HostTurns run write a seq input res) :
    Handled run p u h id slot a mark input res := by
  obtain ⟨place, cls, link, g, count, token, o, port, hop, target, turn, left⟩ := row
  obtain rfl := Option.some.inj (turn.egress.symm.trans (via_link turn.path))
  obtain ⟨mid, due, dest, next, ends, _, children⟩ := turn.children
  let work : ServiceProof.Service := ⟨a, link, o.packet.id, target, o.packet.size_bytes, mid, 0, false⟩
  have finish : (work.done due).wire ∈ res.children := by
    rw [children]; exact List.mem_append_right _ List.mem_cons_self
  have busy : Occupied u id (a.key.time_ns.val + serializationTimeNs o.packet.size_bytes.val link.rate_bps.val) :=
    .service c.step finish rfl c.step.owner ends
  have seats := c.now.attended
  rw [← c.now.occurs.image] at seats
  have at' := turn.sender
  have peer : Peer p h.copies o.new.selective := by
    cases left with
    | ordinary _ kept => exact c.old.receiver.beside kept
    | falcon _ _ same => rw [same]; exact c.old.receiver
  obtain ⟨h', change, sender, travels⟩ :
      ∃ h', Change p run.net.stop_time_ns.val a.key.time_ns.val ⟨id, .host, slot⟩ h h' ∧
        ((⟨id, .host, slot⟩ : NodeDescriptor) = p.source →
          Sender p run.net.stop_time_ns.val u h' o.new.selective
            (input.privateState.rest.state.generators.val.set place.val o.new.generator) input.privateState.rest.state.stages.val) ∧
        Travels p h'.copies o.packet := by
    by_cases own : g.flow = p.flow
    · obtain ⟨home, pos, _⟩ := c.loc.unique at' own
      have notFalcon : ∀ h, g.kind ≠ .Falcon h := by
        obtain ⟨g₀, r, _, _, there, _, kind, _⟩ := c.old.sender home
        rw [pos] at at'
        obtain rfl := Option.some.inj (there.symm.trans at')
        intro _ other
        cases kind.symm.trans other
      have awake := c.stands.senders.awake at' (taken_waits seats turn.taken at') notFalcon
      have left : Left g.flow input.privateState.rest.state.roce_selective o.new := by
        cases left with
        | ordinary _ kept => exact kept
        | falcon kind => exact (notFalcon _ kind).elim
      rw [pos] at at' awake ⊢
      obtain ⟨_, _, _, _, _, _, _, rfl, old⟩ := (c.old.sender home).current at' awake
      obtain ⟨_, rule, sender, packet⟩ := (old.frame c.step (c := asking input.privateState.rest.net count a.target a g.flow cls false)
        rfl (by rw [c.now.occurs.image]; rfl) rfl home turn.state.1 at' awake turn.frame left (by rw [← home]; exact busy)).sends
      exact ⟨_, ⟨rule, fun ne => absurd home ne⟩, fun _ => sender, packet⟩
    · refine ⟨_, .still, fun here => ?_, fun flow => absurd (turn.frame.flow.symm.trans flow) own⟩
      apply Sender.moves _ c.step
      cases left with
      | ordinary _ kept => exact (c.old.sender here).beside at' own kept
      | falcon kind _ same =>
        rw [same]
        refine (c.old.sender here).retain ?_ rfl rfl Iff.rfl
        intro q r there is
        have apart : place.val ≠ p.place := by
          intro eq
          rw [eq] at at'
          cases Option.some.inj (there.symm.trans at')
          cases kind.symm.trans is
        rw [List.getElem?_set_ne apart, there]
  have here : AtHost p run.net.stop_time_ns.val u h' ⟨id, .host, slot⟩ res.nextState := by
    rw [turn.state.2]
    refine ⟨?_, peer.later change.rule.extendsHistory, c.old.queue.later c.step change.rule.extendsHistory⟩
    intro home
    simpa only [Kept.sends, alloc.vec.Vec.set_val_eq] using sender home
  refine ⟨h', change, here, fun e mem remote d carried => ?_⟩
  have sent : e ∈ res.children := mem
  rw [children] at sent
  rcases List.mem_append.mp sent with timers | sent
  · exact absurd remote (asked_not_remote timers)
  have payload : e.payload = o.packet.id.val := by
    simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at sent
    rcases sent with rfl | rfl <;> rfl
  exact served (time := some a.key.time_ns.val) c.step mem remote carried (by
    change res.nextState.committedService = _; rw [payload, turn.state.2]) (by
    change res.nextState.privateState.serving = _; rw [turn.state.2]) (keeps a.key.time_ns travels)

end AtCall

end DispatchProof.OnSpec.Nscc
