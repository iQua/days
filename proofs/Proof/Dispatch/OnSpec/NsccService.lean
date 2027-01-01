import Proof.Dispatch.OnSpec.NsccTurn

/-! # The host queue and the departure stamp -/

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

namespace AtCall

variable (c : AtCall run p m u h id slot a mark input res)
include c

/-- Service starts at an idle card. The original queue holds the unstamped
    ACK. The packet in service, and therefore the remote child, holds the
    stamped version. -/
theorem wakes {write} (writes : HeaderWrites write) (keeps : Preserves write)
    (on : selectiveOn run.net = true) (early : run.net.stop_time_ns.val ≤ NsccProof.maxTimeNs)
    (call : Wakes run.image write (pathsOf run.values.chosen) (writing write run.port) arm
      (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u h id slot a mark input res := by
  rcases call with ⟨_, call⟩ | ⟨_, call⟩
  · exact c.turn keeps (turns_of writes c.now (fun there => c.stands.senders.waits there) call)
  have single := serves_host call
  obtain ⟨priv, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one single).mp call
  change priv.layout = none at single
  simp only [idleFrame, Private.spend, single] at pick
  split at pick
  · obtain ⟨_, eq⟩ := pick
    exact c.finish (by rw [eq]; intro e mem; cases mem) (by rw [eq]; exact c.quiet)
  · rename_i i _
    obtain ⟨s, due, arr, next, leaves, _, _, eq⟩ := pick
    obtain ⟨stamp, d, there, _⟩ := leaves.packet
    have old := c.old.queue stamp d (List.mem_of_getElem? there)
    have left := keeps a.key.time_ns (old.leaves c.step rfl early)
    have queued := c.old.queue.later c.step (List.suffix_refl _)
    have here : AtHost p run.net.stop_time_ns.val u h ⟨id, .host, slot⟩ res.nextState := by
      rw [eq]
      exact ⟨fun home => (c.old.sender home).moves c.step, c.old.receiver,
        fun t pkt mem => queued t pkt (List.mem_of_mem_eraseIdx mem)⟩
    refine ⟨h, Change.still, here, fun e child remote pkt carried => ?_⟩
    have sent : e ∈ res.children := child
    rw [eq] at sent
    change e ∈ (servicePair s due arr next).map Recorded.wire at sent
    have payload : e.payload = s.payload.val := by
      simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at sent
      rcases sent with rfl | rfl <;> rfl
    refine served (time := stamp) c.step child remote carried ?_ ?_ left
    · change res.nextState.committedService = _; rw [eq, payload]; simp only [serveFrame, Private.engage, single]
    · change res.nextState.privateState.serving = _
      rw [eq]
      change (writing write run.port).sends .host priv.waiting[i]?.toList a = _
      rw [there, ← on]
      rfl

/-- Completion only retires the packet and may schedule a wake-up. -/
theorem completes
    (call : Completes run.image (ports finishing) arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u h id slot a mark input res := by
  obtain ⟨pr, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, eq⟩ := (Completes.one (completes_host call)).mp call
  refine c.finish ?_ (by rw [eq]; exact c.quiet)
  intro e mem remote
  rw [eq] at mem
  change e ∈ (if reserve then _ else _) at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem; cases remote
  · cases mem

end AtCall

end DispatchProof.OnSpec.Nscc
