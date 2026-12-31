import Proof.Dispatch.OnSpec.FalconAlarmAct

/-! # The host writes the result of the selected sender alarm -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Protocols FelProof
open FalconProof (senderAt receiverAt endsOf)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {m u : MachineState Rows}
  {p : Pair} {frame : Frame Rows} {stop T at_ : Nat}
  {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {gs : List image.FlowGeneratorState}
  {stages : Records} {tx tx' : falcon.FalconSender} {rx rx' : falcon.FalconReceiver}
  {ends ends' : Option image.SwiftHostReceivers} {sender : FalconSpec.Sender}
variable {id slot i : Nat} {b b' : Book} {x x' : Phase} {l l' : Listening}
  {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {f : event.FlowId} {d : image.PacketDescriptor}
  {s s' : image.HostState} {k : HostArm.Kept} {owner : NodeDescriptor} {now : U64}

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem alarm {arm rows req} (no : NoTraffic run res) (tag : TimedBy run.image run.values.loaded .FalconPacingTimer a)
    (call : FalconRings run.image arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    Handled run p u b id slot a mark input res := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rest, _, _, _, _, step, _, _, _, _, result⟩ := call
  have out : res.nextState.privateState.rest = rest := by rw [result]; rfl
  have queue : res.nextState.privateState.waiting = input.privateState.waiting := by rw [result]; rfl
  obtain ⟨flow, pos, _, g, h, change, _, _, _, at', _, kind, how, placed⟩ := step
  have off : Other run p (wire a mark) := .atSender tag
  have loc := c.post
  rw [out] at loc
  cases change with
  | none =>
    obtain ⟨rfl, _⟩ := placed
    apply c.finish _ _ _ (c.silent no)
    · rw [out]
      exact c.beside loc Beside.same.pair rfl
    · rw [out]; exact c.unaltered off rfl
    · rw [out, queue]; exact c.waiting
  | some z =>
    obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := placed
    obtain ⟨other, receivers⟩ := alarm_other (f := p.flow) how
    apply c.finish _ _ _ (c.silent no)
    · rw [out]
      intro home
      by_cases own : g.flow = p.flow
      · simp only [alloc.vec.Vec.set_val_eq]
        exact c.alarm_sent at' own kind how
      · have ne := other_place c.loc home at' own
        apply c.beside loc _ (other (Ne.symm own)) home
        simp only [alloc.vec.Vec.set_val_eq]
        exact .other ne .same
    · rw [out]; exact c.unaltered off receivers
    · rw [out, queue]; exact c.waiting

end AtCall

end DispatchProof.OnSpec.Falcon
