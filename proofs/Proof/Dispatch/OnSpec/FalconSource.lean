import Proof.Dispatch.OnSpec.FalconAtCall

/-! # A source injection cannot have manufactured a frame of this pair -/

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

theorem source_other {born : Born} {time : Option Nat}
    (kind : a.kind = .PacketArrival) (came : run.brings a = some (time, d))
    (does : Sources input a { d with ecn_marked := run.values.marks a } born)
    (loc : Located p ⟨id, .host, slot⟩ born.state.generators.val)
    (flow : d.flow = p.flow) (watched : Watched d.kind) : False := by
  obtain ⟨_, mapped⟩ := c.pr.mapped
  obtain ⟨_, _, _, _, first, at₀, named, _⟩ := c.pos.initial
  have home := c.step.source_host c.pr.machine c.pr.listed mapped c.pos.source c.pos.host first at₀ kind came
    (flow.trans named.symm)
  cases does with
  | preloaded alone =>
    obtain ⟨g, h, get, own, _⟩ := c.loc.has home
    obtain ⟨idx, has, run⟩ := alone
    refine c.localFacts.covers _ (by unfold finder; rw [has]; rfl) p.place g get ?_
    rw [own, ← flow]
    change stage_index.HostStageIndex.first_generator idx.index d.flow = _ at run
    unfold stage_index.HostStageIndex.first_generator at run
    obtain ⟨_, look, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run; exact look
  | @constant position g g' nodes _ _ generators _ found _ at' _ step _ stored =>
    have eq := c.localFacts.now.occurs.named found.choose_spec.1 found.choose_spec.2 at'
    obtain ⟨_, place⟩ := c.loc.unique at' (eq.trans flow)
    obtain ⟨z, h, get, _, tag⟩ := loc.has home
    change generators.val[p.place]? = _ at get
    rw [stored, ← place, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at get
    cases get
    obtain ⟨_, plain⟩ := constant_made step
    cases plain.symm.trans tag
  | tcp _ tcp | sack _ tcp | paced _ tcp =>
    change d.kind = .TcpData _ at tcp
    rw [tcp] at watched
    contradiction

theorem source (no : NoTraffic run res) (kind : a.kind = .PacketArrival)
    (does : Injects run.brings run.values.marks run.values.carried .host input a plan)
    (follow : Follows input a mark seq plan res) :
    Handled run p u b id slot a mark input res := by
  have apart := injects c.localFacts.now.occurs does
  have arrived : (wire a mark).kind = .packetArrival := by change EventProof.kind a.kind = _; rw [kind]; rfl
  have off : Other run p (wire a mark) := .notPacing (by rw [arrived]; decide)
  apply c.follows no follow (fun loc => c.beside loc apart.beside.pair (by unfold senderAt; rw [apart.ends]))
    (c.unaltered off (by unfold receiverAt; rw [apart.ends]))
  have loc := c.post
  rw [follow.rest] at loc
  obtain ⟨time, d, born, came, source, rfl⟩ := does
  have left : Outbox p b.source.awake u
      (fun j => if j = a.payload.val then (run.values.carried a.payload.val a.target.val).bitmap
        else input.privateState.rest.bitmaps j) input.privateState.waiting := by
    apply c.waiting.other
    intro t z wait
    have ne : z.id.val ≠ a.payload.val := before_arrival c.step (.inr arrived) wait
    exact if_neg ne
  refine Outbox.subset ?_ apart.queue
  unfold Falcon.incoming
  rw [came]
  intro t z mem
  rcases List.eq_or_mem_of_mem_insertIdx mem with eq | was
  · cases eq; exact fun flow watched => (c.source_other kind came source loc flow watched).elim
  · exact left t z was

end AtCall

end DispatchProof.OnSpec.Falcon
