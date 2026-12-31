import Proof.Dispatch.OnSpec.FalconBook

/-! # The positions of the two endpoints and the source of the scale table -/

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

/-- Identification of a pair in the image. The table is built from this
    initial sender even when a reply arrives much later. -/
structure PlacedPair (r : Setting HeapT M A Y) (p : Pair) : Prop where
  source : p.source ∈ r.image.nodes
  host : p.source.kind = .host
  initial : ∃ host g h tx, r.net.host_states.val[p.source.stateSlot]? = some host ∧
    host.generators.val[p.place]? = some g ∧ g.flow = p.flow ∧ g.kind = .Falcon h ∧
    senderAt host.swift_receivers g.flow = some tx ∧ SwiftProof.senderConfigOf tx.control = p.config.swift
  target : p.target ∈ r.image.nodes
  receives : p.target.kind = .host
  flow : ∃ stream, flowOf r.net p.flow = some stream ∧ stream.target.val = p.target.id
  apart : p.source ≠ p.target

structure Located (p : Pair) (owner : NodeDescriptor) (gs : List image.FlowGeneratorState) : Prop where
  unique : ∀ {i g}, gs[i]? = some g → g.flow = p.flow → owner = p.source ∧ i = p.place
  has : owner = p.source → ∃ g h, gs[p.place]? = some g ∧ g.flow = p.flow ∧ g.kind = .Falcon h

variable (pos : PlacedPair run p) (pr : Premises run)
include pos pr

theorem PlacedPair.located (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes)
    (now : OccursAt run.net slot k) : Located p ⟨id, .host, slot⟩ k.state.generators.val := by
  obtain ⟨init, g₀, h₀, _, first, at₀, flow, kind, _⟩ := pos.initial
  constructor
  · intro i g get same
    obtain ⟨s, read⟩ := now.host
    obtain ⟨prev, was, fixed⟩ := now.fixed_at read get
    obtain ⟨slotEq, place⟩ := pr.one read first was at₀ ((congrArg Prod.fst fixed).trans (same.trans flow.symm))
    exact ⟨sole pr.machine.owned mem pos.source ⟨pos.host.symm, slotEq⟩, place⟩
  · intro source
    have eq : slot = p.source.stateSlot := congrArg NodeDescriptor.stateSlot source
    rw [← eq] at first
    have same := congrArg (·[p.place]?) (now.fixed first)
    simp only [List.getElem?_map, at₀, Option.map_some] at same
    obtain ⟨g, at', fixed⟩ := Option.map_eq_some_iff.mp same
    obtain ⟨h, tag⟩ := fixed_falcon fixed kind
    exact ⟨g, h, at', (congrArg Prod.fst fixed).trans flow, tag⟩

theorem PlacedPair.targetOf (good : Boot run.net)
    (mem : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ run.image.nodes)
    (now : OccursAt run.net slot k) (at' : receiverAt k.state.swift_receivers p.flow = some rx) :
    (⟨id, .host, slot⟩ : NodeDescriptor) = p.target := by
  obtain ⟨init, first, rx₀, read⟩ := now.rx_at (receiver_mem at')
  obtain ⟨n, declared, eq⟩ := List.mem_map.mp (pr.nodes ▸ mem)
  have role' : role n.kind = .host := congrArg NodeDescriptor.kind eq
  have kind : n.kind = .Host := by cases k : n.kind <;> simp [k, role] at role' ⊢
  have slot' : n.state_slot.val = slot := congrArg NodeDescriptor.stateSlot eq
  rw [← slot'] at first
  obtain ⟨stream, get, target⟩ := good.receives n declared kind first p.flow rx₀ read
  obtain ⟨stream', get', target'⟩ := pos.flow
  cases get.symm.trans get'
  exact List.inj_on_of_nodup_map pr.machine.ids mem pos.target
    ((congrArg NodeDescriptor.id eq).symm.trans ((congrArg UScalar.val target).symm.trans target'))

theorem PlacedPair.other (step : Crossing run m frame u) (away : frame.node ≠ p.target) :
    Other run p frame.parent :=
  fun same => (away (List.inj_on_of_nodup_map pr.machine.ids step.member pos.target (step.owner.symm.trans same))).elim

theorem PlacedPair.roots {table : swift.SwiftScaleTable} {position : Usize}
    (config : FalconProof.TxConfig p.config)
    (home : a.target.val = p.source.id) (place : position.val = p.place)
    (root : RootTable run.image.nodes run.net a.target position table) : FalconProof.TableOk p.config table := by
  obtain ⟨n, host, g, found, read, gen, built⟩ := root
  have eq : n = p.source :=
    List.inj_on_of_nodup_map pr.machine.ids (List.mem_of_find?_eq_some found) pos.source
      ((show n.id = a.target.val by simpa using List.find?_some found).trans home)
  obtain ⟨init, g₀, h₀, tx, first, at₀, _, kind, entry, same⟩ := pos.initial
  rw [eq] at read
  cases read.symm.trans first
  rw [place] at gen
  cases gen.symm.trans at₀
  exact FalconProof.table_built config kind entry same built

end DispatchProof.OnSpec.Falcon
