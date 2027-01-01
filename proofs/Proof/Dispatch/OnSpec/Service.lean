import Proof.Dispatch.OnSpec.State

/-! # The transmitter of a port

A wake-up starts the service of one packet (`Departs`) or finds none (`Dozes`), and the last bit of a packet ends its service
(`ServiceEnds`). Each of the three fixes the whole state of the port after the step and all events that the step sends. The rows of the
protocols say which packet leaves and what becomes of the protocol state. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {k : NodeKind}

/-- **The packet at place `i` of the queue starts its service.** `Leaves` fixes its link, its next LP, and the times at which it has left
    and arrives. A control frame of the link (`ahead`) goes first. The packet leaves the queue, the port keeps the state `rest`, and the
    wake-up is spent. The marks include any CE bit that the port sets at departure. -/
def Departs (image : SimulationImage Rows) (port : Model.Port (Role HostArm.Kept)) (a : Raw) (seq : U64) (input : RoleState Rows k) (i : Nat)
    (rest : Role HostArm.Kept k) (res : TransitionResult Rows k) : Prop :=
  let p := input.privateState
  let first := port.ahead k p.rest p.waiting i a seq
  ∃ s d arr next, Leaves image port a seq p input.serviceQueue input.marked i s d arr next first ∧
    res.nextState = ⟨{ started p rest i s.seq.val with serving := port.sends k p.waiting[i]?.toList a }, input.serviceQueue.eraseIdx i,
      [s.payload.val], remark (atService input.marked s.payload.val s.marked) s.payload.val⟩ ∧
    res.children = (first.toList ++ servicePair s d arr next).map Recorded.wire ∧ res.supersededTimer = none

/-- **The wake-up finds no packet that may leave.** It is spent, and nothing else changes. -/
def Dozes (input : RoleState Rows k) (res : TransitionResult Rows k) : Prop :=
  res.nextState = { input with privateState := { input.privateState with wake := false } } ∧ res.children = [] ∧ res.supersededTimer = none

/-- **The packet in service has left.** The port keeps the state `rest`. If a packet may follow and no wake-up waits, the port sends itself a
    wake-up with the name `token`. -/
def ServiceEnds (a : Raw) (seq : U64) (input : RoleState Rows k) (token : Option Nat) (rest : Role HostArm.Kept k) (res : TransitionResult Rows k) : Prop :=
  ∃ next : Option U64, next.map (·.val) = token ∧
    let wakes := !(input.privateState.awake a.payload.val) && next.isSome
    res.nextState = ⟨{ completed input.privateState rest wakes a.payload.val with cursor := seq.val + (if wakes then 1 else 0) }, input.serviceQueue,
      input.privateState.remaining a.payload.val, input.marked.filter (· != a.payload.val)⟩ ∧
    res.children = (if wakes then [(Host.wake { a with payload := next.getD a.payload } seq).wire] else []) ∧ res.supersededTimer = none

section
variable {image : SimulationImage Rows} {port : Model.Port (Role HostArm.Kept)} {a : Raw} {seq : U64} {input : RoleState Rows k} {i : Nat}
  {after : Role HostArm.Kept k} {res : TransitionResult Rows k} {token : Option Nat}

theorem Departs.rest (departs : Departs image port a seq input i after res) : res.nextState.privateState.rest = after := by
  obtain ⟨s, d, arr, next, _, state, _⟩ := departs; rw [state]; rfl

theorem ServiceEnds.rest (ends : ServiceEnds a seq input token after res) : res.nextState.privateState.rest = after := by
  obtain ⟨_, _, state, _⟩ := ends; rw [state]; rfl

theorem Dozes.rest (dozes : Dozes input res) : res.nextState.privateState.rest = input.privateState.rest := by rw [dozes.1]

/-- The packet that starts its service was in the queue, and it is the packet in service. -/
theorem Departs.serves (departs : Departs image port a seq input i after res) :
    res.nextState.committedService = input.serviceQueue[i]?.toList ∧ res.nextState.serviceQueue = input.serviceQueue.eraseIdx i ∧
      i < input.serviceQueue.length := by
  obtain ⟨s, d, arr, next, leaves, state, _⟩ := departs
  exact ⟨by rw [state, leaves.at']; rfl, by rw [state], (List.getElem?_eq_some_iff.mp leaves.at').1⟩

/-- Only a wake-up starts a service. -/
theorem serves_ready {h : model.TransitionHandler} {id slot : Nat} {mark : Bool} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} (call : Serves image port h (⟨id, k, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    a.kind = .TxReady := by
  obtain ⟨_, _, _, _, _, ready, _⟩ := call; exact ready

theorem serves_host {h : model.TransitionHandler} {id slot : Nat} {mark : Bool} {rows : List Recorded}
    {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {req : Option scalar.SupersededTimer} (call : Serves image port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    input.privateState.layout = none := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, ⟨_, free⟩, _⟩ := call
  exact Private.free_host free

/-- **A wake-up starts the service of the packet that the port picks**, or finds none. -/
theorem departs_or_dozes (one : input.privateState.layout = none) {h : model.TransitionHandler} {id slot : Nat} {mark : Bool} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} (call : Serves image port h (⟨id, k, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    let p := input.privateState
    port.pick k p.rest a input.serviceQueue p.waiting = none ∧ Dozes input res ∨
      ∃ i, port.pick k p.rest a input.serviceQueue p.waiting = some i ∧ Departs image port a seq input i (port.start k p.rest p.waiting i a) res := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one one).mp call
  change p.layout = none at one
  split at pick
  · rename_i none'
    obtain ⟨_, rfl⟩ := pick
    exact .inl ⟨none', by simp [Dozes, idleFrame, Private.occupied, Private.spend, one, spent]⟩
  · rename_i i picks
    obtain ⟨s, d, arr, next, leaves, _, _, rfl⟩ := pick
    refine .inr ⟨i, picks, s, d, arr, next, leaves, ?_, rfl, rfl⟩
    simp only [serveFrame, Private.engage, Private.moveMark, one]

/-- **The end of a service.** -/
theorem ends_of {disc : Discipline (Role HostArm.Kept)} {h : model.TransitionHandler} {id slot : Nat} {mark : Bool} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} (call : Completes image disc h (⟨id, k, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    let p := input.privateState
    ServiceEnds a seq input (disc.tokenAt k p a input.serviceQueue) (disc.finishAt k p a) res := by
  obtain ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, named, rfl, _, _, rfl⟩ := call
  exact ⟨next, named, rfl, rfl, rfl⟩

theorem completes_host {disc : Discipline (Role HostArm.Kept)} {h : model.TransitionHandler} {id slot : Nat} {mark : Bool}
    {input : RoleState Rows .host} {res : TransitionResult Rows .host} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} (call : Completes image disc h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    input.privateState.layout = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, holds, _⟩ := call
  exact holds.host rfl

theorem ends_host {disc : Discipline (Role HostArm.Kept)} {h : model.TransitionHandler} {id slot : Nat} {mark : Bool}
    {input : RoleState Rows .host} {res : TransitionResult Rows .host} {rows : List Recorded}
    {req : Option scalar.SupersededTimer} (call : Completes image disc h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    let p := input.privateState
    ServiceEnds a seq input (disc.token .host p.rest a input.serviceQueue p.waiting) (disc.finish .host p.rest p.serving a) res := by
  have ends := ends_of call
  simpa only [Discipline.tokenAt, Discipline.finishAt, completes_host call] using ends

theorem ServiceEnds.one (one : input.privateState.layout = none) :
    ServiceEnds a seq input token after res ↔ ∃ next : Option U64, next.map (·.val) = token ∧
      let wakes := !input.privateState.wake && next.isSome
      res.nextState = ⟨{ input.privateState with
        serving := [], wake := input.privateState.wake || wakes
        departed := input.privateState.departed + 1, cursor := seq.val + (if wakes then 1 else 0)
        rest := after }, input.serviceQueue, [], input.marked.filter (· != a.payload.val)⟩ ∧
      res.children = (if wakes then [(Host.wake { a with payload := next.getD a.payload } seq).wire] else []) ∧
      res.supersededTimer = none := by
  simp [ServiceEnds, Private.awake, Private.remaining, Private.services, Model.completed, one]

end

end DispatchProof.OnSpec
