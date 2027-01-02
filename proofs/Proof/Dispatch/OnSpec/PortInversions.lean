import Proof.Dispatch.OnSpec.PortPoll
import Proof.Dispatch.OnSpec.SwitchStep

/-! # Observing one physical port of a switch step -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Assembly

variable {H M A Y : Type} {r : Setting H M A Y} {a : Raw} {mark : Bool} {seq : U64}
    {input : RoleState Rows .switch} {res : TransitionResult Rows .switch} {ps : List PortRow}
    {j payload : Nat} {p : PortRow} {q : image.SwitchQueueState}

theorem SwitchStep.grouped (step : SwitchStep r a mark seq input res)
    (many : input.privateState.rest.queues.length ≠ 1) : Grouped r a mark seq input res := by
  cases step with
  | ports _ row => exact row
  | _ => exact (many (by assumption)).elim

theorem Grouped.at_layout (group : Grouped r a mark seq input res) (layout : input.privateState.layout = some ps) :
    ByPort r a mark input res ps := by
  obtain ⟨_, eq, row⟩ := group.specified
  cases layout.symm.trans eq
  exact row

theorem Grouped.routing (group : Grouped r a mark seq input res) (remote : a.kind = .RemoteArrival) :
    Adaptive.RoutedAt r a mark input (r.values.slot a) := by
  obtain ⟨_, _, ⟨on, _⟩ | ⟨on, _⟩ | ⟨_, route, _⟩⟩ := group.specified
  · cases remote.symm.trans on
  · cases remote.symm.trans on
  · exact route

theorem ByPort.ready (row : ByPort r a mark input res ps) (wake : a.kind = .TxReady) :
    PortReady a input res ps (r.values.slot a) := by
  rcases row with ⟨_, ready, _⟩ | ⟨on, _⟩ | ⟨on, _⟩
  · exact ready
  · cases wake.symm.trans on
  · cases wake.symm.trans on

/-- A completion reads the busy slot. A remote control message reads
    the controlled link. A ready event already has its port. -/
noncomputable def affected (r : Setting H M A Y) (a : Raw) (input : RoleState Rows .switch)
    (ps : List PortRow) : Nat :=
  if a.kind = .TxComplete then Private.slot ps a.payload.val
  else if a.kind = .RemoteArrival then receiver r a input else r.values.slot a

theorem ByPort.others (row : ByPort r a mark input res ps) :
    Neighbours input res.nextState ps
      (affected r a input ps) := by
  rcases row with ⟨on, _, same⟩ | ⟨on, _, same⟩ | ⟨on, _, _, same⟩ <;> simpa [affected, on] using same

/-- Read the packet in service at this index after a wake-up.
    When the header lane is empty the scheduler chooses among open classes. -/
theorem PortReady.served (ready : PortReady a input res ps j)
    (found : ps[j]? = some p) (single : (input.privateState.rest.focus j).queues = [q])
    (data : SwitchArm.headers (input.privateState.rest.focus j) = 0)
    {next : List PortRow} {p' : PortRow} (layout : res.nextState.privateState.layout = some next)
    (after : next[j]? = some p') (busy : p'.busy = some payload) :
    ∃ state, Chosen q (SwitchReady.unpaused (input.privateState.rest.focus j))
      (waitingAt ps j p input.privateState.waiting) payload state := by
  have lt := (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨_, eq, idle, rests | ⟨i, chosen, bit, starts⟩⟩ := ready
  · cases found.symm.trans eq
    rw [Option.some.inj (layout.symm.trans rests.2.2.1), List.getElem?_set_self lt] at after
    cases after
    cases idle.symm.trans busy
  · cases found.symm.trans eq
    obtain ⟨_, state, _, _, one, _, _, _, row, _, step, _⟩ := starts
    cases single.symm.trans one
    rw [Option.some.inj (layout.symm.trans row), List.getElem?_set_self lt] at after
    cases after
    change some chosen = some payload at busy
    cases busy
    rcases step with ⟨off, pick, _⟩ | ⟨_, pick, _⟩
    · have none' : pfcOf q.pfc = none := by simpa [SwitchReady.paused, single] using off
      have open' : SwitchReady.unpaused (input.privateState.rest.focus j) = fun _ => true := by
        funext d; simp only [SwitchReady.unpaused, single, none']; rfl
      rw [open']
      exact ⟨state, by simpa only [Picked, data, ite_true] using pick⟩
    · exact ⟨state, pick⟩

end DispatchProof.OnSpec
