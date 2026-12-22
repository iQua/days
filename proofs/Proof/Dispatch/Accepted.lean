import Proof.Dispatch.ArrivalArm
import Proof.Dispatch.Assembly
import Proof.Dispatch.Restart
import Proof.Dispatch.TcpTimeoutArm

/-! # What the accepted image says to all arms

`Accepted` lists the facts of the validator that more than one arm reads. `First` says for
which runs an arm is proved, if it does not cover every run yet. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **The runs of the first theorem**: no HPCC, no spraying and no Swift. -/
structure First (r : Setting HeapT M A Y) : Prop where
  hpcc : r.HPCC = false
  spray : r.SPRAY = false
  swift : Swiftless r.net

/-- **What the tables of an accepted image say**, for all arms. -/
structure Accepted (r : Setting HeapT M A Y) : Prop where
  count : r.net.nodes.val.length = r.image.nodes.length
  small : ∀ m ∈ r.image.nodes, m.id < r.image.nodes.length
  arenas : ∀ k, (r.image.stateArena k).length = match k with
    | .host => r.net.host_states.val.length
    | .switch => r.net.switch_states.val.length
  /-- A flow has one sender in the image. -/
  one : OneSender r.net
  /-- The token of a queue pair is no packet for later. -/
  steady : HostArm.Tokens r.image r.net

/-- A sender of a state is the image's sender at the same host. -/
theorem source_of {net : RustTime.image.SimulationImage} {x : Rust} (still : Still net x) {i : Nat}
    {h : RustTime.image.HostState} (at' : (states x.hosts)[i]? = some h) {g : RustTime.image.FlowGeneratorState}
    (mem : g ∈ h.generators.val) :
    ∃ s, net.host_states.val[i]? = some s ∧ ∃ g₀ ∈ s.generators.val, g₀.flow = g.flow := by
  have same := congrArg (·[i]?) still.fixed
  simp only [senders, List.getElem?_map, at', Option.map_some] at same
  obtain ⟨s, here, eq⟩ := Option.map_eq_some_iff.mp same.symm
  have inside : fixedOf g ∈ s.generators.val.map fixedOf := eq ▸ List.mem_map_of_mem mem
  obtain ⟨g₀, mem₀, one⟩ := List.mem_map.mp inside
  exact ⟨s, here, g₀, mem₀, congrArg Prod.fst one⟩

/-- **No stage of a collective has a TCP sender**, in any state of the run. A limit of the
    present arms. -/
def Setting.Tcpless (r : Setting HeapT M A Y) : Prop :=
  ∀ {x s h}, r.During x s → h ∈ states x.hosts → ∀ {p : Nat} {g : RustTime.image.FlowGeneratorState} {c t},
    h.generators.val[p]? = some g → h.stages.val[p]? = some (some c) → g.kind ≠ .Tcp t

theorem Accepted.lone (given : Accepted r) {x : Rust} (still : Still r.net x) {i j : Nat}
    {h k : RustTime.image.HostState} {flow : event.FlowId} (one : (states x.hosts)[i]? = some h)
    (two : (states x.hosts)[j]? = some k) (sends : TcpTimeout.sends h flow = true) (apart : j ≠ i) :
    ∀ g ∈ k.generators.val, g.flow ≠ flow := by
  intro g mem eq
  obtain ⟨g', mem', eq'⟩ := List.any_eq_true.mp sends
  obtain ⟨s, here, g₀, in₀, own⟩ := source_of still one mem'
  obtain ⟨t, there, g₁, in₁, own'⟩ := source_of still two mem
  obtain ⟨_, at₁⟩ := List.mem_iff_getElem?.mp in₁
  obtain ⟨_, at₀⟩ := List.mem_iff_getElem?.mp in₀
  exact apart (given.one there here at₁ at₀
    (own'.trans (eq.trans ((of_decide_eq_true eq').symm.trans own.symm)))).1

theorem Accepted.filled (given : Accepted r) {bits : SentBits} {x : Rust} (still : Still r.net x) :
    Filled bits r.image x := by
  intro k
  rw [given.arenas]
  cases k with
  | host => exact List.length_mapIdx.trans still.lengths.1
  | switch => exact List.length_mapIdx.trans still.lengths.2

/-- Without Swift the hosts are in a table. -/
theorem First.tabled (first : First r) {x : Rust} (still : Still r.net x) : ∃ t, x.hosts = .Table t :=
  of_tabled (still.form first.swift)

end DispatchProof.Assembly
