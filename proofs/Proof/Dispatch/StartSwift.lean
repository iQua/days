import Proof.Dispatch.StartArms
import Proof.Dispatch.SwiftPaces
import Proof.Dispatch.SwiftStore

/-! # The start of a run with Swift

The Swift arms of a host ask three things of a run at its start.

* The host store lists the Swift pairs of each host and has their delay tables. `new_store`
  ([SwiftStore.lean](SwiftStore.lean)) proves it for the hosts of the first state. `Lists` says it with the
  hosts of the image (`Starts.lists`), so it holds in each later state whose store has the same
  tables. `Lists.placed` and `Lists.scaled` read them in such a state.
* The token of each Swift pair and the packet of each drain timer are timer packets
  (`Passed.swift_tokens`, `Passed.drain_tokens`).
* Each timer packet is loaded, and is one of RoCE or Swift (`Launch.swift_loaded`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Model Completion SwitchArm

/-- **The tables for Swift in a host store are those of the image.** -/
structure Lists (net : image.SimulationImage) (store : scalar.HostStore) : Prop where
  /-- The list of a host has the places of its Swift pairs, in order. -/
  places : ∀ {slot : Usize} {h : image.HostState} {l : Slice Usize}, net.host_states.val[slot.val]? = some h →
    scalar.HostStore.swift_positions store slot = ok l → l.val.map UScalar.val = swiftPlaces h.generators.val
  /-- The delay table of a pair is computed from the configuration of the pair. -/
  scales : ∀ {slot p : Usize} {h : image.HostState} {g : image.FlowGeneratorState} {q : image.SwiftGenerator}
    {t : swift.SwiftScaleTable}, net.host_states.val[slot.val]? = some h → h.generators.val[p.val]? = some g →
      g.kind = .Swift q → scalar.HostStore.swift_table store slot p = ok (some t) → scaleOf q = ok t

/-- Whether a sender uses Swift. -/
private def swifts (g : image.FlowGeneratorState) : Bool := match g.kind with
  | .Swift _ => true
  | _ => false

private theorem swifts_fixed {g g' : image.FlowGeneratorState} (same : fixedOf g = fixedOf g') : swifts g = swifts g' := by
  unfold swifts
  cases one : g.kind <;> cases two : g'.kind <;> first | rfl | simp [fixedOf, one, two] at same

private theorem places_fixed {l l' : List image.FlowGeneratorState} (same : l.map fixedOf = l'.map fixedOf) :
    swiftPlaces l = swiftPlaces l' := by
  have count : l.length = l'.length := by simpa using congrArg List.length same
  unfold swiftPlaces
  rw [count]
  refine List.filter_congr fun i _ => ?_
  have here := congrArg (·[i]?) same
  simp only [List.getElem?_map] at here
  cases one : l[i]? with
  | none => cases two : l'[i]? with
    | none => rfl
    | some g => rw [one, two] at here; cases here
  | some g => cases two : l'[i]? with
    | none => rw [one, two] at here; cases here
    | some g' =>
      rw [one, two] at here
      exact swifts_fixed (Option.some.inj here)

/-- **The lists of Swift pairs are right in each state of the run.** -/
theorem Lists.placed {net : image.SimulationImage} {x : Rust} (lists : Lists net x.hosts) (still : Still net x) : Placed x := by
  intro slot s l host read
  obtain ⟨h, first, gens, _⟩ := still.host_at host
  rw [lists.places first read, places_fixed gens]

/-- **The delay tables are right in each state** in which the pairs have the configuration of the image. -/
theorem Lists.scaled {net : image.SimulationImage} {x : Rust} (lists : Lists net x.hosts)
    (configured : ∀ {slot : Nat} {s : image.HostState}, (states x.hosts)[slot]? = some s →
      ∃ h, net.host_states.val[slot]? = some h ∧ s.generators.val.map Start.scaling = h.generators.val.map Start.scaling) : Scaled x := by
  intro slot p s g q t host at' kind read
  obtain ⟨h, first, same⟩ := configured host
  have here := congrArg (·[p.val]?) same
  simp only [List.getElem?_map, at', Option.map_some] at here
  obtain ⟨g0, there, eq⟩ := Option.map_eq_some_iff.mp here.symm
  cases kind0 : g0.kind with
  | Swift q0 =>
    simp only [Start.scaling, kind, kind0, Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨one, two, three⟩ := eq
    have := lists.scales first there kind0 read
    simpa only [scaleOf, one, two, three] using this
  | _ => simp [Start.scaling, kind, kind0] at eq

end DispatchProof.HostArm

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf states Lists SwiftTokens DrainTokens swiftToken receiversOf)

variable {HeapT M A Y : Type} [Ord M] {im : Image} {l : Launch HeapT M A Y} {mode : scalar.ObservationMode} {x : State}

/-- **The first state has the lists and the delay tables of the image.** `built` is `new_store`. -/
theorem Starts.lists (start : Starts im mode x) (built : SwiftStore x.hosts (states x.hosts)) : Lists im x.hosts := by
  have here {slot : Nat} {h : image.HostState} (at' : im.host_states.val[slot]? = some h) :
      ∃ s, (states x.hosts)[slot]? = some s ∧ s.generators = h.generators := by
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at'
    have low : slot < (states x.hosts).length := start.hosts.length_eq ▸ inside
    exact ⟨_, List.getElem?_eq_getElem low, congrArg (·.generators) (start.hosts.get inside low).1⟩
  constructor
  · intro slot h l host read
    obtain ⟨s, own, same'⟩ := here host
    exact same' ▸ placed_of built rfl rfl own read
  · intro slot p h g q t host at' kind read
    obtain ⟨s, own, same'⟩ := here host
    exact scaled_of built rfl rfl own (same' ▸ at') kind read

/-- **The token of each Swift pair is a timer packet**, for the arrivals at a host with Swift. -/
theorem Passed.swift_tokens {via : Wiring.Choices} (p : Passed l.im via) (start : Starts l.im mode l.x) :
    SwiftTokens l.setting.image l.im := by
  intro h host g mem token is
  have own : tokenOf g = some token := by
    cases kind : g.kind <;> simp only [swiftToken, HostArm.fixedOf, kind, reduceCtorEq] at is
    simpa [tokenOf, kind] using is
  exact (Senders.token_known (p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start (log := l.log))
    p.tokens host mem own).1

/-- **The validator found the packet of each drain timer** (`validate_receiver_drain`). -/
def Drained (im : Image) : Prop :=
  ∀ h ∈ im.host_states.val, ∀ r ∈ (receiversOf h).swift,
    ∃ d ∈ im.initial_packets.val, d.id = r.drain_timer_payload ∧ d.kind = .SwiftDrainTimer

/-- **The packet of each drain timer of the image is a timer packet.** -/
theorem Drained.known {via : Wiring.Choices} (drained : Drained l.im) (p : Passed l.im via) (start : Starts l.im mode l.x) :
    ∀ h ∈ l.im.host_states.val, ∀ r ∈ (receiversOf h).swift,
      (l.setting.image.packetIdentity r.drain_timer_payload.val).kind = .rocePacingTimer := by
  intro h host r mem
  obtain ⟨d, declared, id, kind⟩ := drained h host r mem
  have ticks : kindOf d.kind = .rocePacingTimer := by rw [kind]; rfl
  have known := (p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start (log := l.log)).packets d
    (Senders.token_imported declared ticks)
  rw [← id]
  exact (congrArg DaysExecutor.PacketIdentity.kind known).trans ticks

/-- **`DrainTokens` of the run**, if no call changes the packet that a receiver has for its timer (`fixed`). -/
theorem Passed.drain_tokens {via : Wiring.Choices} (p : Passed l.im via) (start : Starts l.im mode l.x) (drained : Drained l.im)
    {reached : Reached HostArm.Kept}
    (fixed : ∀ {x m}, reached x m → (states x.hosts).map (fun s => (receiversOf s).swift.map (·.drain_timer_payload)) =
      l.im.host_states.val.map fun s => (receiversOf s).swift.map (·.drain_timer_payload)) :
    DrainTokens l.setting.image reached := by
  intro x m slot s there host r mem
  have here := congrArg (·[slot]?) (fixed there)
  simp only [List.getElem?_map, host, Option.map_some] at here
  obtain ⟨s0, first, eq⟩ := Option.map_eq_some_iff.mp here.symm
  obtain ⟨r0, inside, eq'⟩ := List.mem_map.mp (eq ▸ List.mem_map_of_mem mem :
    r.drain_timer_payload ∈ (receiversOf s0).swift.map (·.drain_timer_payload))
  exact eq' ▸ drained.known p start s0 (List.mem_of_getElem? first) r0 inside

/-- The packets that carry a timer in a run with Swift: the tokens of a RoCE and of a Swift
    pair, and the packet of a drain timer. -/
def Swiftly (kind : image.PacketKind) : Prop :=
  kind = .RocePacingTimer ∨ kind = .SwiftPacingTimer ∨ kind = .SwiftDrainTimer

omit [Ord M] in
/-- **The run starts with each timer packet**, one of RoCE or Swift. `plain` says that an image
    with Swift has no token of HPCC. -/
theorem Launch.swift_loaded (start : Starts l.im mode l.x) (fits : l.fits = Edges.Fits l.im)
    (plain : ∀ d ∈ l.im.initial_packets.val, d.kind ≠ .HpccPacingTimer) (p : Nat)
    (token : (l.setting.image.packetIdentity p).kind = .rocePacingTimer) :
    ∃ u, l.setting.values.loaded p = some u ∧ Swiftly u.2.kind := by
  refine start.tokens (Launch.unmade fits) (fun d mem is => ?_) p token
  have other := plain d mem
  cases kind : d.kind <;> simp_all [kindOf, Swiftly]

end DispatchProof.Start
