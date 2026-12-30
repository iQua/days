import Proof.Dispatch.Edges
import Proof.Dispatch.Fabric
import Proof.Dispatch.Unrecorded

/-! # Go-back-N pairs in an image with path tables

The shipped handlers of Go-back-N data and feedback release the stages with spraying switched off. A TCP sender among
these stages then sends its first window without a choice of paths. In a sprayed image no pair is Go-back-N. A Go-back-N pair can only
stand beside flows with a PLB label, and there every other flow, TCP too, keeps its static route (`Selecting`). Such a flow needs no
choice, so the two forms of the release do the same (`unsteered_draws`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime
open Completion

/-! ## A flow on its static route -/

/-- **The flow has a static route**: its row of the path table names no two switches. -/
def Unsteered (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  ∀ plan f, net.spray = some plan → plan.flows.val[(UScalar.cast .Usize flow).val]? = some f → usesPaths f = false

theorem Unsteered.plain {net : image.SimulationImage} {q : image.PacketDescriptor} (un : Unsteered net q.flow) : sprays net q = false := by
  refine Bool.eq_false_iff.mpr fun on => ?_
  simp only [sprays, Bool.and_eq_true, Option.any_eq_true] at on
  obtain ⟨_, plan, is, f, at', routed⟩ := on
  rw [un plan f is at'] at routed; cases routed

/-- The table of the flows always answers. -/
private theorem flow_lent {flows : alloc.vec.Vec spray.SprayFlowState} {caches : alloc.vec.Vec spray.SprayEpochCache}
    (flow : event.FlowId) (size : caches.val.length = flows.val.length) :
    ∃ r, scalar.SprayFlowStore.flow_mut (.Dense flows caches) flow = ok r := by
  simp only [scalar.SprayFlowStore.flow_mut, lift, bind_ok]
  by_cases inside : (UScalar.cast .Usize flow).val < flows.val.length
  · have less : UScalar.cast .Usize flow < alloc.vec.Vec.len flows := by simpa [UScalar.lt_equiv] using inside
    have less' : UScalar.cast .Usize flow < alloc.vec.Vec.len caches := by simpa [UScalar.lt_equiv, size] using inside
    rw [ite_eq_left less, ite_eq_left less']
    have inside' : (UScalar.cast .Usize flow).val < caches.val.length := size ▸ inside
    simp only [StoreProof.vindex_mut _ _ inside, StoreProof.vindex_mut _ _ inside', bind_ok]
    exact ⟨_, rfl⟩
  · have more : ¬UScalar.cast .Usize flow < alloc.vec.Vec.len flows := by simpa [UScalar.lt_equiv] using inside
    rw [ite_eq_right more]
    exact ⟨_, rfl⟩

/-- **The injection of a packet with a static route does nothing.** -/
theorem unsteered_draws {x : scalar.TransitionState} {d : image.PacketDescriptor} (choosing : Choosing x) (un : Unsteered x.image d.flow) :
    Draws true x x d := by
  suffices ∃ z, scalar.TransitionState.spray_commit_injection x d.flow d.id 0#u64 = ok (.Ok (), z) ∧ x.spray = z.spray from
    let ⟨z, run, same'⟩ := this
    ⟨rfl, by rw [ite_eq_left rfl]; exact ⟨x, z, 0#u64, rfl, rfl, run, same'⟩⟩
  unfold scalar.TransitionState.spray_commit_injection
  cases is : x.image.spray with
  | none => exact ⟨x, rfl, rfl⟩
  | some plan =>
  cases has : x.spray with
  | none => exact ⟨x, by simp only [has], has.symm⟩
  | some runtime =>
  simp only [has, StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (choosing.table runtime has), bind_ok]
  by_cases there : core.option.Option.is_some (StoreProof.storeMap choiceOf runtime.packets d.id.val) = true
  · rw [ite_eq_left there]; exact ⟨x, rfl, has.symm⟩
  rw [ite_eq_right there]
  obtain ⟨flows, caches, dense, size, aims, _⟩ := choosing.steered plan runtime is has
  obtain ⟨⟨o, back⟩, lent⟩ := flow_lent d.flow size
  rw [dense, lent]
  obtain ⟨rfl, missing, back'⟩ | ⟨f, c, rfl, atF, atC, put⟩ := flow_borrowed size lent
  · simp only [bind_ok, uncurry]
    exact ⟨_, rfl, by simp only [back', ← dense]⟩
  · obtain ⟨g, atG, aimG⟩ : ∃ g, plan.flows.val[(UScalar.cast .Usize d.flow).val]? = some g ∧ aim g = aim f := by
      have row := congrArg (·[(UScalar.cast .Usize d.flow).val]?) aims
      simp only [List.getElem?_map, atF, Option.map_some] at row
      obtain ⟨g, atG, eq⟩ := Option.map_eq_some_iff.mp row.symm
      exact ⟨g, atG, eq⟩
    have off : usesPaths f = false := (aim_fields aimG).1.symm.trans (un plan g is atG)
    simp only [bind_ok, uncurry, routed_read, off, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨flows', caches', eq, sets, sets'⟩ := put f c
    have keeps {α : Type} {l l' : alloc.vec.Vec α} {i : Nat} {v : α} (at' : l.val[i]? = some v) (set : l'.val = l.val.set i v) : l' = l := by
      obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at'
      exact (alloc.vec.Vec.eq_iff _ _).mpr (set.trans (List.set_getElem_self inside))
    rw [eq, keeps atF sets, keeps atC sets', ← dense]

/-- A call that gives no path gives none to packets with a static route. -/
theorem unsteered_all {x y : scalar.TransitionState} (choosing : Choosing x) : ∀ {ps : List image.PacketDescriptor},
    (∀ d ∈ ps, Unsteered x.image d.flow) → DrawsAll x y [] → DrawsAll x y ps
  | [], _, none' => none'
  | d :: _, un, none' => ⟨x, unsteered_draws choosing (un d List.mem_cons_self),
      unsteered_all choosing (fun e mem => un e (List.mem_cons_of_mem _ mem)) none'⟩

/-! ## The pairs of an image -/

/-- **Each TCP flow of the image has a static route.** -/
def Straight (net : image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ t, g.kind = .Tcp t → Unsteered net g.flow

/-- **Beside a Go-back-N pair no TCP flow has a choice of paths**, and the pair has none. -/
def Selecting (net : image.SimulationImage) : Prop := ∀ flow, GoBackN net flow → Unsteered net flow ∧ Straight net

/-- A sender of a reached state is one of the image, with the same fixed part. -/
private theorem sender_first {net : image.SimulationImage} {x : Rust} (still : Still net x) {slot : Nat} {h : image.HostState}
    (at' : (states x.hosts)[slot]? = some h) {g : image.FlowGeneratorState} (sender : g ∈ h.generators.val) :
    ∃ h0 ∈ net.host_states.val, ∃ g0 ∈ h0.generators.val, fixedOf g0 = fixedOf g := by
  have gens := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, at', Option.map_some] at gens
  obtain ⟨h0, first, gens⟩ := Option.map_eq_some_iff.mp gens.symm
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := gens ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  exact ⟨h0, List.mem_of_getElem? first, g0, there, eq⟩

/-- A TCP flow of a reached state has a static route. -/
theorem Straight.now {net : image.SimulationImage} {x : Rust} (straight : Straight net) (still : Still net x) {slot : Nat}
    {h : image.HostState} (at' : (states x.hosts)[slot]? = some h) {g : image.FlowGeneratorState} (sender : g ∈ h.generators.val)
    {t : image.TcpGenerator} (kind : g.kind = .Tcp t) : Unsteered net g.flow := by
  obtain ⟨h0, mem, g0, there, eq⟩ := sender_first still at' sender
  have flow : g0.flow = g.flow := congrArg Prod.fst eq
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  split at eq <;> try cases eq
  rename_i t0 kind0
  exact flow ▸ straight h0 mem g0 there t0 kind0

/-- A cumulative receiver of a reached state belongs to a Go-back-N pair of the image. -/
theorem heard_pair {net : image.SimulationImage} {x : Rust} (still : Still net x) {slot : Nat} {h : image.HostState}
    (at' : (states x.hosts)[slot]? = some h) {r : image.RoceReceiverState} (mem : r ∈ (receiversOf h).roce) : GoBackN net r.flow := by
  have same := congrArg (·[slot]?) still.replies
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, at', Option.map_some] at same
  obtain ⟨h0, first, same⟩ := Option.map_eq_some_iff.mp same.symm
  simp only [Receivers.fixed, Prod.mk.injEq, List.cons.injEq] at same
  have inside : (r.flow, r.ack_size_bytes) ∈ (receiversOf h0).roce.map fun r => (r.flow, r.ack_size_bytes) := by
    rw [same.1.2.1]; exact List.mem_map_of_mem mem
  obtain ⟨r0, there, eq⟩ := List.mem_map.mp inside
  exact ⟨h0, List.mem_of_getElem? first, .inl ⟨r0, there, congrArg Prod.fst eq⟩⟩

/-- Without a record the search finds none. -/
theorem unfound {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId} (none' : Edges.Unrecorded sel flow) :
    scalar.selective.find_sender sel flow = ok none := by
  cases sel with
  | none => rfl
  | some state =>
    unfold scalar.selective.find_sender
    dsimp only
    obtain ⟨o, search⟩ := search_ends state flow
    rw [search, bind_ok]
    cases o with
    | none => rfl
    | some position =>
      obtain ⟨t, at', named⟩ := position_flow search
      exact absurd (Result.ok_injective named ▸ List.mem_map_of_mem (List.mem_of_getElem? at')) (none' _ rfl)

/-- A RoCE sender of a reached state with cumulative feedback belongs to a Go-back-N pair of the image. -/
theorem cumulative_pair {net : image.SimulationImage} {x : Rust} (still : Still net x) {slot : Nat} {h : image.HostState}
    (at' : (states x.hosts)[slot]? = some h) {g : image.FlowGeneratorState} (sender : g ∈ h.generators.val)
    {r : image.RoceGenerator} (kind : g.kind = .Roce r) (cumulative : Edges.Cumulative net g.flow) : GoBackN net g.flow := by
  obtain ⟨h0, mem, g0, there, eq⟩ := sender_first still at' sender
  have flow : g0.flow = g.flow := congrArg Prod.fst eq
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  split at eq <;> try cases eq
  rename_i r0 kind0
  exact ⟨h0, mem, .inr ⟨g0, there, flow, ⟨r0, kind0⟩, unfound (cumulative h0 mem)⟩⟩

end DispatchProof.HostArm
