import Proof.Dispatch.Spec
import Proof.Time.Obligations
import Proof.Fel.Retire
import DaysExecutor.RunComposition

/-! # Scalar dispatch through resolve_transition and the M3 emission sequence

The argument to the selected handler includes the complete event, the
descriptor and that descriptor's role state. Its graph is a parameter.
Only successful returns with the actual ordered batch enter the relation.
-/

namespace DispatchProof

open DaysExecutor DispatchSpec FelProof.Live EventProof RustTime
open Aeneas.Std (U64 Usize)
open Aeneas.Std.Result

variable {S : StateFamily}

structure Reply where
  handler : model.TransitionHandler
  start : U64
  initial : Children
  records : List Recorded
  last : U64
  output : Children
  request : Option scalar.SupersededTimer

/-- A role implementation supplies this graph. The cursor is part of
    the call, so an implementation must bind it to its own private state. -/
abbrev Body (S : StateFamily) :=
  model.TransitionHandler → (node : NodeDescriptor) → Raw → Bool →
    RoleState S node.kind → U64 → List Recorded → Option scalar.SupersededTimer →
    TransitionResult S node.kind → Prop

def Request : Option scalar.SupersededTimer → Event → Option ArmedTimer → Prop
  | none, _, none => True
  | some s, e, some t => MatchesRequest s e t
  | _, _, _ => False

structure Returned (body : Body S) (node : NodeDescriptor) (a : Raw) (mark : Bool)
    (input : RoleState S node.kind) (r : TransitionResult S node.kind) (b : Reply) : Prop where
  target : node.id = a.target.val
  selected : model.resolve_transition (rustRole node.kind) a.kind = ok (some b.handler)
  called : body b.handler node a mark input b.start b.records b.request r
  empty : b.initial.val = []
  batch : Batch a b.start b.initial b.records b.last b.output
  children : r.children = b.records.map Recorded.wire
  request : Request b.request (wire a mark) r.supersededTimer

def graph (body : Body S) : TransitionRelation S := fun node e input result =>
  ∃ a mark b, e = wire a mark ∧ Returned body node a mark input result b

theorem role_round_trip (n : NodeKind) : role (rustRole n) = n := by cases n <;> rfl

theorem realized (body : Body S) : Realized (graph body) := by
  rintro node _ input result ⟨a, mark, b, rfl, h⟩
  exact ⟨_, a, mark, _, _, _, _, _, _, (role_round_trip node.kind).symm,
    h.target, rfl, h.selected, h.batch, h.children⟩

/-- The role/event pair identifies the concrete branch for every
    supported pending event. Invalid pairs have no successful return. -/
theorem lookup (image : SimulationImage S) (state : MachineState S) (wf : MachineWellFormed image state)
    (m : Mark) (a : Raw) (mem : project m a ∈ state.pending) :
    ∃ n ∈ image.nodes, n.id = a.target.val ∧
      ∃ h, model.resolve_transition (rustRole n.kind) a.kind = ok (some h) ∧
        handler h = (n.kind, (project m a).kind) := by
  obtain ⟨_,n,hn,eq,supported⟩ := wf.2.2.2.1 _ mem
  have yes : roleSupports (role (rustRole n.kind)) (kind a.kind) := by
    rw [role_round_trip]
    exact supported
  obtain ⟨h, selected⟩ := (supported_iff ..).mpr yes
  exact ⟨n, hn, eq.symm, h, selected, by rw [(handler_iff ..).mp selected, role_round_trip]; rfl⟩

/-- Global assumptions used by machine preservation. The origin, phase,
    uniqueness and strict advance obligations come from the checked calls. -/
structure Laws (image : SimulationImage S) (body : Body S) : Prop where
  ids : UniqueNodeIds image
  oracle : DescriptorOracleWellFormed image
  targets : GeneratedEventsRoleCorrect image (graph body)
  descriptors : TransitionDescriptorEffectsCoherent image (graph body)

theorem replay (image : SimulationImage S) (body : Body S) (laws : Laws image body)
    (determinate : TransitionDeterministic (graph body))
    (observations : TransitionObservationsUseEventKey (graph body)) :
    ReplayAssumptions image (graph body) :=
  ⟨laws.ids, laws.oracle, determinate, laws.targets,
    (child_obligations (realized body)).1, laws.descriptors, observations⟩

/-- The bridge from the raw event at the head of the FEL to a frame.
    The mark function records wire metadata by full raw event. -/
structure Called (image : SimulationImage S) (body : Body S) (m : Mark)
    (before : MachineState S) (a : Raw) (b : Reply) (f : Frame S) : Prop where
  member : f.node ∈ image.nodes
  parent : f.parent = project m a
  input : f.input = before.localState f.node
  start : b.start.val = before.nextOriginSeq f.node.id
  returned : Returned body f.node a (m a) f.input f.result b
  marks : ∀ row ∈ b.records, m row.event = row.marked

variable {image : SimulationImage S} {body : Body S} {m : Mark}
         {before : MachineState S} {a : Raw} {b : Reply} {f : Frame S}

theorem Called.transition (h : Called image body m before a b f) :
    graph body f.node f.parent (before.localState f.node) f.result := by
  rw [← h.input]
  exact ⟨a, m a, b, h.parent, h.returned⟩

theorem Called.branch (h : Called image body m before a b f) :
    handler b.handler = (f.node.kind, f.parent.kind) := by
  rw [(handler_iff ..).mp h.returned.selected, role_round_trip, h.parent]
  rfl

theorem Called.output (h : Called image body m before a b f) :
    b.output.val.map (project m) = f.result.children ∧
    b.last.val = before.nextOriginSeq f.node.id + f.result.children.length := by
  obtain ⟨_, count, written⟩ := batch_result h.returned.batch
  rw [written, h.returned.empty, List.nil_append, h.returned.children, List.map_map,
    List.length_map, count, h.start]
  refine ⟨List.map_congr_left fun row mem => ?_, rfl⟩
  simp only [Function.comp_apply, project, h.marks row mem, Recorded.wire]

theorem Called.valid (h : Called image body m before a b f)
    (remote : RemoteChildrenCertified image f.node f.parent f.result) :
    Frame.Valid image (graph body) f := by
  have tr := h.transition
  rw [← h.input] at tr
  obtain ⟨target, supported⟩ := role_correct (realized body) _ _ _ _ tr
  refine ⟨h.member, target, supported, tr, ?_⟩
  intro child mem
  obtain ⟨later, owner, phase⟩ := child_headers (realized body) _ _ _ _ tr child mem
  refine ⟨later, owner, phase, ?_⟩
  intro other
  obtain ⟨c, hc, carries, delay⟩ := remote child mem other
  exact ⟨c, hc, carries, delay, delay.lowerBound⟩

private theorem sequence {start : Nat} {records : List Recorded} (keys : Keys a start records) :
    ChildrenUseOriginSequence a.target.val start (records.map Recorded.wire) := by
  induction records generalizing start with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨⟨owner, seq, _⟩, rest⟩ := keys
    exact ⟨owner, seq, ih rest⟩

/-- Freshness covers every allocated key, including retired ones. -/
theorem Called.allocation (h : Called image body m before a b f)
    (wf : MachineWellFormed image before) :
    ChildrenUseOriginSequence f.node.id (before.nextOriginSeq f.node.id) f.result.children ∧
    UniqueEventKeys f.result.children ∧
    (∀ child ∈ f.result.children, child.key ∉ before.allocatedKeys) ∧
    FreshEventKeys f.result.children (before.pending.erase f.parent) := by
  have keys := (batch_result h.returned.batch).1
  have fresh (child : Event) (mem : child ∈ f.result.children) :
      child.key ∉ before.allocatedKeys := by
    rw [h.returned.children] at mem
    obtain ⟨row, hit, rfl⟩ := List.mem_map.mp mem
    obtain ⟨lo, _, origin, _⟩ := keys_member keys row hit
    intro old
    have bound := (wf.2.2.1 _ old).1
    change row.event.key.origin_seq.val < before.nextOriginSeq row.event.key.origin_node.val at bound
    rw [origin, ← h.returned.target, ← h.start] at bound
    exact Nat.not_lt_of_le lo bound
  refine ⟨?_, ?_, fresh, ?_⟩
  · rw [← h.start, h.returned.target, h.returned.children]
    exact sequence keys
  · rw [h.returned.children]
    exact keys_unique keys
  · intro child mem old hold equal
    apply fresh child mem
    rw [equal]
    exact (wf.2.2.2.1 _ (List.mem_of_mem_erase hold)).1

end DispatchProof
