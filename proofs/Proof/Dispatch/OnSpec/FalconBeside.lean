import Proof.Dispatch.OnSpec.AttemptStages

/-! # Falcon endpoints beside the other protocols

An ordinary operation can release a Falcon sender at a stage, but can
neither write an endpoint nor put a new Falcon packet into this queue.
Keep the source of TCP timer IDs for the mixed host at the same time. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Attempts (Origin Writes)
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}


def Preserved (q q' : List Seen) : Prop :=
  ∀ t d, some (t, d) ∈ q' → falconPacket d.kind = true → some (t, d) ∈ q

theorem Preserved.refl (q : List Seen) : Preserved q q := fun _ _ mem _ => mem

theorem Preserved.trans (first : Preserved q q') (next : Preserved q' q'') : Preserved q q'' :=
  fun t d mem fal => first t d (next t d mem fal) fal

theorem Preserved.line {l : List Nat × List Seen} (plain : ∀ d ∈ ps, falconPacket d.kind = false) :
    Preserved l.2 (HostArm.line now l ps).2 := by
  induction ps generalizing l with
  | nil => exact .refl _
  | cons p ps ih =>
    intro t d mem fal
    have in' := ih (l := enter now l p) (fun d h => plain d (.tail _ h)) t d mem fal
    rcases List.eq_or_mem_of_mem_insertIdx in' with eq | old
    · cases eq; cases (plain p (.head _)).symm.trans fal
    · exact old

theorem Preserved.insert {t : Option Nat} (plain : falconPacket d.kind = false) :
    Preserved q (q.insertIdx i (some (t, d))) := by
  intro _ p mem fal
  rcases List.eq_or_mem_of_mem_insertIdx mem with eq | old
  · cases eq; cases plain.symm.trans fal
  · exact old

/-- At its own position the only change is the first tick of a sleeping sender. -/
def Beside (now : U64) (gs hs : List image.FlowGeneratorState) (stages stages' : Records) : Prop :=
  ∀ (i : Nat) g h, hs[i]? = some g → g.kind = .Falcon h →
    (gs[i]? = some g ∧ (OnSpec.Dormant stages i ↔ OnSpec.Dormant stages' i)) ∨
    ∃ g₀ h₀, gs[i]? = some g₀ ∧ g₀.kind = .Falcon h₀ ∧ OnSpec.Dormant stages i ∧
      ¬OnSpec.Dormant stages' i ∧ g = startingFalcon g₀ h₀ now

theorem Beside.same : Beside now gs gs stages stages :=
  fun _ _ _ at' _ => .inl ⟨at', Iff.rfl⟩

theorem Beside.set (other : ∀ h, g'.kind ≠ .Falcon h) : Beside now gs (gs.set i g') stages stages := by
  intro j g h at' kind
  by_cases eq : i = j
  · subst j
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp at').1)] at at'
    cases at'; exact absurd kind (other _)
  rw [List.getElem?_set_ne eq] at at'
  exact .inl ⟨at', Iff.rfl⟩

theorem Beside.trans (first : Beside now gs hs stages stages') (next : Beside now hs js stages' stages'') :
    Beside now gs js stages stages'' := by
  intro i g h at' kind
  rcases next i g h at' kind with ⟨mid, same⟩ | ⟨k, l, mid, tag, asleep, awake, started⟩
  · rcases first i g h mid kind with ⟨was, before⟩ | ⟨k, l, was, tag, asleep, awake, started⟩
    · exact .inl ⟨was, before.trans same⟩
    · exact .inr ⟨_, _, was, tag, asleep, fun d => awake (same.mpr d), started⟩
  · rcases first i k l mid tag with ⟨was, before⟩ | ⟨_, _, _, _, _, no, _⟩
    · exact .inr ⟨_, _, was, tag, before.mpr asleep, awake, started⟩
    · exact absurd asleep no

variable {node : event.NodeId} {sel : Option roce_selective.HostSelectiveRoceState}
  {u v : Tables} {ms : List Begun} {stage : image.CollectiveStage} {m : Begun} {port : TcpBurst.Port}

theorem beside_launch (first : StageSpec.First (Eligible u) (some i)) (at' : u.senders[i]? = some g)
    (row : u.stages[i]? = some (some stage))
    (launch : Launches net node now sel g stage u.next u.port m port) :
    Beside now u.senders (u.senders.set i m.sender) u.stages (u.stages.set i (some (started stage))) ∧
      Preserved u.port.queue.2 port.queue.2 := by
  constructor
  · intro j o h written kind
    by_cases eq : i = j
    · subst j
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at written
      cases written
      obtain ⟨_, _, _, prev, _, off, _⟩ := first.1
      cases prev.symm.trans row
      have awake : ¬OnSpec.Dormant (u.stages.set i (some (started stage))) i := by
        rintro ⟨_, slot, sleeping⟩
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp row).1] at slot
        cases slot; cases sleeping
      cases launch with
      | falcon tag => exact .inr ⟨_, _, at', tag, ⟨_, row, off⟩, awake, rfl⟩
      | timer is =>
        change g.kind = .Falcon h at kind
        rw [kind] at is; simp [StageProof.classify] at is
      | pair _ stands =>
        rcases stands.pair with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> cases kind.symm.trans k
      | window => cases kind
      | sack _ _ _ began => cases kind.symm.trans began.kind'
      | paced _ kind' => cases kind.symm.trans kind'
    · rw [List.getElem?_set_ne eq] at written
      exact .inl ⟨written, by unfold OnSpec.Dormant; rw [List.getElem?_set_ne eq]⟩
  · cases launch with
    | pair | timer | falcon => exact .refl _
    | window _ _ batch _ queue =>
      rw [queue]
      refine .line fun d mem => ?_
      obtain ⟨_, _, kind⟩ := TcpTimeout.planned_data batch d mem
      rw [kind]; rfl
    | paced _ _ _ _ _ steps _ queue =>
      rw [queue]
      refine .line fun d mem => ?_
      obtain ⟨_, _, _, _, _, _, ⟨_, kind, _⟩⟩ := (BbrCall.start_tables rfl steps).2.2.2.2 d mem
      rw [kind]; rfl
    | sack _ _ _ began queue =>
      rw [queue]
      refine .line fun d mem => ?_
      obtain ⟨_, ⟨_, kind⟩, _⟩ := began.each mem
      rw [kind]; rfl

theorem beside_launches (steps : Launched net node now sel u ms v) :
    Beside now u.senders v.senders u.stages v.stages ∧ Preserved u.port.queue.2 v.port.queue.2 := by
  induction steps with
  | done => exact ⟨.same, .refl _⟩
  | more first at' stage launch _ _ ih =>
    obtain ⟨one, queue⟩ := beside_launch first at' stage launch
    exact ⟨one.trans ih.1, queue.trans ih.2⟩

theorem beside_feeds {side flow step} (starts : Feeds net node now sel side flow step u ms v) :
    Beside now u.senders v.senders u.stages v.stages ∧ Preserved u.port.queue.2 v.port.queue.2 := by
  obtain ⟨st, count, cases'⟩ := starts
  have same : Beside now u.senders u.senders u.stages st := by
    intro i g h at' kind
    refine .inl ⟨at', ?_⟩
    constructor
    · rintro ⟨s, was, off⟩
      obtain ⟨s', there, same, _⟩ := count.counts _ s was
      exact ⟨s', there, same.trans off⟩
    · rintro ⟨_, present, off⟩
      obtain ⟨s, was, _⟩ := planned_back count.planned present
      obtain ⟨_, there, same, _⟩ := count.counts _ s was
      cases present.symm.trans there
      exact ⟨s, was, same.symm.trans off⟩
  rcases cases' with ⟨_, rfl, rfl⟩ | runs
  · exact ⟨same, .refl _⟩
  · have move := beside_launches runs
    exact ⟨same.trans move.1, move.2⟩

/-- Effects shared by all calls of the other protocols. -/
structure Apart (now : U64) (s s' : image.HostState) (q q' : List Seen) : Prop where
  ends : endsOf s'.swift_receivers = endsOf s.swift_receivers
  beside : Beside now s.generators.val s'.generators.val s.stages.val s'.stages.val
  timers : Origin s.generators.val s'.generators.val q'
  queue : Preserved q q'

theorem Apart.same (generators : s'.generators = s.generators) (stages : s'.stages = s.stages)
    (ends : endsOf s'.swift_receivers = endsOf s.swift_receivers) (queue : Preserved q q') : Apart now s s' q q' := by
  refine ⟨ends, ?_, ?_, queue⟩
  · rw [generators, stages]; exact .same
  · rw [generators]; exact .same _ _

theorem Apart.set (at' : s.generators.val[i]? = some g) (other : ∀ h, g'.kind ≠ .Falcon h)
    (writes : Writes g g' q') (generators : s'.generators.val = s.generators.val.set i g')
    (stages : s'.stages = s.stages) (ends : endsOf s'.swift_receivers = endsOf s.swift_receivers)
    (queue : Preserved q q') : Apart now s s' q q' := by
  refine ⟨ends, ?_, ?_, queue⟩
  · rw [generators, stages]; exact .set other
  · rw [generators]; exact .set at' writes

abbrev Ordinary (input : RoleState Rows .host) (a : Raw) (plan : Plan HostArm.Kept) : Prop :=
  Apart a.key.time_ns input.privateState.rest.state plan.rest.state input.privateState.waiting plan.waiting ∧
    plan.rest.bitmaps = input.privateState.rest.bitmaps

theorem Apart.fed {side flow step} {i : stage_index.HostStageSlot} {c : Board}
    (was : Ordinary input a plan)
    (starts : Feeds net a.target a.key.time_ns sel side flow step (tablesOf (boardAfter input plan i)) ms (tablesOf c)) :
    Ordinary input a (withStarts plan i c ms) :=
  ⟨⟨was.1.ends, was.1.beside.trans (beside_feeds starts).1, Attempts.starts was.1.timers starts,
    was.1.queue.trans (beside_feeds starts).2⟩, was.2⟩

end DispatchProof.OnSpec.Falcon
