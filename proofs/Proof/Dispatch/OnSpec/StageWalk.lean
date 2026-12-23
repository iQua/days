import Proof.Dispatch.OnSpec.StageRows
import Proof.Dispatch.OnSpec.HostLink
import Proof.Hpcc.SenderRestart

/-! # The senders of a host with stages, in one step

A queue pair whose stage has not started must not have sent anything when it starts, or the start is not the one of the
specification. `SendSide` says what holds of the senders and the link of a host in each state of a run: each Go-back-N pair, each HPCC pair and each
DCQCN source is in a good state, a pair whose stage has not started is asleep, and no such pair waits for the link. `SendSide.replies`,
`SendSide.paces` and the like prove that each call of a host keeps it, if no feedback packet reaches a pair that sleeps. That last premise
is proved for each run in `StageWaits`. The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The stage at the position `i` has not started. -/
def Dormant (stages : Records) (i : Nat) : Prop := ∃ s, stages[i]? = some (some s) ∧ s.activated = false

/-- The sender is a queue pair of RoCE or of HPCC. A stage can start both. -/
def QueuePair (g : image.FlowGeneratorState) : Prop := (∃ r, g.kind = .Roce r) ∨ ∃ q, g.kind = .Hpcc q

/-- **The sender at the position `i` is a queue pair whose stage has not started**, with or without a selective record. `s₀` is its host
    in the image, which has the kind of each sender. -/
def Sleeps (s₀ : image.HostState) (stages : Records) (i : Nat) : Prop :=
  Dormant stages i ∧ ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ QueuePair g₀

/-- **The pair has done nothing**: its pacer and its window are off, and no byte is in flight. -/
structure Asleep (g : image.FlowGeneratorState) (r : image.RoceGenerator) : Prop where
  parked : r.window_parked = false
  armed : r.pacer_armed = false
  sent : g.bytes_emitted.val ≤ r.snd_una.val

/-- **The HPCC pair has done nothing**: nothing is scheduled (`HpccSpec.Pacer.idle`), no byte is in flight, and there is data to send. -/
structure Unstarted (g : image.FlowGeneratorState) (q : hpcc.HpccGenerator) : Prop where
  pacer : ∀ history, (HpccProof.senderOf g q history).pacer = .idle
  sent : g.bytes_emitted.val ≤ q.snd_una.val
  more : q.snd_una.val < q.pacer.total_bytes.val

theorem Unstarted.flags {g : image.FlowGeneratorState} {q : hpcc.HpccGenerator} (still : Unstarted g q) :
    q.pacer_armed = false ∧ q.window_parked = false ∧ g.next_emission.status ≠ .Stopped := by
  have idle : HpccProof.pacerOf g.next_emission.status g.next_emission.departure_time_ns q = .idle := still.pacer []
  unfold HpccProof.pacerOf at idle
  cases armed : q.pacer_armed <;> cases parked : q.window_parked <;> rw [armed, parked] at idle <;> simp at idle ⊢
  intro stopped
  rw [stopped] at idle
  cases idle

/-- **The queue pair has done nothing yet.** -/
def Unsent (g : image.FlowGeneratorState) : Prop := (∃ r, g.kind = .Roce r ∧ Asleep g r) ∨ ∃ q, g.kind = .Hpcc q ∧ Unstarted g q

theorem Unsent.pair {g : image.FlowGeneratorState} (still : Unsent g) : QueuePair g :=
  still.imp (fun ⟨r, kind, _⟩ => ⟨r, kind⟩) fun ⟨q, kind, _⟩ => ⟨q, kind⟩

theorem Unsent.roce {g : image.FlowGeneratorState} (still : Unsent g) {r : image.RoceGenerator} (kind : g.kind = .Roce r) : Asleep g r := by
  rcases still with ⟨_, is, asleep⟩ | ⟨_, is, _⟩ <;> cases kind.symm.trans is
  exact asleep

theorem Unsent.hpcc {g : image.FlowGeneratorState} (still : Unsent g) {q : hpcc.HpccGenerator} (kind : g.kind = .Hpcc q) : Unstarted g q := by
  rcases still with ⟨_, is, _⟩ | ⟨_, is, asleep⟩ <;> cases kind.symm.trans is
  exact asleep

/-- **The senders and the link of a host with stages.** -/
structure SendSide (net : image.SimulationImage) (s₀ : image.HostState) (gens : List image.FlowGeneratorState) (stages : Records)
    (link : Option image.HostPfcState) : Prop where
  sound : List.Forall₂ (Sound net s₀) s₀.generators.val gens
  asleep : ∀ (i : Nat) g, Sleeps s₀ stages i → gens[i]? = some g → Unsent g
  order : ∀ l, link = some l → Ordered8 l.pause_parked
  parks : ∀ (i : Nat) l, Sleeps s₀ stages i → link = some l → ∀ w ∈ l.pause_parked.val, i ∉ members w

variable {net : image.SimulationImage} {s₀ : image.HostState} {gens gens' : List image.FlowGeneratorState} {stages stages' : Records}
  {link link' : Option image.HostPfcState}

namespace SendSide

/-- What `Sound` says of the sender at one place. -/
theorem at_place (old : SendSide net s₀ gens stages link) {i : Nat} {g₀ g : image.FlowGeneratorState} (at₀ : s₀.generators.val[i]? = some g₀)
    (at' : gens[i]? = some g) : Sound net s₀ g₀ g := by
  have two := (List.forall₂_iff_get.mp old.sound).2 i (List.getElem?_eq_some_iff.mp at₀).1 (List.getElem?_eq_some_iff.mp at').1
  simpa only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at₀).2, (List.getElem?_eq_some_iff.mp at').2] using two

/-- **A step of the sender at one position**, which does not sleep. -/
theorem one (old : SendSide net s₀ gens stages link) {position : Usize} {g g' : image.FlowGeneratorState}
    (at' : gens[position.val]? = some g) (sound : ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') (awake : ¬Sleeps s₀ stages position.val)
    (touch : Touches link link' position fun _ _ _ _ => True) : SendSide net s₀ (gens.set position.val g') stages link' := by
  refine ⟨?_, fun i h sleeps there => ?_, fun l' is => ?_, fun i l' sleeps is w' mem inside => ?_⟩
  · have size := old.sound.length_eq
    refine List.forall₂_iff_get.mpr ⟨by simpa using size, fun i one two => ?_⟩
    have two' : i < gens.length := by simpa using two
    have before := (List.forall₂_iff_get.mp old.sound).2 i one two'
    simp only [List.get_eq_getElem] at before ⊢
    by_cases here : position.val = i
    · subst here
      rw [List.getElem_set_self]
      refine sound _ ?_
      rwa [(List.getElem?_eq_some_iff.mp at').2] at before
    · rw [List.getElem_set_ne here]; exact before
  · have away : position.val ≠ i := fun eq => awake (eq ▸ sleeps)
    rw [List.getElem?_set_ne away] at there
    exact old.asleep i h sleeps there
  · obtain ⟨l, was, _, _, _, edit, _⟩ := touch l' is
    exact (edit (old.order l was)).1
  · obtain ⟨l, was, _, cls, now, edit, _⟩ := touch l' is
    obtain ⟨c, at2⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨w, there, rel⟩ := (edit (old.order l was)).2 c w' at2
    have := (rel i).mp inside
    rw [ite_eq_right (fun h : c = cls.val ∧ i = position.val => awake (h.2 ▸ sleeps))] at this
    exact old.parks i l sleeps was w (List.mem_of_getElem? there) this

/-- A step that changes no sender, and adds no pair to a set of the link. -/
theorem linked (old : SendSide net s₀ gens stages link) (sets : ∀ l', link' = some l' → ∃ l, link = some l ∧
    (Ordered8 l.pause_parked → Ordered8 l'.pause_parked) ∧ ∀ w' ∈ l'.pause_parked.val, ∀ i ∈ members w', ∃ w ∈ l.pause_parked.val, i ∈ members w) :
    SendSide net s₀ gens stages link' := by
  refine ⟨old.sound, old.asleep, fun l' is => ?_, fun i l' sleeps is w' mem inside => ?_⟩
  · obtain ⟨l, was, order, _⟩ := sets l' is; exact order (old.order l was)
  · obtain ⟨l, was, _, all⟩ := sets l' is
    obtain ⟨w, there, held⟩ := all w' mem i inside
    exact old.parks i l sleeps was w there held

/-- Fewer pairs sleep. -/
theorem fewer (old : SendSide net s₀ gens stages link) (less : ∀ i, Dormant stages' i → Dormant stages i) : SendSide net s₀ gens stages' link :=
  ⟨old.sound, fun i g sleeps => old.asleep i g ⟨less i sleeps.1, sleeps.2⟩, old.order, fun i l sleeps => old.parks i l ⟨less i sleeps.1, sleeps.2⟩⟩

end SendSide

/-! ## The listed calls -/

/-- The host `k` without its stages. The listed calls that move a pair do not read them. -/
def flattened (k : HostArm.Kept) : HostArm.Kept := { k with state := { k.state with stages := alloc.vec.Vec.new _ } }

theorem flattened_alone (k : HostArm.Kept) : ¬Staged (flattened k).state.stages.val := by
  rintro ⟨_, mem⟩; simp [flattened] at mem

/-- **Each listed call that is no start keeps a sender in a good state.** -/
theorem Moved.sounds {HPCC : Bool} {k : HostArm.Kept} {a : Raw} {g g' g₀ : image.FlowGeneratorState}
    (move : Moved HPCC (flattened k) a g g') (own : k.net = net) (counted : ∀ g ∈ k.state.generators.val, Counted k.state.roce_selective g)
    (plain : ∀ flow, Bare s₀.roce_selective flow → Bare k.state.roce_selective flow) (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (sound : Sound net s₀ g₀ g) : Sound net s₀ g₀ g' := by
  refine ⟨fun r₀ kind₀ cumulative => ?_, fun d₀ kind₀ => ?_, fun q₀ kind₀ => ?_⟩
  · obtain ⟨r1, kind, flow, good⟩ := sound.pair r₀ kind₀ cumulative
    obtain ⟨r2, kind', flow', good'⟩ := good.moved move (flattened_alone k) counted (plain _ (flow ▸ cumulative)) kind
    exact ⟨r2, kind', flow'.trans flow, good'⟩
  · obtain ⟨d1, kind, fed⟩ := sound.source d₀ kind₀
    subst own
    exact Fed.moved (k := flattened k) move (flattened_alone k) time kind fed
  · obtain ⟨_, kind, holds⟩ := sound.window q₀ kind₀
    exact holds.moved move (flattened_alone k) kind

/-- A sender with a constant rate that keeps its fixed part is in a good state, because `Sound` says nothing of it. -/
theorem Sound.constant {g₀ g g' : image.FlowGeneratorState} (sound : Sound net s₀ g₀ g) (constant : ∃ c, g.kind = .Constant c) : Sound net s₀ g₀ g' := by
  obtain ⟨c, is⟩ := constant
  refine ⟨fun r₀ kind₀ bare => ?_, fun d₀ kind₀ => ?_, fun q₀ kind₀ => ?_⟩
  · obtain ⟨_, kind, _⟩ := sound.pair r₀ kind₀ bare; cases is.symm.trans kind
  · obtain ⟨_, kind, _⟩ := sound.source d₀ kind₀; cases is.symm.trans kind
  · obtain ⟨_, kind, _⟩ := sound.window q₀ kind₀; cases is.symm.trans kind

/-! ## The starts -/

/-- A pair that sleeps is in a good state after its start. -/
theorem Good.anchored {g : image.FlowGeneratorState} {r : image.RoceGenerator} (good : Good g r) (still : Asleep g r) (now : U64) :
    Good (StageProof.anchored g r now) (StageProof.armed r now) :=
  ⟨⟨good.ready.valid, good.ready.alpha, good.ready.dormant, good.ready.fixed⟩,
    ⟨good.sequence.mtu, good.sequence.una, good.sequence.high, good.sequence.total, good.sequence.count⟩,
    fun on => absurd (still.parked.symm.trans on) (by simp), good.period⟩

/-- **One start of the specification** leaves its sender in a good state. -/
theorem Launches.sounds {node : event.NodeId} {now next : U64} {sel : Option roce_selective.HostSelectiveRoceState} {g g₀ : image.FlowGeneratorState}
    {s : image.CollectiveStage} {port port' : TcpBurst.Port} {m : Begun} (launch : Launches net node now sel g s next port m port')
    (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow) (sound : Sound net s₀ g₀ g)
    (still : QueuePair g₀ → Unsent g) : Sound net s₀ g₀ m.sender := by
  cases launch with
  | timer is =>
    refine sound.constant ?_
    cases kind : g.kind with
    | Constant c => exact ⟨c, rfl⟩
    | _ => rw [kind] at is; simp [StageProof.classify] at is
  | pair kind =>
    refine ⟨fun r₀ kind₀ bare => ?_, fun d₀ kind₀ => ?_, fun q₀ kind₀ => ?_⟩
    · obtain ⟨r', is', flow, good⟩ := sound.pair r₀ kind₀ bare
      cases kind.symm.trans is'
      exact ⟨_, rfl, flow, good.anchored ((still (.inl ⟨r₀, kind₀⟩)).roce kind) _⟩
    · obtain ⟨_, is, _⟩ := sound.source d₀ kind₀; cases kind.symm.trans is
    · obtain ⟨_, is, _⟩ := sound.window q₀ kind₀; cases kind.symm.trans is
  | selective kind own =>
    refine ⟨fun r₀ kind₀ bare => ?_, fun d₀ kind₀ => ?_, fun q₀ kind₀ => ?_⟩
    · obtain ⟨_, _, flow, _⟩ := sound.pair r₀ kind₀ bare
      obtain ⟨back, borrow⟩ := plain _ (flow ▸ bare)
      cases found_same own borrow
    · obtain ⟨_, is, _⟩ := sound.source d₀ kind₀; cases kind.symm.trans is
    · obtain ⟨_, is, _⟩ := sound.window q₀ kind₀; cases kind.symm.trans is
  | hpcc kind arms ready waits =>
    refine ⟨fun r₀ kind₀ bare => ?_, fun d₀ kind₀ => ?_, fun q₀ kind₀ => ?_⟩
    · obtain ⟨_, is, _⟩ := sound.pair r₀ kind₀ bare; cases kind.symm.trans is
    · obtain ⟨_, is, _⟩ := sound.source d₀ kind₀; cases kind.symm.trans is
    · obtain ⟨_, is, holds⟩ := sound.window q₀ kind₀
      cases kind.symm.trans is
      subst arms
      have asleep := (still (.inr ⟨q₀, kind₀⟩)).hpcc kind
      exact ⟨_, rfl, (holds.launch (node := node) kind asleep.pacer asleep.more ready waits).1⟩
  | window kind =>
    refine ⟨fun r₀ kind₀ bare => ?_, fun d₀ kind₀ => ?_, fun q₀ kind₀ => ?_⟩
    · obtain ⟨_, is, _⟩ := sound.pair r₀ kind₀ bare; cases kind.symm.trans is
    · obtain ⟨_, is, _⟩ := sound.source d₀ kind₀; cases kind.symm.trans is
    · obtain ⟨_, is, _⟩ := sound.window q₀ kind₀; cases kind.symm.trans is

theorem Dormant.set {i p : Nat} {s : image.CollectiveStage} (dormant : Dormant (stages.set p (some (HostArm.started s))) i) : p ≠ i ∧ Dormant stages i := by
  obtain ⟨t, at', off⟩ := dormant
  by_cases eq : p = i
  · subst eq
    by_cases inside : p < stages.length
    · rw [List.getElem?_set_self inside] at at'
      cases at'; cases off
    · rw [List.getElem?_eq_none (by simpa using inside)] at at'; cases at'
  · rw [List.getElem?_set_ne eq] at at'
    exact ⟨eq, t, at', off⟩

/-- The first eligible stage has not started. -/
theorem _root_.StageSpec.First.off {t : Tables} {p : Nat} {s : image.CollectiveStage} (first : StageSpec.First (Eligible t) (some p))
    (stage : t.stages[p]? = some (some s)) : s.activated = false := by
  obtain ⟨_, _, _, there, _, off, _⟩ := first.1
  cases stage.symm.trans there; exact off

/-- **One start.** A pair that starts slept until then. -/
theorem SendSide.launch {node : event.NodeId} {now next : U64} {sel : Option roce_selective.HostSelectiveRoceState} {senders : List image.FlowGeneratorState}
    {p : Nat} {g : image.FlowGeneratorState} {s : image.CollectiveStage} {port port' : TcpBurst.Port} {m : Begun}
    (launch : Launches net node now sel g s next port m port') (sender : senders[p]? = some g) (stage : stages[p]? = some (some s))
    (off : s.activated = false) (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow) (old : SendSide net s₀ senders stages link)
    (within : Within stages) :
    SendSide net s₀ (senders.set p m.sender) (stages.set p (some (HostArm.started s))) link ∧ Within (stages.set p (some (HostArm.started s))) := by
  refine ⟨⟨?_, fun i h sleeps there => ?_, old.order, fun i l sleeps => old.parks i l ⟨sleeps.1.set.2, sleeps.2⟩⟩, fun q r at' => ?_⟩
  · have size := old.sound.length_eq
    refine List.forall₂_iff_get.mpr ⟨by simpa using size, fun i one two => ?_⟩
    have two' : i < senders.length := by simpa using two
    have before := (List.forall₂_iff_get.mp old.sound).2 i one two'
    simp only [List.get_eq_getElem] at before ⊢
    by_cases here : p = i
    · subst here
      rw [List.getElem_set_self]
      rw [(List.getElem?_eq_some_iff.mp sender).2] at before
      exact launch.sounds plain before fun pair => old.asleep p g ⟨⟨s, stage, off⟩, _, List.getElem?_eq_getElem one, pair⟩ sender
    · rw [List.getElem_set_ne here]; exact before
  · obtain ⟨away, d⟩ := sleeps.1.set
    rw [List.getElem?_set_ne away] at there
    exact old.asleep i h ⟨d, sleeps.2⟩ there
  · by_cases eq : p = q
    · subst eq
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp stage).1] at at'
      cases at'; exact within p s stage
    · rw [List.getElem?_set_ne eq] at at'; exact within q r at'

/-- **All starts of one event.** -/
theorem SendSide.launched {node : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState} {t t' : Tables} {ms : List Begun}
    (all : Launched net node now sel t ms t') (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow)
    (old : SendSide net s₀ t.senders t.stages link) (within : Within t.stages) :
    SendSide net s₀ t'.senders t'.stages link ∧ Within t'.stages ∧ ∀ i, Dormant t'.stages i → Dormant t.stages i := by
  induction all with
  | done => exact ⟨old, within, fun _ => id⟩
  | @more t t' m ms p g s port first sender stage launch rest ih =>
    obtain ⟨mid, counts⟩ := SendSide.launch launch sender stage (first.off stage) plain old within
    obtain ⟨sides, within', less⟩ := ih mid counts
    exact ⟨sides, within', fun i d => (less i d).set.2⟩

/-- A record that sleeps after a count slept before. -/
theorem CountedAt.dormant {joins side count flow step} {l l' : Records} (one : CountedAt joins side count flow step l l') {i : Nat}
    (dormant : Dormant l' i) : Dormant l i := by
  obtain ⟨s', at', off⟩ := dormant
  obtain ⟨s, was, _⟩ := planned_back one.planned at'
  obtain ⟨s2, there, live, _⟩ := one.counts i s was
  cases at'.symm.trans there
  exact ⟨s, was, live.symm.trans off⟩

/-- **The counts and the starts of one event.** -/
theorem SendSide.feeds {node : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState} {side flow step} {t t' : Tables}
    {ms : List Begun} (all : Feeds net node now sel side flow step t ms t') (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow)
    (old : SendSide net s₀ t.senders t.stages link) (within : Within t.stages) :
    SendSide net s₀ t'.senders t'.stages link ∧ Within t'.stages ∧ ∀ i, Dormant t'.stages i → Dormant t.stages i := by
  obtain ⟨stages, counts, starts⟩ := all
  have mid := old.fewer (stages' := stages) fun _ => counts.dormant
  rcases starts with ⟨_, _, rfl⟩ | starts
  · exact ⟨mid, counts.within within, fun _ => counts.dormant⟩
  · obtain ⟨sides, within', less⟩ := SendSide.launched starts plain (by exact mid) (counts.within within)
    exact ⟨sides, within', fun i d => counts.dormant (less i d)⟩

end DispatchProof.OnSpec
