import Proof.Dispatch.CutSource
import Proof.Dispatch.Wire
import Proof.Dispatch.Course

/-! Construct the immutable cut map before replay. As for identified
packets and chosen paths, an arbitrary suffix of the log cannot grant a
handler a false premise. Check the proposed cut against the start and
against the calls and emissions preceding the first header. -/

namespace DispatchProof

open DaysExecutor DispatchSpec

variable {S : StateFamily} {image : SimulationImage S} {course : Course}
  {source : Nat → Option CutSource} {p port i : Nat} {e b : Event} {parents emitted : List Event}

namespace CutMap

/-- Only switch ports on the rest of the chosen path can hold a header. -/
noncomputable def suffix (image : SimulationImage S) (course : Course) (p port : Nat) : List Nat :=
  open Classical in
    (course p).filter fun j => (course p).idxOf port < (course p).idxOf j ∧ HasRole image j .switch

theorem mem_suffix : i ∈ suffix image course p port ↔
    i ∈ course p ∧ (course p).idxOf port < (course p).idxOf i ∧ HasRole image i .switch := by
  simp [suffix]

def Upstream (image : SimulationImage S) (course : Course) (p port i : Nat) : Prop :=
  HasRole image i .switch → (course p).idxOf i < (course p).idxOf port

/-- Earlier emissions include the arrival itself and its sibling.
A wake transports no copy and can name the original after that cut. -/
def Earlier (image : SimulationImage S) (course : Course) (p : Nat) (e b : Event) : Prop :=
  b.payload = p → b.kind ≠ .retransmissionTimeout →
    Upstream image course p e.target b.key.originNode ∧
    (b.kind = .txReady ∨ b.key < e.key ∨
      (b.kind = .remoteArrival ∧ b.key = e.key ∧ b.target = e.target) ∨
      (b.kind = .txComplete ∧ b.key.timeNs = e.key.timeNs ∧ b.key.originNode = e.key.originNode))

structure Imported (image : SimulationImage S) (p : Nat) : Prop where
  data : (image.packetIdentity p).kind = .data
  present : p ∈ initialPayloadIds image
  events : ∀ b ∈ image.initialEvents, b.payload = p → b.kind ≠ .retransmissionTimeout →
    HasRole image b.key.originNode .switch ∧ (b.kind = .remoteArrival ∨ b.kind = .txComplete)
  slots : ∀ n ∈ image.nodes, ∀ s, stateAt? image n = some s → p ∈ s.wireCopies → n.kind = .switch

structure Site (image : SimulationImage S) (course : Course) (p : Nat)
    (e : Event) (parents emitted : List Event) : Prop where
  data : (image.packetIdentity p).kind = .data
  remote : e.kind = .remoteArrival
  payload : e.payload = p
  port : HasRole image e.target .switch
  phase : e.key.phase = eventPhase .remoteArrival
  sender : Upstream image course p e.target e.key.originNode
  distinct : (course p).Nodup
  placed : e.target ∈ course p
  initial : ∀ b ∈ image.initialEvents, Earlier image course p e b
  slots : ∀ n ∈ image.nodes, ∀ s, stateAt? image n = some s → p ∈ s.wireCopies →
    Upstream image course p e.target n.id
  before : ∀ a ∈ parents, a.key < e.key ∧ (a.kind = .remoteArrival → a.payload = p →
    (course p).idxOf a.target < (course p).idxOf e.target)
  children : ∀ b ∈ emitted, Earlier image course p e b

open Classical in
noncomputable def select (image : SimulationImage S) (course : Course) (p : Nat) :
    CutSource → Option PacketCut
  | .imported => if Imported image p then some .imported else none
  | .arrival e parents sent =>
    if Site image course p e parents sent then
      some (.arrival e.target e.key (suffix image course p e.target))
    else none

/-- Adding the map changes neither the nodes nor the original descriptors. -/
noncomputable def attach (image : SimulationImage S) (size : Nat) (course : Course)
    (source : Nat → Option CutSource) : SimulationImage S :=
  { image with
    trimming := if size = 0 then none else some ⟨size, fun p => (source p).bind (select image course p)⟩ }

end CutMap

structure CutMap (image : SimulationImage S) (course : Course) (source : Nat → Option CutSource) : Prop where
  positive : ∀ t, image.trimming = some t → 0 < t.sizeBytes
  fixed : ∀ t, image.trimming = some t → ∀ p, t.cut p = (source p).bind (CutMap.select image course p)

namespace CutMap

private theorem select_attach (size : Nat) (p : Nat) :
    select image course p = select (attach image size course source) course p := by
  funext src
  cases src with
  | imported =>
    have same : Imported image p ↔ Imported (attach image size course source) p :=
      ⟨fun a => ⟨a.data, a.present, a.events, a.slots⟩, fun a => ⟨a.data, a.present, a.events, a.slots⟩⟩
    rw [select, select]
    split <;> rename_i h
    · rw [ite_eq_left (same.mp h)]
    · rw [ite_eq_right (mt same.mpr h)]
  | arrival e parents sent =>
    have same : Site image course p e parents sent ↔ Site (attach image size course source) course p e parents sent := by
      constructor <;> intro a <;> exact ⟨a.data, a.remote, a.payload, a.port, a.phase, a.sender, a.distinct,
        a.placed, a.initial, a.slots, a.before, a.children⟩
    rw [select, select]
    split <;> rename_i h
    · rw [ite_eq_left (same.mp h)]; rfl
    · rw [ite_eq_right (mt same.mpr h)]

theorem attached (size : Nat) : CutMap (attach image size course source) course source := by
  by_cases zero : size = 0
  · constructor <;> simp [attach, zero]
  · constructor
    · intro t ht
      simp only [attach, ite_eq_right zero, Option.some.injEq] at ht
      subst t; exact Nat.pos_of_ne_zero zero
    · intro t ht p
      simp only [attach, ite_eq_right zero, Option.some.injEq] at ht
      subst t
      exact congrArg (source p).bind (select_attach size p)

theorem picked (map : CutMap image course source) (enabled : image.trimming ≠ none) (p : Nat) :
    image.cut p = (source p).bind (select image course p) := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp enabled
  simp only [SimulationImage.cut, ht, Option.bind_some, map.fixed t ht]

theorem imported (map : CutMap image course source) (enabled : image.trimming ≠ none)
    (found : source p = some .imported) (ok : Imported image p) : image.cut p = some .imported := by
  rw [map.picked enabled, found, Option.bind_some, select, ite_eq_left ok]

theorem local_cut (map : CutMap image course source) (enabled : image.trimming ≠ none)
    (found : source p = some (.arrival e parents emitted)) (ok : Site image course p e parents emitted) :
    image.cut p = some (.arrival e.target e.key (suffix image course p e.target)) := by
  rw [map.picked enabled, found, Option.bind_some, select, ite_eq_left ok]

theorem cases_cut (map : CutMap image course source) {cut : PacketCut} (chosen : image.cut p = some cut) :
    (cut = .imported ∧ source p = some .imported ∧ Imported image p) ∨
    ∃ e parents emitted, cut = .arrival e.target e.key (suffix image course p e.target) ∧
      source p = some (.arrival e parents emitted) ∧ Site image course p e parents emitted := by
  have enabled : image.trimming ≠ none := by intro no; simp [SimulationImage.cut, no] at chosen
  rw [map.picked enabled] at chosen
  obtain ⟨src, seen, yes⟩ := Option.bind_eq_some_iff.mp chosen
  cases src with
  | imported =>
    rw [select] at yes
    split at yes
    · exact .inl ⟨(Option.some.inj yes).symm, seen, by assumption⟩
    · contradiction
  | arrival e parents sent =>
    rw [select] at yes
    split at yes
    · exact .inr ⟨e, parents, sent, (Option.some.inj yes).symm, seen, by assumption⟩
    · contradiction

theorem data (map : CutMap image course source) (cut : image.cut p ≠ none) :
    (image.packetIdentity p).kind = .data := by
  obtain ⟨_, some⟩ := Option.ne_none_iff_exists'.mp cut
  rcases map.cases_cut some with ⟨_, _, ok⟩ | ⟨_, _, _, _, _, ok⟩ <;> exact ok.data

theorem Site.outside (site : Site image course p e parents emitted)
    (prior : Upstream image course p e.target i) : i ∉ e.target :: suffix image course p e.target := by
  intro mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact Nat.lt_irrefl _ (prior site.port)
  · obtain ⟨_, lt, sw⟩ := mem_suffix.mp tail
    exact Nat.lt_asymm lt (prior sw)

theorem Site.whole (site : Site image course p e parents emitted)
    (cut : image.cut p = some (.arrival e.target e.key (suffix image course p e.target)))
    (prior : Upstream image course p e.target i) : image.headerAt i p = false := by
  simpa [SimulationImage.headerAt, cut] using site.outside prior

theorem downstream (cut : image.cut p = some (.arrival e.target e.key (suffix image course p e.target)))
    (member : i ∈ course p) (switch : HasRole image i .switch)
    (le : (course p).idxOf e.target ≤ (course p).idxOf i) (atPort : e.target ∈ course p) :
    image.headerAt i p = true := by
  simp only [SimulationImage.headerAt, cut, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, mem_suffix]
  rcases le.eq_or_lt with eq | lt
  · exact .inl (Option.some.inj (by rw [← List.getElem?_idxOf member, ← List.getElem?_idxOf atPort, eq]))
  · exact .inr ⟨member, lt, switch⟩

theorem before (site : Site image course p e parents emitted)
    (cut : image.cut p = some (.arrival e.target e.key (suffix image course p e.target)))
    (earlier : Earlier image course p e b) (same : b.payload = p) (real : b.kind ≠ .retransmissionTimeout) :
    EventCopyValid image b ∧ image.headerAt b.key.originNode b.payload = false := by
  obtain ⟨prior, timing⟩ := earlier same real
  have plain := site.whole cut prior
  simp only [EventCopyValid, same, cut, plain, Bool.false_eq_true, ite_false, and_true]
  exact timing

/-- The selected image already meets the starting-copy rule, even
before replaying a call. Later proofs establish that actual shortenings
satisfy the checks, so none can be discarded by the selection. -/
theorem initial (map : CutMap image course source) : InitialCopiesValid image := by
  unfold InitialCopiesValid
  cases ht : image.trimming with
  | none => trivial
  | some t =>
    have eq (p : Nat) : t.cut p = image.cut p := by simp [SimulationImage.cut, ht]
    refine ⟨map.positive t ht, ?_, ?_, ?_⟩
    · intro p c chosen
      rw [eq] at chosen
      rcases map.cases_cut chosen with ⟨rfl, _, ok⟩ | ⟨e, parents, sent, rfl, _, ok⟩
      · exact ⟨ok.data, ok.present⟩
      · refine ⟨ok.data, ok.port, ok.phase, ok.outside ok.sender,
          List.nodup_cons.mpr ⟨?_, ok.distinct.filter _⟩, fun _ h => (mem_suffix.mp h).2.2⟩
        exact fun h => Nat.lt_irrefl _ (mem_suffix.mp h).2.1
    · intro b mem real
      rw [eq]
      cases chosen : image.cut b.payload with
      | none => simp [EventCopyValid, SimulationImage.headerAt, chosen]
      | some c =>
        rcases map.cases_cut chosen with ⟨rfl, _, ok⟩ | ⟨e, parents, sent, rfl, _, ok⟩
        · have event := ok.events b mem rfl real
          exact ⟨by rw [EventCopyValid, chosen]; exact .inr event.2.symm,
            by simp [SimulationImage.headerAt, chosen], fun _ => event⟩
        · obtain ⟨valid, whole⟩ := before ok chosen (ok.initial b mem) rfl real
          exact ⟨valid, by simp [whole], by simp⟩
    · intro n member s slot p holds
      rw [eq]
      cases chosen : image.cut p with
      | none => simp [SimulationImage.headerAt, chosen]
      | some c =>
        rcases map.cases_cut chosen with ⟨rfl, _, ok⟩ | ⟨e, parents, sent, rfl, _, ok⟩
        · exact ⟨by simp [SimulationImage.headerAt, chosen], fun _ => ok.slots n member s slot holds⟩
        · have whole := ok.whole chosen (ok.slots n member s slot holds)
          simp [whole]

end CutMap
end DispatchProof
