import Proof.Dispatch.AdaptivePrepare
import Proof.Dispatch.SwitchMetered
import Proof.Dispatch.PathVia

/-! # The ingress is already fixed when a switch changes the suffix

The egress can still differ from the one on the path of the completed
run. On a simple path, both the search by egress and the fallback walk
find the link immediately before the switch. -/

namespace DispatchProof.Trip

open Aeneas Aeneas.Std Result RustTime SprayProof Route
open SwitchReady SwitchArrive HostArm

variable {net : Network} {x : Path} {node last : event.NodeId}

private def originOf (net : Network) (id : event.LinkId) : Nat :=
  (sourceOf net.links.deref id).val

private theorem led_miss (different : last ≠ node) :
    ∀ {xs : List event.LinkId},
      (∀ id ∈ xs, (linkOf net id).map (·.source) = some (sourceOf net.links.deref id)) →
      node.val ∉ xs.tail.map (originOf net) → ledOver net last node xs = none
  | [], _, _ => rfl
  | [_], _, _ => by simp [ledOver, different]
  | a :: b :: xs, known, miss => by
    have ne : sourceOf net.links.deref b ≠ node := fun eq =>
      miss (by simp [originOf, eq])
    rw [ledOver, known b (by simp), ite_eq_right (by simpa using ne)]
    exact led_miss different (fun id mem => known id (List.mem_cons_of_mem _ mem))
      (fun mem => miss (List.mem_cons_of_mem _ mem))

private theorem led_index (different : last ≠ node) :
    ∀ {xs : List event.LinkId},
      (∀ id ∈ xs, (linkOf net id).map (·.source) = some (sourceOf net.links.deref id)) →
      (xs.map (originOf net)).Nodup →
      let ns := xs.map (originOf net)
      let i := ns.idxOf node.val
      ledOver net last node xs = if i = 0 ∨ ns[i]? = none then none else xs[i-1]?
  | [], _, _ => by simp [ledOver]
  | [a], _, _ => by
    by_cases first : originOf net a = node.val
    · simp [ledOver, different, first]
    · simp [ledOver, different, List.idxOf_cons_ne _ first]
  | a :: b :: xs, known, distinct => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    by_cases first : originOf net a = node.val
    · rw [led_miss different known (by rw [← first]; exact distinct.1)]
      simp [first]
    by_cases second : originOf net b = node.val
    · have same : sourceOf net.links.deref b = node := UScalar.eq_of_val_eq second
      simp only [ledOver, known b (by simp), same, ↓reduceIte, List.map_cons, List.idxOf_cons_ne _ first,
        second, List.idxOf_cons_self]
      rfl
    have ne : sourceOf net.links.deref b ≠ node := fun eq => second (congrArg UScalar.val eq)
    rw [ledOver, known b (by simp), ite_eq_right (by simpa using ne),
      led_index different (fun id mem => known id (List.mem_cons_of_mem _ mem))
        (by simpa only [List.map_cons, List.nodup_cons] using distinct.2)]
    simp only [List.map_cons, List.idxOf_cons_ne _ first, List.idxOf_cons_ne _ second,
      Nat.add_one_ne_zero, false_or, List.getElem?_cons_succ, Nat.succ_sub_one]

theorem Simple.entered (simple : Simple net x) {f : image.FlowDescriptor}
    {kind : image.PacketKind} {link : event.LinkId} {l : image.LinkDescriptor}
    (found : linkOf net link = some l) (home : l.source = node)
    (different : (if forward kind then f.target else f.source) ≠ node) :
    let ns := sources net x
    let i := ns.idxOf node.val
    enteredOver net (some x) node (some link) f kind =
      if i = 0 ∨ ns[i]? = none then none else (decodedLinks x)[i-1]? := by
  let xs := decodedLinks x
  let terminal := if forward kind then f.target else f.source
  change (if xs.idxOf link = 0 ∨ xs.idxOf link = xs.length then ledOver net terminal node xs
    else xs[xs.idxOf link - 1]?) = _
  split
  · exact led_index different (fun _ => simple.link) simple.distinct
  · rename_i pos
    have lt : xs.idxOf link < xs.length := Nat.lt_of_le_of_ne List.idxOf_le_length (fun e => pos (.inr e))
    have at' : xs[xs.idxOf link]? = some l.id := by
      rw [(Wiring.link_known found).2, List.getElem?_eq_getElem lt, List.getElem_idxOf]
    have here := simple.index found at'
    rw [home] at here
    simp only [index_at simple.distinct here, here, reduceCtorEq, or_false,
      ite_eq_right (show xs.idxOf link ≠ 0 from fun e => pos (.inl e))]
    rfl

theorem entered_same {u v : Option Path} {f : image.FlowDescriptor} {kind : image.PacketKind}
    {link : event.LinkId} {l : image.LinkDescriptor}
    (agree : Matches (Shares net) (.incoming node.val) u v)
    (found : linkOf net link = some l) (home : l.source = node)
    (different : (if forward kind then f.target else f.source) ≠ node) :
    enteredOver net u node (some link) f kind = enteredOver net v node (some link) f kind := by
  rcases agree with rfl | ⟨_, x, y, rfl, rfl, common⟩
  · rfl
  let i := (sources net x).idxOf node.val
  have same : i = (sources net y).idxOf node.val := common.length
  have next : ((sources net x).take (i+1))[i]? = ((sources net y).take (i+1))[i]? :=
    congrArg (·[i]?) common.same.targets
  rw [List.getElem?_take_of_lt (Nat.lt_succ_self i), List.getElem?_take_of_lt (Nat.lt_succ_self i)] at next
  rw [common.left.entered found home different, common.right.entered found home different]
  change (if i = 0 ∨ (sources net x)[i]? = none then none else (decodedLinks x)[i-1]?) = _
  simp only [← same, next]
  split
  · rfl
  · rename_i pos
    have lt : i - 1 < i := by omega
    have eq : ((decodedLinks x).take i)[i-1]? = ((decodedLinks y).take i)[i-1]? :=
      congrArg (·[i-1]?) common.same.links
    rw [List.getElem?_take_of_lt lt, List.getElem?_take_of_lt lt] at eq
    exact eq

end DispatchProof.Trip

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (decodes pathsOf)
open scoped HostArm

/-- A live packet already has a decoded path before the choice. The
    earlier commitment, applied on either side, fixes the same monitor. -/
theorem adaptive_ingress {image : SimulationImage (family (Role H))} {course : Course}
    {fits : SwitchArm.Facts → Prop} {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {x w : Rust} {a : Raw} {node : RustTime.image.NodeDescriptor} {R : Row Kept}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    (prepared : AdaptiveArm.Prepared x.image fits) (nodes : x.image.nodes.val.map descriptor = image.nodes)
    (owner : node.id = a.target) (switch : node.kind = .Switch)
    (member : (⟨a.target.val, .switch, node.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (before : BeforeArrival true x.image fix x a node.state_slot.val R e)
    (present : (factsOf e.descriptor).travels → chosenPath true x a.payload.val ≠ none)
    (choice : ArrivalChoice true x.image course (project fix.marks a) x w)
    (goes : (factsOf e.descriptor).travels)
    {v : Option spray.DecodedPath} (decoded : decodes true w e.descriptor = ok v)
    {link : event.LinkId} {l : RustTime.image.LinkDescriptor}
    (found : HostArm.linkOf x.image link = some l) (home : l.source = a.target)
    {f : RustTime.image.FlowDescriptor} (flow : HostArm.flowOf x.image e.descriptor.flow = some f) :
    enteredOver x.image v a.target (some link) f e.descriptor.kind =
      enteredOver x.image (pathsOf fix.chosen e.descriptor.id) a.target (some link) f e.descriptor.kind := by
  have mem : descriptor node ∈ image.nodes := by simp only [descriptor, owner, switch]; exact member
  rw [← nodes] at mem
  obtain ⟨m, raw, same'⟩ := List.mem_map.mp mem
  obtain rfl := descriptor_injective same'
  have other : (if HostArm.forward e.descriptor.kind then f.target else f.source) ≠ a.target := by
    obtain ⟨src, dst⟩ := prepared.joining.hosts f (by rw [← Start.slice_val]; exact (Wiring.flow_known flow).1)
    intro eq
    obtain ⟨n, there, id, kind⟩ : ∃ n ∈ x.image.nodes.val, n.id = a.target ∧ n.kind = .Host := by
      rw [← eq]; split <;> assumption
    have same := prepared.placing.at' raw
    rw [owner, ← id, prepared.placing.at' there] at same
    cases same
    cases kind.symm.trans switch
  obtain ⟨u, old⟩ := Option.ne_none_iff_exists'.mp (present goes)
  have oldRead : decodes true x e.descriptor = ok u := by
    simp only [chosenPath, before.stored, Option.bind_some] at old
    split at old
    · rename_i p h
      cases old
      exact Result.match.isOk.mp h
    · rename_i h
      split at old
      · cases old
      · cases old; exact Result.match.isOk.mp h
    · cases old
  have live : packets w a.payload.val = some e := by obtain ⟨_, rfl⟩ := choice.frame; exact before.stored
  have same : Trip.Matches (Trip.Shares x.image) (.incoming a.target.val) u v := by
    rcases choice.chosen _ _ old with eq | ⟨_, _, now, eq, keep⟩
    · exact .inl (chosen_decodes live eq decoded).symm
    · rw [chosen_decodes live eq decoded]
      exact keep _ (Nat.le_refl _) _ (.inl rfl)
  exact (Trip.entered_same same found home other).symm.trans
    (Trip.entered_same (before.incoming goes _ oldRead) found home other)

end DispatchProof.SwitchArrive
