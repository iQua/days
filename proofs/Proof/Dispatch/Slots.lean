import Proof.Dispatch.Imported
import Proof.Dispatch.Route

/-! # Each state slot belongs to one LP

`validate::structure::state_slots` checks this when it accepts an image: the
slot of every node is in its arena, no two nodes of a kind have one slot, and
no slot is left over. This is `ExactStateOwnership` of the model image. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model Start
open Completion hiding bound same
open SwitchArm (Role)
open Route (next_step)

namespace Slots

abbrev Node := image.NodeDescriptor
abbrev Owners := List (Option event.NodeId)

/-- The slots that the nodes of kind `k` name. -/
def named (k : model.NodeKind) (nodes : List Node) : List Nat :=
  nodes.filterMap fun d => if role d.kind = role k then some d.state_slot.val else none

/-- The table says which slots the nodes so far own. -/
structure Claims (k : model.NodeKind) (nodes : List Node) (owners : Owners) : Prop where
  once : (named k nodes).Nodup
  owned : ∀ slot, slot ∈ named k nodes ↔ ∃ id, owners[slot]? = some (some id)

theorem Claims.start (k : model.NodeKind) (n : Nat) : Claims k [] (List.replicate n none) := by
  refine ⟨by simp [named], fun slot => ?_⟩
  simp only [named, List.filterMap_nil, List.not_mem_nil, false_iff, List.getElem?_replicate]
  split <;> simp

theorem named_append (k : model.NodeKind) (nodes : List Node) (d : Node) :
    named k (nodes ++ [d]) = named k nodes ++ if role d.kind = role k then [d.state_slot.val] else [] := by
  simp only [named, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split <;> simp_all

theorem Claims.other {k : model.NodeKind} {nodes : List Node} {owners : Owners} (h : Claims k nodes owners)
    {d : Node} (kind : role d.kind ≠ role k) : Claims k (nodes ++ [d]) owners := by
  refine ⟨?_, ?_⟩ <;> rw [named_append, if_neg kind, List.append_nil]
  exacts [h.once, h.owned]

/-- One call of `claim_slot` that is not refused. -/
theorem claim {k : model.NodeKind} {done : List Node} {owners rest : Slice (Option event.NodeId)}
    {nodes : Slice Node} {index : Usize} {d : Node} (here : nodes.val[index.val]? = some d)
    (h : Claims k done owners.val) (kind : role d.kind = role k)
    (run : validate.structure.claim_slot owners nodes index = ok (.Ok (), rest)) :
    Claims k (done ++ [d]) rest.val ∧ rest.val.length = owners.val.length := by
  unfold validate.structure.claim_slot at run
  obtain ⟨e, read, run⟩ := bound run
  cases Option.some.inj ((slice_at read).symm.trans here)
  simp only [lift, bind_ok] at run
  have slot : (UScalar.cast .Usize d.state_slot).val = d.state_slot.val := by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have := d.state_slot.hBounds
    have := System.Platform.numBits_eq
    rcases this with h | h <;> simp_all [UScalarTy.numBits] <;> omega
  split at run
  · exact nomatch congrArg Prod.fst (same run)
  obtain ⟨owner, look, run⟩ := bound run
  have look := slice_at look
  rw [slot] at look
  cases owner with
  | some first => exact nomatch congrArg Prod.fst (same run)
  | none =>
    obtain ⟨out, write, run⟩ := bound run
    cases same run
    have inside := (List.getElem?_eq_some_iff.mp look).1
    obtain ⟨w, w', eq⟩ := Protocols.success (Slice.update_spec owners (UScalar.cast .Usize d.state_slot) (some d.id)
      (by simpa [slot] using inside))
    have : w = rest := same (w'.symm.trans write)
    have out : owners.val.set d.state_slot.val (some d.id) = rest.val := by
      rw [← this, eq, Slice.set_val_eq, slot]
    refine ⟨⟨?_, fun s => ?_⟩, by rw [← out, List.length_set]⟩
    · rw [named_append, if_pos kind]
      refine List.nodup_append.mpr ⟨h.once, by simp, ?_⟩
      intro a mem b hb eq
      cases List.mem_singleton.mp hb
      obtain ⟨id, taken⟩ := (h.owned _).mp (eq ▸ mem)
      exact nomatch taken.symm.trans look
    · rw [named_append, if_pos kind, List.mem_append, h.owned, List.mem_singleton, ← out]
      by_cases eq : d.state_slot.val = s
      · subst eq
        simp [inside]
      · simp [List.getElem?_set_ne eq, Ne.symm eq]

/-- `unowned_slot` found no slot without an owner. -/
theorem all_owned {owners : Slice (Option event.NodeId)} : ∀ (n : Nat) {i : Usize},
    owners.val.length - i.val = n → validate.structure.unowned_slot_loop owners i = ok none →
      ∀ slot, i.val ≤ slot → slot < owners.val.length → ∃ id, owners.val[slot]? = some (some id) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i left run slot from' inside
    rw [validate.structure.unowned_slot_loop] at run
    dsimp only at run
    split at run
    · next more =>
      obtain ⟨o, read, run⟩ := bound run
      have read := slice_at read
      cases o with
      | none => simp at run
      | some id =>
        simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨j, step, run⟩ := bound run
        have step := next_step step
        have : i.val < owners.val.length := (List.getElem?_eq_some_iff.mp read).1
        rcases Nat.eq_or_lt_of_le from' with eq | past
        · exact ⟨id, eq ▸ read⟩
        · exact ih _ (by omega) rfl run slot (by omega) inside
    · next stop =>
      have : ¬ i.val < owners.val.length := by simpa using stop
      omega

/-- The slots of kind `k` are the first `n` numbers, each once. -/
def Exact (k : model.NodeKind) (nodes : List Node) (n : Nat) : Prop :=
  (named k nodes).Nodup ∧ ∀ slot, slot ∈ named k nodes ↔ slot < n

theorem Claims.exact {k : model.NodeKind} {nodes : List Node} {owners : Slice (Option event.NodeId)}
    (h : Claims k nodes owners.val) (full : validate.structure.unowned_slot owners = ok none) :
    Exact k nodes owners.val.length :=
  ⟨h.once, fun slot => (h.owned slot).trans
    ⟨fun ⟨_, at'⟩ => (List.getElem?_eq_some_iff.mp at').1, all_owned _ rfl full slot (by simp)⟩⟩

theorem slots_loop {nodes : Slice Node} : ∀ (n : Nat) {i : Usize} {hosts switches : alloc.vec.Vec (Option event.NodeId)},
    nodes.val.length - i.val = n →
    Claims .Host (nodes.val.take i.val) hosts.val → Claims .Switch (nodes.val.take i.val) switches.val →
    validate.structure.state_slots_loop nodes hosts switches i = ok (.Ok ()) →
      Exact .Host nodes.val hosts.val.length ∧ Exact .Switch nodes.val switches.val.length := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i hosts switches left h s run
    rw [validate.structure.state_slots_loop] at run
    dsimp only at run
    split at run
    · obtain ⟨d, read, run⟩ := bound run
      have here := slice_at read
      have inside := (List.getElem?_eq_some_iff.mp here).1
      have grow : nodes.val.take (i.val + 1) = nodes.val.take i.val ++ [d] := by
        rw [List.take_add_one, here]; rfl
      cases kind : d.kind with
      | Host =>
        simp only [kind, lift, bind_ok, alloc.vec.Vec.deref_mut] at run
        obtain ⟨⟨r, rest⟩, claimed, run⟩ := bound run
        cases r with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok u =>
          obtain ⟨_, went, run⟩ := bound run
          cases same went
          obtain ⟨j, step, run⟩ := bound run
          have step := next_step step
          obtain ⟨next, size⟩ := claim (k := .Host) here h (by rw [kind]) claimed
          have := ih _ (by omega) (i := j) rfl (by rw [step, grow]; exact next)
            (by rw [step, grow]; exact s.other (by rw [kind]; decide)) run
          exact ⟨size ▸ this.1, this.2⟩
      | Switch =>
        simp only [kind, lift, bind_ok, alloc.vec.Vec.deref_mut] at run
        obtain ⟨⟨r, rest⟩, claimed, run⟩ := bound run
        cases r with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        | Ok u =>
          obtain ⟨_, went, run⟩ := bound run
          cases same went
          obtain ⟨j, step, run⟩ := bound run
          have step := next_step step
          obtain ⟨next, size⟩ := claim (k := .Switch) here s (by rw [kind]) claimed
          have := ih _ (by omega) (i := j) rfl (by rw [step, grow]; exact h.other (by rw [kind]; decide))
            (by rw [step, grow]; exact next) run
          exact ⟨this.1, size ▸ this.2⟩
    · next stop =>
      have : ¬ i.val < nodes.val.length := by simpa using stop
      rw [List.take_of_length_le (by omega)] at h s
      obtain ⟨o, one, run⟩ := bound run
      cases o with
      | some _ => exact nomatch same run
      | none =>
        dsimp only at run
        obtain ⟨o, two, run⟩ := bound run
        cases o with
        | some _ => exact nomatch same run
        | none =>
          have h := Claims.exact (owners := hosts.deref) (by rw [slice_val]; exact h) one
          have s := Claims.exact (owners := switches.deref) (by rw [slice_val]; exact s) two
          rw [slice_val] at h s
          exact ⟨h, s⟩

/-- **`state_slots` accepts only an image where each slot has one node.** -/
theorem state_slots {nodes : Slice Node} {hosts switches : Usize}
    (run : validate.structure.state_slots nodes hosts switches = ok (.Ok ())) :
    Exact .Host nodes.val hosts.val ∧ Exact .Switch nodes.val switches.val := by
  unfold validate.structure.state_slots at run
  obtain ⟨h, one, run⟩ := bound run
  obtain ⟨s, two, run⟩ := bound run
  have fill {n : Usize} {v : alloc.vec.Vec (Option event.NodeId)}
      (run : alloc.vec.from_elem_global (core.option.Option.Insts.CoreCloneClone
        event.NodeId.Insts.CoreCloneClone) none n = ok v) : v.val = List.replicate n.val none := by
    obtain ⟨w, w', eq, _⟩ := Protocols.success (alloc.vec.from_elem_global_spec
      (core.option.Option.Insts.CoreCloneClone event.NodeId.Insts.CoreCloneClone) none n rfl)
    rw [← same (w'.symm.trans run)]; exact eq
  have := slots_loop _ (i := 0#usize) rfl (by rw [fill one]; exact .start _ _)
    (by rw [fill two]; exact .start _ _) run
  simpa [fill one, fill two] using this

end Slots

variable {bits : SentBits} {im : Image} {c : Caches} {net : SimulationImage (family (Role HostArm.Kept))}

/-- The model's arenas are as long as the state tables of the image. -/
theorem Projects.arenas (h : Projects bits im c net) (k : NodeKind) : (net.stateArena k).length = match k with
    | .host => im.host_states.val.length
    | .switch => im.switch_states.val.length := by
  rw [h.arena, List.length_map]; cases k <;> exact List.length_mapIdx ..

theorem Projects.count (h : Projects bits im c net) : im.nodes.val.length = net.nodes.length := by
  rw [← h.nodes, List.length_map]

/-- The LPs are numbered from zero. -/
theorem Projects.small (h : Projects bits im c net)
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i) :
    ∀ m ∈ net.nodes, m.id < net.nodes.length := by
  intro m mem
  rw [← h.nodes] at mem
  obtain ⟨d, md, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp md
  rw [← Projects.count h, show (descriptor d).id = d.id.val from rfl, dense i d at']
  exact (List.getElem?_eq_some_iff.mp at').1

/-- **Each state slot of the model image has one LP.** -/
theorem Projects.owned (h : Projects bits im c net)
    (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length)
    (switches : Slots.Exact .Switch im.nodes.val im.switch_states.val.length) : ExactStateOwnership net := by
  have size := Projects.arenas h
  have exact' (k : model.NodeKind) : Slots.Exact k im.nodes.val (net.stateArena (role k)).length := by
    rw [size]; cases k <;> assumption
  have names {k : model.NodeKind} {slot : Nat} : slot ∈ Slots.named k im.nodes.val ↔
      ∃ n ∈ net.nodes, n.kind = role k ∧ n.stateSlot = slot := by
    simp only [← h.nodes, Slots.named, List.mem_filterMap, List.mem_map, Option.ite_none_right_eq_some]
    constructor
    · rintro ⟨d, mem, kind, slot⟩
      exact ⟨descriptor d, ⟨d, mem, rfl⟩, kind, Option.some.inj slot⟩
    · rintro ⟨_, ⟨d, mem, rfl⟩, kind, slot⟩
      exact ⟨d, mem, kind, congrArg some slot⟩
  have onto (k : NodeKind) : ∃ r : model.NodeKind, role r = k := by
    cases k
    · exact ⟨.Host, rfl⟩
    · exact ⟨.Switch, rfl⟩
  refine ⟨fun n mem => ?_, fun k slot => ?_⟩
  · obtain ⟨r, eq⟩ := onto n.kind
    rw [← eq]
    exact ((exact' r).2 _).mp (names.mpr ⟨n, mem, eq.symm, rfl⟩)
  · obtain ⟨r, rfl⟩ := onto k
    rw [← (exact' r).2 slot, names]
    refine ⟨fun ⟨n, mem, kind, at'⟩ => ⟨n, mem, kind, at', fun m other kind' at'' => ?_⟩,
      fun ⟨n, mem, kind, at', _⟩ => ⟨n, mem, kind, at'⟩⟩
    have once := (exact' r).1
    rw [← h.nodes] at mem other
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp other
    -- Two nodes with one slot stand at one place of the list.
    have pair := List.pairwise_filterMap.mp once
    by_contra ne
    have key : ∀ (l : List Slots.Node), a ∈ l → b ∈ l →
        l.Pairwise (fun x y => ∀ s, (if role x.kind = role r then some x.state_slot.val else none) = some s →
          ∀ t, (if role y.kind = role r then some y.state_slot.val else none) = some t → s ≠ t) → False := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        intro ma mb pw
        rw [List.pairwise_cons] at pw
        have ka : (if role a.kind = role r then some a.state_slot.val else none) = some slot := by
          rw [if_pos (show role a.kind = role r from kind)]; exact congrArg some at'
        have kb : (if role b.kind = role r then some b.state_slot.val else none) = some slot := by
          rw [if_pos (show role b.kind = role r from kind')]; exact congrArg some at''
        rcases List.mem_cons.mp ma with rfl | ma' <;> rcases List.mem_cons.mp mb with rfl | mb'
        · exact ne rfl
        · exact pw.1 b mb' _ ka _ kb rfl
        · exact pw.1 a ma' _ kb _ ka rfl
        · exact ih ma' mb' pw.2
    exact key _ ha hb pair

end DispatchProof
