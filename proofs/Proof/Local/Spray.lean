import Proof.Local.SwitchState
import Proof.Dispatch.Choices

/-! # The sprayer

A run with spraying chooses a path for each data packet when the packet starts. The serial engine has one table with
the state of every flow and one with the choice of every packet. A worker has the flows of its host and the choices of its
packets. Each call here does the same on both. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same choiceOf choiceInst choiceCopy choice_reads)
open DispatchProof.HostArm (sprays)
open StoreProof (StoreInv payloadOf storeView specOf)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-! ## The state of a flow -/

abbrev Flows := scalar.SprayFlowStore
abbrev index (f : event.FlowId) : Usize := UScalar.cast .Usize f

theorem mut_get {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x back} (h : alloc.vec.Vec.index_mut one v i = ok (x, back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  have inside : i.val < v.val.length := by
    by_contra out
    simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, List.getElem?_eq_none (Nat.not_lt.mp out)] at h
  rw [StoreProof.vindex_mut _ _ inside] at h
  cases same h
  exact ⟨List.getElem?_eq_getElem inside, fun y => by simp⟩

/-- An index out of bounds has one result. -/
theorem fail_of {α : Type} {v : alloc.vec.Vec α} {i : Usize} (no : ∀ a, alloc.vec.Vec.index_mut one v i ≠ ok a) : alloc.vec.Vec.index_mut one v i = fail .arrayOutOfBounds := by
  cases h : v.val[i.val]? with
  | some x => obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp h; exact absurd (StoreProof.vindex_mut _ _ inside) (no _)
  | none => simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, h]

/-- What follows a call that does not return is never run. -/
theorem stuck {α β : Type} {m : Result α} (no : ∀ a, m ≠ ok a) (F F' : α → Result β) : (do let a ← m; F a) = (do let a ← m; F' a) := by
  cases m with
  | ret a => exact absurd rfl (no a)
  | div => simp
  | vis e k => cases e; simp; exact congrArg _ (funext fun x => x.elim)

theorem mut_of {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x} (h : v.val[i.val]? = some x) : ∃ back, alloc.vec.Vec.index_mut one v i = ok (x, back) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨_, StoreProof.vindex_mut _ _ inside⟩

/-- **A flow table lends the state of a flow**, if it has the flow. A new state replaces the old one there, and at most at
    another number with the same index. -/
theorem lent_flow {s : Flows} {f o b} (run : scalar.SprayFlowStore.flow_mut s f = ok (o, b)) :
    (o = none ∧ ∀ v, b v = s) ∨ ∃ v, o = some v ∧ ∀ w, sprayed (b (some w)) f = ok (some w) ∧ ∀ f', sprayed (b (some w)) f' = sprayed s f' ∨
      sprayed (b (some w)) f' = ok (some w) ∧ index f = index f' ∧ sprayed s f' = ok (some v) := by
  cases s with
  | Empty => cases same run; exact .inl ⟨rfl, fun _ => rfl⟩
  | Dense fl ca =>
    simp only [scalar.SprayFlowStore.flow_mut, lift, bind_ok] at run
    split at run
    swap
    · cases same run; exact .inl ⟨rfl, fun _ => rfl⟩
    rename_i one
    split at run
    swap
    · cases same run; exact .inl ⟨rfl, fun _ => rfl⟩
    rename_i two
    obtain ⟨⟨a, back⟩, i, run⟩ := bound run
    obtain ⟨⟨c, back'⟩, j, run⟩ := bound run
    cases same run
    obtain ⟨atA, putA⟩ := mut_get i
    obtain ⟨atC, putC⟩ := mut_get j
    have inA := (List.getElem?_eq_some_iff.mp atA).1
    have inC := (List.getElem?_eq_some_iff.mp atC).1
    have read : ∀ {fl' : alloc.vec.Vec spray.SprayFlowState} {ca' : alloc.vec.Vec spray.SprayEpochCache} {f'}, fl'.val.length = fl.val.length → ca'.val.length = ca.val.length →
        sprayed (.Dense fl' ca') f' = ok ((fl'.val[(index f').val]?).bind fun a => (ca'.val[(index f').val]?).map (a, ·)) := by
      intro fl' ca' f' sa sc
      simp only [sprayed, scalar.SprayFlowStore.flow_mut, lift, bind_ok]
      by_cases h : (index f').val < fl'.val.length
      · obtain ⟨_, ra⟩ := mut_of (List.getElem?_eq_getElem h)
        rw [ite_eq_left (by simpa [UScalar.lt_equiv] using h), List.getElem?_eq_getElem h]
        by_cases h' : (index f').val < ca'.val.length
        · obtain ⟨_, rc⟩ := mut_of (List.getElem?_eq_getElem h')
          rw [ite_eq_left (by simpa [UScalar.lt_equiv] using h'), ra, bind_ok]
          simp only [uncurry, rc, bind_ok, List.getElem?_eq_getElem h', Option.bind_some, Option.map_some]
        · rw [ite_eq_right (by simpa [UScalar.lt_equiv] using h'), List.getElem?_eq_none (Nat.not_lt.mp h')]; simp
      · rw [ite_eq_right (by simpa [UScalar.lt_equiv] using h), List.getElem?_eq_none (Nat.not_lt.mp h)]; simp
    refine .inr ⟨_, rfl, fun w => ?_⟩
    have now : ∀ f', sprayed (.Dense (back w.1) (back' w.2)) f' = if (index f).val = (index f').val then ok (some w) else sprayed (.Dense fl ca) f' := fun f' => by
      rw [read (by simp [putA]) (by simp [putC]), read rfl rfl, putA, putC, List.getElem?_set, List.getElem?_set]
      split
      · simp [inA, inC]
      · rfl
    refine ⟨(now f).trans (ite_eq_left rfl), fun f' => ?_⟩
    by_cases h : (index f).val = (index f').val
    · refine .inr ⟨(now f').trans (ite_eq_left h), UScalar.eq_of_val_eq h, ?_⟩
      rw [read rfl rfl, ← h, atA, atC]; rfl
    · exact .inl ((now f').trans (ite_eq_right h))
  | Local ids fl ca =>
    simp only [scalar.SprayFlowStore.flow_mut, lift, bind_ok] at run
    obtain ⟨k, place, run⟩ := bound run
    split at run
    swap
    · cases same run; exact .inl ⟨rfl, fun _ => rfl⟩
    rename_i less
    obtain ⟨fi, own, run⟩ := bound run
    obtain ⟨b, eq, run⟩ := bound run
    split at run
    swap
    · cases same run; exact .inl ⟨rfl, fun _ => rfl⟩
    rename_i hit
    obtain ⟨⟨a, back⟩, i, run⟩ := bound run
    obtain ⟨⟨c, back'⟩, j, run⟩ := bound run
    cases same run
    obtain ⟨atA, putA⟩ := mut_get i
    obtain ⟨atC, putC⟩ := mut_get j
    have inA := (List.getElem?_eq_some_iff.mp atA).1
    have inC := (List.getElem?_eq_some_iff.mp atC).1
    have is : ∀ {x y : event.FlowId} {b}, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq x y = ok b → (b = true ↔ x = y) := fun h => by
      unfold event.FlowId.Insts.CoreCmpPartialEqFlowId.eq at h; cases same h; simp
    obtain rfl := (is eq).mp hit
    subst hit
    refine .inr ⟨_, rfl, fun w => ⟨?_, fun f' => ?_⟩⟩
    · obtain ⟨_, ra⟩ := mut_of (v := back w.1) (i := k) (x := w.1) (by rw [putA]; simp [inA])
      obtain ⟨_, rc⟩ := mut_of (v := back' w.2) (i := k) (x := w.2) (by rw [putC]; simp [inC])
      simp only [sprayed, scalar.SprayFlowStore.flow_mut, lift, place, bind_ok, less, ite_true, own, eq, ra, uncurry, rc]
    · by_cases found : ∃ k', scalar.sorted_position (alloc.vec.Vec.deref ids) f' = ok k'
      swap
      · exact .inl (congrArg (fun m : Result (Option Path × (Option Path → Flows)) => do let (o, _) ← m; ok o) (stuck (fun a h => found ⟨a, h⟩) _ _))
      obtain ⟨k', place'⟩ := found
      simp only [sprayed, scalar.SprayFlowStore.flow_mut, place', bind_ok]
      split
      swap
      · exact .inl (by simp)
      rename_i less'
      by_cases h : k'.val = k.val
      · obtain rfl := UScalar.eq_of_val_eq h
        simp only [own, bind_ok]
        by_cases here : fi = f'
        · subst here
          obtain ⟨_, ra⟩ := mut_of (v := back w.1) (i := k') (x := w.1) (by rw [putA]; simp [inA])
          obtain ⟨_, rc⟩ := mut_of (v := back' w.2) (i := k') (x := w.2) (by rw [putC]; simp [inC])
          exact .inr ⟨by simp only [eq, ite_true, ra, uncurry, rc, bind_ok], rfl, by simp only [eq, ite_true, i, uncurry, j, bind_ok]⟩
        · exact .inl (by simp [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, here])
      · left
        have a' : (back w.1).val[k'.val]? = fl.val[k'.val]? := by rw [putA, List.getElem?_set_ne (Ne.symm h)]
        have c' : (back' w.2).val[k'.val]? = ca.val[k'.val]? := by rw [putC, List.getElem?_set_ne (Ne.symm h)]
        have inside : k'.val < ids.val.length := by simpa [UScalar.lt_equiv] using less'
        simp only [StoreProof.vindex _ _ inside, bind_ok]
        by_cases here : ids.val[k'.val] = f'
        · have out : ∀ {α : Type} {v : alloc.vec.Vec α}, v.val[k'.val]? = none → ∀ a, alloc.vec.Vec.index_mut one v k' ≠ ok a := fun none' a h => by
            cases none'.symm.trans (mut_get h).1
          simp only [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, here, decide_true, bind_ok, ite_true]
          cases fa : fl.val[k'.val]? with
          | none => simp [fail_of (out fa), fail_of (out (a'.trans fa))]
          | some x =>
          obtain ⟨_, ra⟩ := mut_of (a'.trans fa)
          obtain ⟨_, ra'⟩ := mut_of fa
          cases fc : ca.val[k'.val]? with
          | none => simp [ra, ra', fail_of (out fc), fail_of (out (c'.trans fc))]
          | some y =>
          obtain ⟨_, rc⟩ := mut_of (c'.trans fc)
          obtain ⟨_, rc'⟩ := mut_of fc
          simp [ra, ra', rc, rc']
        · simp [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, here]

/-- Two flow tables during a call for `n`: both have the same state of a flow that starts at `n`, and the serial table
    has the state of any other flow from before the call. -/
structure Flowing (n : Node) (net : image.SimulationImage) (x₀ : Sprayer) (xs ys : Flows) : Prop where
  mine : ∀ f, owns net n f = true → sprayed ys f = sprayed xs f
  others : ∀ f, fits f = true → owns net n f = false → some (sprayed xs f) = flowed x₀ f

inductive LendFlow (n : Node) (net : image.SimulationImage) (x₀ : Sprayer) (xs ys : Flows) : Option Path × (Option Path → Flows) → Option Path × (Option Path → Flows) → Prop
  | none : LendFlow n net x₀ xs ys (none, fun _ => xs) (none, fun _ => ys)
  | some {v b b'} : (∀ w, Flowing n net x₀ (b (some w)) (b' (some w))) → LendFlow n net x₀ xs ys (some v, b) (some v, b')

theorem fits_eq {f f' : event.FlowId} (one : fits f = true) (two : fits f' = true) (eq : index f = index f') : f = f' :=
  UScalar.eq_of_val_eq ((of_decide_eq_true one).symm.trans ((congrArg (·.val) eq).trans (of_decide_eq_true two)))

/-- Both tables lend the same state of a flow that starts at `n`, and take back the same. -/
@[agree] theorem lend_flow_agree {net x₀ f} {xs ys : Flows} (F : Flowing n net x₀ xs ys) (own : owns net n f = true) :
    Agree (LendFlow n net x₀ xs ys) (scalar.SprayFlowStore.flow_mut xs f) (scalar.SprayFlowStore.flow_mut ys f) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ x y
  have here : sprayed xs f = ok a := by simp only [sprayed, x, bind_ok, uncurry]
  have here' : sprayed ys f = ok a' := by simp only [sprayed, y, bind_ok, uncurry]
  cases same (here'.symm.trans ((F.mine f own).trans here))
  rcases lent_flow x with ⟨rfl, back⟩ | ⟨v, rfl, back⟩ <;> rcases lent_flow y with ⟨e, back'⟩ | ⟨v', e, back'⟩
  · obtain rfl : b = fun _ => xs := funext back
    obtain rfl : b' = fun _ => ys := funext back'
    exact .none
  · cases e
  · cases e
  · cases e
    refine .some fun w => ⟨fun f' own' => ?_, fun f' fit away => ?_⟩
    · rcases (back w).2 f' with old | ⟨new, eq, was⟩ <;> rcases (back' w).2 f' with old' | ⟨new', eq', was'⟩
      · rw [old, old']; exact F.mine f' own'
      · obtain rfl := fits_eq (owns_fits own) (owns_fits own') eq'
        rw [(back w).1, (back' w).1]
      · obtain rfl := fits_eq (owns_fits own) (owns_fits own') eq
        rw [(back w).1, (back' w).1]
      · rw [new, new']
    · rcases (back w).2 f' with old | ⟨_, eq, _⟩
      · rw [old]; exact F.others f' fit away
      · obtain rfl := fits_eq (owns_fits own) fit eq; cases own.symm.trans away

theorem Twin.flowing {r r' : scalar.SprayRuntime} (T : Twin n A o g l) (x : g.spray = some r) (y : l.spray = some r') : Flowing n o.1.image o.1.spray r.flows r'.flows where
  mine f own := by simpa [flowed, x, y] using T.sprays.flows f (T.still.1 ▸ own)
  others f fit away := by simpa [flowed, x] using T.steered.others f fit away

/-- The tables of a sprayer after a call: the states of the flows changed, and at most the packet `p` got a choice. -/
theorem Twin.sprayer {r r' : scalar.SprayRuntime} {p : Nat} {fl fl' ps ps'} (T : Twin n A o g l) (x : g.spray = some r) (y : l.spray = some r')
    (F : Flowing n o.1.image o.1.spray fl fl') (inv : StoreInv choiceOf ps) (inv' : StoreInv choiceOf ps')
    (choice : ps = r.packets ∧ ps' = r'.packets ∨ (packets g p ≠ none ∧ packets l p ≠ none ∧ Fresh A o p) ∧ ∃ e, StoreProof.storeMap choiceOf ps = (StoreProof.storeMap choiceOf r.packets).put p e ∧
      StoreProof.storeMap choiceOf ps' = (StoreProof.storeMap choiceOf r'.packets).put p e) :
    Twin n A o { g with spray := some ⟨fl, ps, r.departed, r.switches⟩ } { l with spray := some ⟨fl', ps', r'.departed, r'.switches⟩ } :=
  have lack := T.sprays.lack
  have same' := T.sprays.same
  have kept := T.steered.kept
  have ready := T.steered.ready
  have pick : ∀ q, (picked (some ⟨fl, ps, r.departed, r.switches⟩) q = picked g.spray q ∧ picked (some ⟨fl', ps', r'.departed, r'.switches⟩) q = picked l.spray q) ∨
      q = p ∧ (packets g p ≠ none ∧ packets l p ≠ none ∧ Fresh A o p) ∧ ∃ e, picked (some ⟨fl, ps, r.departed, r.switches⟩) q = some e ∧ picked (some ⟨fl', ps', r'.departed, r'.switches⟩) q = some e := fun q => by
    rw [x, y]
    rcases choice with ⟨rfl, rfl⟩ | ⟨here, e, one, two⟩
    · exact .inl ⟨rfl, rfl⟩
    · by_cases h : q = p
      · exact .inr ⟨h, here, e, by simp [picked, one, StoreSpec.Map.put, h], by simp [picked, two, StoreSpec.Map.put, h]⟩
      · exact .inl ⟨by simp [picked, one, StoreSpec.Map.put, h], by simp [picked, two, StoreSpec.Map.put, h]⟩
  have logs (q) : Archived (some ⟨fl, ps, r.departed, r.switches⟩) q ↔ Archived g.spray q := by simp [Archived, x]
  have logs' (q) : Archived (some ⟨fl', ps', r'.departed, r'.switches⟩) q ↔ Archived l.spray q := by simp [Archived, y]
  have keep (mode q) : Recorded mode g.spray q → Recorded mode (some ⟨fl, ps, r.departed, r.switches⟩) q := fun h => by
    rcases h with hit | ⟨full, stored⟩
    · exact .inl ((logs q).mpr hit)
    · refine .inr ⟨full, ?_⟩
      rcases pick q with ⟨e, _⟩ | ⟨_, _, _, e, _⟩ <;> rw [e]
      · exact stored
      · nofun
  { T with
    prior := fun q old => by
      unfold Earlier at old
      rcases pick q with ⟨e, e'⟩ | ⟨_, _, _, e, e'⟩
      · rw [e, e'] at old; exact T.prior q old
      · exact (old.2 (e'.trans e.symm)).elim
    sprays := {
      memory := by
        have := T.sprays.memory
        rw [x, y] at this
        exact this
      archive := fun q old => keep _ q (T.sprays.archive _ ((logs' q).mp old))
      both := rfl, store := fun _ h => by cases h; exact inv, lstore := fun _ h => by cases h; exact inv'
      lack := fun q gone => by
        rcases pick q with ⟨e, _⟩ | ⟨rfl, ⟨some', _⟩, _⟩
        · exact e.trans (lack q gone)
        · exact absurd gone some'
      same := fun q => by
        rcases pick q with ⟨e, e'⟩ | ⟨rfl, ⟨_, some', _⟩, _, e, e'⟩
        · rw [e, e']; exact same' q
        · exact .inl (by rw [e, e', ite_eq_right some'])
      flows := fun f own => congrArg some (F.mine f (T.still.1 ▸ own)) }
    steered := {
      on := by rw [← T.steered.on, x]; rfl
      kept := fun q x₀ was => by
        rcases pick q with ⟨e, _⟩ | ⟨rfl, ⟨_, _, fresh⟩, _⟩
        · rw [e]; exact kept q x₀ was
        · exact fresh.elim (fun h => .inr (.inr (.inl h))) fun h => .inl (h x₀ was)
      outside := fun i h => by
        have := T.steered.outside i h
        rw [x] at this
        exact this
      others := F.others
      recorded := fun q old => keep _ q (T.steered.recorded q old)
      ready := fun R q z some' read need miss old => by
        rcases pick q with ⟨e, _⟩ | ⟨_, _, _, e, _⟩
        · exact ready R q z some' read need (e.symm.trans miss) ((logs q).mp old)
        · cases e.symm.trans miss
      routed := fun R q z some' read => by
        rcases pick q with ⟨e, _⟩ | ⟨_, _, _, e, _⟩
        · unfold Decided; rw [e]; exact T.steered.routed R q z some' read
        · exact fun _ _ => by rw [e]; nofun } }

/-! ## The choice of a packet -/

/-- A packet that this worker can route has its current choice. -/
theorem Twin.pick (T : Twin n A o g l) {p : Nat} (here : packets l p ≠ none) (idle : sent (packets l p) = 0) :
    picked l.spray p = picked g.spray p := ((T.sprays.same p).exact_of_idle idle).trans (ite_eq_right here)

@[agree] theorem choice_agree {p : event.PayloadId} (T : Twin n A o g l) (here : packets l p.val ≠ none) (mine : A p.val) :
    Agree Eq (scalar.TransitionState.spray_packet_choice g p) (scalar.TransitionState.spray_packet_choice l p) := by
  have pick := T.sprays.current here (T.current (.inl mine))
  have both := T.sprays.both
  unfold scalar.TransitionState.spray_packet_choice
  cases x : g.spray <;> cases y : l.spray <;> rw [x, y] at both <;> try cases both
  · intro a b i j; cases same i; cases same j; rfl
  · rw [x, y] at pick
    simp only [StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (T.sprays.store _ x) p,
      StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (T.sprays.lstore _ y) p, bind_ok, show StoreProof.storeMap choiceOf _ p.val = _ from pick]
    intro a b i j; exact same (i.symm.trans j)

/-- Both engines decode the same path for a packet that has its choice. -/
theorem settled_path_agree {a b : Packet} (T : Twin n A o g l) (same' : b.id = a.id ∧ b.flow = a.flow ∧ b.kind = a.kind)
    (settled : sprays l.image b = true → l.spray.isSome = true → Matching g.spray l.spray b.id.val) :
    Agree Eq (scalar.TransitionState.spray_decoded_path g a) (scalar.TransitionState.spray_decoded_path l b) := by
  obtain ⟨id, flow, kind⟩ := same'
  by_cases needs : sprays l.image b = true
  swap
  · have plain : ∀ {x : State} {d : Packet}, sprays x.image d ≠ true → scalar.TransitionState.spray_decoded_path x d = ok none := fun h =>
      HostArm.decoded_plain (SPRAY := true) (by simpa using h)
    have needs' : sprays g.image a ≠ true := by rw [T.net] at needs; unfold sprays at needs ⊢; rwa [← kind, ← flow]
    rw [plain needs, plain needs']; exact fun _ _ x y => same (x.symm.trans y)
  have both := T.sprays.both
  unfold scalar.TransitionState.spray_decoded_path
  rw [← kind, ← flow, ← id, ← T.net]
  cases y : l.spray <;> cases x : g.spray <;> rw [x, y] at both <;> try cases both
  · exact fun _ _ one two => same (one.symm.trans two)
  · rename_i local' serial
    obtain ⟨pick, current⟩ := settled needs (by rw [y]; rfl)
    rw [x, y] at pick
    simp only [StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (T.sprays.store _ x) b.id,
      StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ (T.sprays.lstore _ y) b.id, bind_ok,
      show StoreProof.storeMap choiceOf local'.packets b.id.val = StoreProof.storeMap choiceOf serial.packets b.id.val from pick]
    cases which : StoreProof.storeMap choiceOf serial.packets b.id.val with
    | some e => exact fun _ _ one two => same (one.symm.trans two)
    | none =>
      have miss : picked g.spray b.id.val = none := by rw [x]; exact which
      have absent (r : scalar.SprayRuntime) (noted : Archived (some r) b.id.val → Recorded g.observation_mode g.spray b.id.val) :
          scalar.departed_choice (alloc.vec.Vec.deref r.departed) b.id = ok none := by
        rw [Completion.departed_read]
        suffices Completion.newest r.departed.val b.id = none by simpa [alloc.vec.Vec.deref] using this
        by_contra old
        exact (noted (archived_at.mpr old)).elim (current miss) fun h => h.2 miss
      have one := absent serial fun h => .inl (x ▸ h)
      have two := absent local' fun h => T.sprays.archive _ (y ▸ h)
      simp only [one, two]
      exact fun _ _ u v => same (u.symm.trans v)

/-- The engines agree on active choices and on ordinary routes, even in Full mode. -/
@[agree] theorem path_agree {a b : Packet} (T : Twin n A o g l) (same' : b.id = a.id ∧ b.flow = a.flow ∧ b.kind = a.kind)
    (ready : Ready n A o) (read : Read n A o b.id.val) (available : Available A o b.id.val) (asked : Asked n A o g.spray l.spray b) :
    Agree Eq (scalar.TransitionState.spray_decoded_path g a) (scalar.TransitionState.spray_decoded_path l b) :=
  have net : l.image = o.1.image := T.net.trans T.still.1
  settled_path_agree T same' fun needs _ => asked ready read available (net ▸ needs)

/-! ## Calls that write to the sprayer -/

/-- Both tables of choices get the same entry. -/
@[agree] theorem insert_agree {t t' : packet_store.PacketStore scalar.SprayPacketEntry} {e : scalar.SprayPacketEntry} (inv : StoreInv choiceOf t) (inv' : StoreInv choiceOf t') :
    Agree (fun x y => (StoreInv choiceOf x.2 ∧ StoreInv choiceOf y.2) ∧ ∃ e', StoreProof.storeMap choiceOf x.2 = (StoreProof.storeMap choiceOf t).put e.payload.val e' ∧
      StoreProof.storeMap choiceOf y.2 = (StoreProof.storeMap choiceOf t').put e.payload.val e')
      (packet_store.PacketStore.insert choiceInst choiceCopy t e) (packet_store.PacketStore.insert choiceInst choiceCopy t' e) := by
  intro a b x y
  obtain ⟨_, x', i, m, _⟩ := StoreProof.store_insert choiceInst choiceCopy choiceOf choice_reads t inv e (StoreProof.store_insert_room choiceInst choiceCopy choiceOf choice_reads t inv e x)
  obtain ⟨_, y', i', m', _⟩ := StoreProof.store_insert choiceInst choiceCopy choiceOf choice_reads t' inv' e (StoreProof.store_insert_room choiceInst choiceCopy choiceOf choice_reads t' inv' e y)
  cases same (x.symm.trans x'); cases same (y.symm.trans y')
  exact ⟨⟨i, i'⟩, e, m, m'⟩

/-- Only the sprayers changed. -/
abbrev Sprayed (n : Node) (A : Owned) (o : State × State) (g l x y : State) : Prop := ∃ s t, x = { g with spray := s } ∧ y = { l with spray := t } ∧ Twin n A o { g with spray := s } { l with spray := t }

theorem Twin.unsprayed (T : Twin n A o g l) : Sprayed n A o g l g l := ⟨g.spray, l.spray, rfl, rfl, T⟩

/-- The states of the flows changed, but no choice. -/
@[write] theorem Twin.flowed {r r' : scalar.SprayRuntime} {fl fl'} (T : Twin n A o g l) (x : g.spray = some r) (y : l.spray = some r') (F : Flowing n o.1.image o.1.spray fl fl') :
    Twin n A o { g with spray := some { r with flows := fl } } { l with spray := some { r' with flows := fl' } } :=
  T.sprayer (p := 0) x y F (T.sprays.store _ x) (T.sprays.lstore _ y) (.inl ⟨rfl, rfl⟩)

/-- The packet `p` got a choice too. -/
@[write] theorem Twin.chosen {r r' : scalar.SprayRuntime} {p : event.PayloadId} {fl fl' ps ps'} (T : Twin n A o g l) (x : g.spray = some r) (y : l.spray = some r')
    (F : Flowing n o.1.image o.1.spray fl fl') (inv : StoreInv choiceOf ps) (inv' : StoreInv choiceOf ps')
    (choice : ∃ e, StoreProof.storeMap choiceOf ps = (StoreProof.storeMap choiceOf r.packets).put p.val e ∧ StoreProof.storeMap choiceOf ps' = (StoreProof.storeMap choiceOf r'.packets).put p.val e)
    (here : packets g p.val ≠ none) (here' : packets l p.val ≠ none) (fresh : Fresh A o p.val) :
    Twin n A o { g with spray := some ⟨fl, ps, r.departed, r.switches⟩ } { l with spray := some ⟨fl', ps', r'.departed, r'.switches⟩ } :=
  T.sprayer x y F inv inv' (.inr ⟨⟨here, here', fresh⟩, choice⟩)

/-- **A packet that starts here gets its path choice**, and the sprayer counts it for its flow. -/
@[agree] theorem inject_agree {flow : event.FlowId} {p : event.PayloadId} {now} (T : Twin n A o g l) (own : owns o.1.image n flow = true)
    (new : New g.packets l.packets p) (fresh : Fresh A o p.val) :
    Agree (Step fun _ _ x y => Sprayed n A o g l x y) (scalar.TransitionState.spray_commit_injection g flow p now) (scalar.TransitionState.spray_commit_injection l flow p now) := by
  obtain ⟨_, _, here, here', _⟩ := new.waits trivial
  have here : packets g p.val ≠ none := by rw [show packets g p.val = _ from here]; nofun
  have here' : packets l p.val ≠ none := by rw [show packets l p.val = _ from here']; nofun
  have pick := T.pick here' (by
    obtain ⟨_, _, _, placed, idle, _⟩ := new.waits trivial
    rw [show packets l p.val = _ from placed]; exact idle)
  have both := T.sprays.both
  have stay := T.unsprayed
  unfold scalar.TransitionState.spray_commit_injection
  rw [T.net]
  cases plan : g.image.spray with
  | none => exact Agree.ret fun _ _ _ _ => stay
  | some plan =>
  cases x : g.spray <;> cases y : l.spray <;> rw [x, y] at both <;> cases both
  · exact Agree.ret fun _ _ _ _ => stay
  · rename_i r r'
    rw [x, y] at pick
    have inv := T.sprays.store _ x
    have inv' := T.sprays.lstore _ y
    have F := T.flowing x y
    simp only [StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ inv p,
      StoreProof.store_get choiceInst choiceCopy choiceOf choice_reads _ inv' p, bind_ok, show StoreProof.storeMap choiceOf r'.packets p.val = StoreProof.storeMap choiceOf r.packets p.val from pick]
    cases StoreProof.storeMap choiceOf r.packets p.val with
    | some _ => exact Agree.ret fun _ _ _ _ => stay
    | none =>
    refine Agree.call (lend_flow_agree F own) fun _ _ lent => ?_
    unfold Sprayed
    cases lent <;> walk

/-- **An answer takes the choice of the packet that it answers.** -/
@[agree] theorem answer_agree {p : event.PayloadId} {v} (T : Twin n A o g l) (new : New g.packets l.packets p) (fresh : Fresh A o p.val) :
    Agree (Sprayed n A o g l) (scalar.TransitionState.install_spray_choice g p v) (scalar.TransitionState.install_spray_choice l p v) := by
  obtain ⟨_, _, here, here', _⟩ := new.waits trivial
  have here : packets g p.val ≠ none := by rw [show packets g p.val = _ from here]; nofun
  have here' : packets l p.val ≠ none := by rw [show packets l p.val = _ from here']; nofun
  have both := T.sprays.both
  have stay := T.unsprayed
  unfold scalar.TransitionState.install_spray_choice
  cases x : g.spray <;> cases y : l.spray <;> rw [x, y] at both <;> cases both
  · exact Agree.ret stay
  · have inv := T.sprays.store _ x
    have inv' := T.sprays.lstore _ y
    have F := T.flowing x y
    unfold Sprayed
    walk

/-- **A congestion mark counts against the choice of the packet.** Its flow starts here. -/
@[agree] theorem marked_agree {flow : event.FlowId} {now ev} (T : Twin n A o g l) (own : owns o.1.image n flow = true) :
    Agree (Step fun _ _ x y => Sprayed n A o g l x y) (scalar.TransitionState.spray_record_marked_feedback g flow now ev) (scalar.TransitionState.spray_record_marked_feedback l flow now ev) := by
  have both := T.sprays.both
  have stay := T.unsprayed
  unfold scalar.TransitionState.spray_record_marked_feedback
  rw [T.net]
  cases plan : g.image.spray with
  | none => exact Agree.ret fun _ _ _ _ => stay
  | some plan =>
  cases x : g.spray <;> cases y : l.spray <;> rw [x, y] at both <;> cases both
  · walk
  · rename_i r r'
    have inv := T.sprays.store _ x
    have inv' := T.sprays.lstore _ y
    have F := T.flowing x y
    refine Agree.both fun b _ => ?_
    cases b
    swap
    · exact Agree.ret fun _ _ _ _ => stay
    refine Agree.call (lend_flow_agree F own) fun _ _ lent => ?_
    unfold Sprayed
    cases lent <;> walk

/-- **Feedback moves the label of a flow with PLB** in the same way. The flow starts here. -/
@[agree] theorem relabel_agree {flow : event.FlowId} {ev} (T : Twin n A o g l) (own : owns o.1.image n flow = true) :
    Agree (Step fun _ _ x y => Sprayed n A o g l x y) (scalar.TransitionState.plb_ack g flow ev) (scalar.TransitionState.plb_ack l flow ev) := by
  have both := T.sprays.both
  have stay := T.unsprayed
  unfold scalar.TransitionState.plb_ack
  cases x : g.spray <;> cases y : l.spray <;> rw [x, y] at both <;> cases both
  · walk
  · have inv := T.sprays.store _ x
    have inv' := T.sprays.lstore _ y
    have F := T.flowing x y
    refine Agree.call (lend_flow_agree F own) fun _ _ lent => ?_
    unfold Sprayed
    cases lent <;> walk

@[agree] theorem noted_agree {S : Bool} {p : Packet} {parent : event.Event} (T : Twin n A o g l) (own : S = false ∨ owns o.1.image n p.flow = true)
    (here : packets l p.id.val ≠ none) (mine : A p.id.val) : Agree (Step fun _ _ x y => Sprayed n A o g l x y)
      (scalar.host.TransitionState.note_marked_choice S g p parent) (scalar.host.TransitionState.note_marked_choice S l p parent) := by
  have stay := T.unsprayed
  unfold scalar.host.TransitionState.note_marked_choice
  cases S with
  | false => exact Agree.ret fun _ _ _ _ => stay
  | true =>
  have own := own.resolve_left nofun
  refine Agree.call (choice_agree T here mine) ?_
  rintro c _ rfl
  cases c with
  | none => exact Agree.ret fun _ _ _ _ => stay
  | some _ => exact marked_agree T own

@[agree] theorem echo_agree {S : Bool} {p : event.PayloadId} (T : Twin n A o g l) (here : packets l p.val ≠ none) (mine : A p.val) :
    Agree Eq (scalar.host.TransitionState.echoed_choice S g p) (scalar.host.TransitionState.echoed_choice S l p) := by
  unfold scalar.host.TransitionState.echoed_choice
  cases S <;> walk

/-- A pause frame, a credit return or a stage notice. -/
def control : image.PacketKind → Bool
  | .Pfc _ | .CreditReturn _ | .StageNotify => true
  | _ => false

/-- If packet `p` is a pause, a credit return or a stage notice, then it has no path choice. -/
def Plain (g l : State) (p : event.PayloadId) : Prop := ∀ y, packets l p.val = some y → control y.descriptor.kind = true → picked g.spray p.val = none

end LocalProof
