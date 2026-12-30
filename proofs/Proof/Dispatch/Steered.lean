import Proof.PacketStore.Basic
import Proof.Spray.Path

/-! # The sprayer's table of flows

`spray_commit_injection` draws the path of a packet from the entry of its flow and from
the flow's cache of the current epoch. `Steered` says what the run keeps of them: each
entry has the switches, the key and the flag of the image's flow, and in the mode
`Permute` or `Ecmp` its cache holds the parameters of its epoch. So every number that is
drawn is the one of the specification (`SprayProof.select_random_refines`,
`select_permute_refines`, `select_ecmp_refines`). -/

namespace DispatchProof.Completion

open Aeneas Aeneas.Std Result RustTime

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← m; f a) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => cases e; simp at h
  | div => simp at h

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- A static neighbour may have a route in the image. It needs no draw. -/
def usesPaths (f : spray.SprayFlowState) : Bool := f.src_slot != f.dst_slot

/-- Configuration and the two directions' hash inputs stay fixed across
both a draw and a PLB move. Counters and the current label can change. -/
def labelInputs (f : spray.SprayFlowState) : Option (plb.PlbConfig × U64 × U64 × U64) :=
  f.plb.map fun x => (x.config, x.src_host, x.dst_host, x.feedback_key)

def aim (f : spray.SprayFlowState) :=
  (usesPaths f, labelInputs f, f.flow_key, f.src_slot, f.dst_slot)

theorem aim_fields {f g : spray.SprayFlowState} (h : aim f = aim g) :
    usesPaths f = usesPaths g ∧ f.flow_key = g.flow_key ∧
      f.src_slot = g.src_slot ∧ f.dst_slot = g.dst_slot := by
  simp only [aim, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.2⟩

/-- The number of paths between the two hosts of a flow, as the shipped code computes it. -/
def ways (plan : spray.SprayImage) (f : spray.SprayFlowState) : Result U32 := do
  let src ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) plan.fabric.host_switch (UScalar.cast .Usize f.src_slot)
  let dst ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) plan.fabric.host_switch (UScalar.cast .Usize f.dst_slot)
  spray.candidate_count plan.fabric.kind plan.fabric.param_a plan.fabric.param_b src dst

/-- The flow `f` permutes the numbers below `m`: the paths in the mode `Permute`, the entropy values in the mode `Ecmp`. -/
def Permutes (plan : spray.SprayImage) (f : spray.SprayFlowState) (m : U32) : Prop :=
  (plan.config.mode = .Permute ∧ ways plan f = ok m) ∨ (plan.config.mode = .Ecmp ∧ m = plan.config.entropy_count)

/-- **The sprayer's table is that of the image**, but for the counters, the feedback and the caches. -/
def Steered (x : scalar.TransitionState) : Prop :=
  ∀ plan runtime, x.image.spray = some plan → x.spray = some runtime →
    ∃ flows caches, runtime.flows = .Dense flows caches ∧ caches.val.length = flows.val.length ∧
      flows.val.map aim = plan.flows.val.map aim ∧
      ∀ (i : Nat) f c m, flows.val[i]? = some f → caches.val[i]? = some c → Permutes plan f m →
        SprayProof.CacheValid x.image.seed.val f.flow_key.val m.val c

theorem Steered.of {x y : scalar.TransitionState} (net : y.image = x.image) (same : y.spray = x.spray)
    (before : Steered x) : Steered y := by
  intro plan runtime is has
  rw [net] at is ⊢
  exact before plan runtime is (same ▸ has)

/-- A state whose sprayer has the same flows. -/
theorem Steered.kept {x y : scalar.TransitionState} (net : y.image = x.image)
    (same : y.spray.map (·.flows) = x.spray.map (·.flows)) (before : Steered x) : Steered y := by
  intro plan runtime is has
  rw [has, Option.map_some] at same
  obtain ⟨runtime', has', eq⟩ := Option.map_eq_some_iff.mp same.symm
  rw [net] at is ⊢
  rw [← eq]
  exact before plan runtime' is has'

/-- **What the shipped code borrows for one flow, and what it writes back.** -/
theorem flow_borrowed {flows : alloc.vec.Vec spray.SprayFlowState} {caches : alloc.vec.Vec spray.SprayEpochCache}
    {flow : event.FlowId} {o back} (size : caches.val.length = flows.val.length)
    (run : scalar.SprayFlowStore.flow_mut (.Dense flows caches) flow = ok (o, back)) :
    (o = none ∧ flows.val[(UScalar.cast .Usize flow).val]? = none ∧ back none = .Dense flows caches) ∨
    ∃ f c, o = some (f, c) ∧ flows.val[(UScalar.cast .Usize flow).val]? = some f ∧
      caches.val[(UScalar.cast .Usize flow).val]? = some c ∧
      ∀ f' c', ∃ flows' caches', back (some (f', c')) = .Dense flows' caches' ∧
        flows'.val = flows.val.set (UScalar.cast .Usize flow).val f' ∧
        caches'.val = caches.val.set (UScalar.cast .Usize flow).val c' := by
  simp only [scalar.SprayFlowStore.flow_mut, lift, bind_ok] at run
  by_cases inside : (UScalar.cast .Usize flow).val < flows.val.length
  · have less : UScalar.cast .Usize flow < alloc.vec.Vec.len flows := by simpa [UScalar.lt_equiv] using inside
    have less' : UScalar.cast .Usize flow < alloc.vec.Vec.len caches := by simpa [UScalar.lt_equiv, size] using inside
    rw [ite_eq_left less, ite_eq_left less'] at run
    have inside' : (UScalar.cast .Usize flow).val < caches.val.length := size ▸ inside
    simp only [StoreProof.vindex_mut _ _ inside, StoreProof.vindex_mut _ _ inside', bind_ok] at run
    cases same run
    exact .inr ⟨_, _, rfl, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem inside', fun f' c' =>
      ⟨_, _, rfl, by simp, by simp⟩⟩
  · have more : ¬UScalar.cast .Usize flow < alloc.vec.Vec.len flows := by simpa [UScalar.lt_equiv] using inside
    rw [ite_eq_right more] at run
    cases same run
    exact .inl ⟨rfl, List.getElem?_eq_none (Nat.not_lt.mp inside), rfl⟩

/-- **Writing back one flow keeps the table**, if the entry keeps its aim and the cache is one of its epoch. -/
theorem Steered.wrote {x y : scalar.TransitionState} {plan : spray.SprayImage} {runtime runtime' : scalar.SprayRuntime}
    {flows caches} {flow : event.FlowId} {f f' : spray.SprayFlowState} {c c' : spray.SprayEpochCache}
    (before : Steered x) (is : x.image.spray = some plan) (has : x.spray = some runtime) (dense : runtime.flows = .Dense flows caches)
    (net : y.image = x.image) (has' : y.spray = some runtime')
    (put : ∃ flows' caches', runtime'.flows = .Dense flows' caches' ∧
      flows'.val = flows.val.set (UScalar.cast .Usize flow).val f' ∧ caches'.val = caches.val.set (UScalar.cast .Usize flow).val c')
    (atF : flows.val[(UScalar.cast .Usize flow).val]? = some f) (atC : caches.val[(UScalar.cast .Usize flow).val]? = some c)
    (same' : aim f' = aim f)
    (valid : ∀ m, Permutes plan f m → SprayProof.CacheValid x.image.seed.val f.flow_key.val m.val c') :
    Steered y := by
  obtain ⟨fs, cs, dense', size, aims, cached⟩ := before plan runtime is has
  obtain ⟨rfl, rfl⟩ : flows = fs ∧ caches = cs := by simpa using dense.symm.trans dense'
  obtain ⟨flows', caches', dense2, flows'', caches''⟩ := put
  have inF := (List.getElem?_eq_some_iff.mp atF).1
  have inC := (List.getElem?_eq_some_iff.mp atC).1
  intro plan' rt' is' eq'
  rw [net] at is' ⊢
  obtain rfl := Option.some.inj (is.symm.trans is')
  obtain rfl := Option.some.inj (has'.symm.trans eq')
  refine ⟨flows', caches', dense2, by rw [caches'', flows'', List.length_set, List.length_set, size], ?_, ?_⟩
  · rw [flows'', List.map_set, same', ← aims]
    refine List.ext_getElem? fun j => ?_
    by_cases eq : (UScalar.cast .Usize flow).val = j
    · subst eq
      rw [List.getElem?_set_self (by simpa using inF), List.getElem?_map, atF]; rfl
    · rw [List.getElem?_set_ne eq]
  · intro i f1 c1 m1 at1 at2 count
    rw [flows''] at at1
    rw [caches''] at at2
    by_cases eq : (UScalar.cast .Usize flow).val = i
    · subst eq
      rw [List.getElem?_set_self inF] at at1
      rw [List.getElem?_set_self inC] at at2
      obtain rfl := Option.some.inj at1
      obtain rfl := Option.some.inj at2
      obtain ⟨_, key, src, dst⟩ := aim_fields same'
      have : ways plan f' = ways plan f := by unfold ways; rw [src, dst]
      rw [key]
      exact valid m1 (by unfold Permutes at count ⊢; rwa [this] at count)
    · rw [List.getElem?_set_ne eq] at at1 at2
      exact cached i f1 c1 m1 at1 at2 count

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **A congestion note keeps the table.** It writes only the feedback of one flow. -/
theorem Steered.noted {SPRAY : Bool} {x y : scalar.TransitionState} {packet : image.PacketDescriptor} {a : event.Event}
    (before : Steered x) (run : scalar.host.TransitionState.note_marked_choice SPRAY x packet a = ok (.Ok (), y)) : Steered y := by
  unfold scalar.host.TransitionState.note_marked_choice at run
  split at run
  case isFalse => cases same run; exact before
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => cases same run; exact before
  | some choice =>
  dsimp only at run
  unfold scalar.TransitionState.spray_record_marked_feedback at run
  split at run
  case h_1 => cases same run; exact before
  rename_i plan is
  obtain ⟨b, _, run⟩ := bound run
  split at run
  case isTrue => cases same run; exact before
  split at run
  case h_1 => cases same run; exact before
  rename_i rt has
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  obtain ⟨flows, caches, dense, size, _, cached⟩ := before plan rt is has
  rw [dense] at lent
  obtain ⟨rfl, _, back'⟩ | ⟨f, c, rfl, atF, atC, put⟩ := flow_borrowed size lent
  · cases same run
    refine Steered.kept (x := x) rfl ?_ before
    change some (back none) = Option.map _ x.spray
    rw [has, back', ← dense]; rfl
  have write := fun f' (same' : aim f' = aim f) (rt' : scalar.SprayRuntime) (eq : rt'.flows = back (some (f', c))) =>
    before.wrote (y := { x with spray := some rt' }) is has dense rfl rfl
      (by rw [eq]; exact put f' c) atF atC same' (fun m count => cached _ f c m atF atC count)
  simp only [uncurry, spray.SprayFlowState.routed, bind_ok] at run
  split at run
  case isFalse => cases same run; exact write f rfl _ rfl
  obtain ⟨⟨o1, back1⟩, _, run⟩ := bound run
  cases o1 with
  | none => cases same run
  | some fb =>
  dsimp only [uncurry] at run
  obtain ⟨⟨b1, fb1⟩, _, run⟩ := bound run
  dsimp only [uncurry] at run
  split at run
  · cases same run; exact write { f with feedback := back1 (some fb1) } rfl _ rfl
  · cases same run

end DispatchProof.Completion
