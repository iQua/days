import Proof.Rendezvous.Tasks

/-! The bytes that a stage waits for, and that every wait names a stage of the collective. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open scenario.compile.rendezvous (Wait)

/-! ## Every wait names a stage of the collective -/

theorem first_mono (c : Config) (l : List Nat) (m : Nat) : first c l m ≤ first c l (m + 1) := by
  simp only [first, List.take_add_one, List.map_append, List.sum_append]; omega

theorem place_known {D : Exchange} {i k m : Nat} (h : D.place i = some (k, m)) :
    k < D.lines.length := by
  by_cases lt : i < D.stages.length
  · by_cases r : D.crosses D.stages[i].pos.rank D.stages[i].target = true
    · rw [place_some D i lt r] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact List.idxOf_lt_length_iff.2 (line_mem D i lt r)
    · rw [place_none D i lt (by simpa using r)] at h
      simp at h
  · simp [Exchange.place, List.getElem?_eq_none (Nat.le_of_not_lt lt)] at h

theorem place_inside {D : Exchange} {i : Nat} (lt : i < D.stages.length) (h : D.place i = none) :
    D.Known c (.message i) := by
  refine ⟨D.stages[i], List.getElem?_eq_getElem lt, ?_⟩
  by_cases r : D.crosses D.stages[i].pos.rank D.stages[i].target = true
  · rw [place_some D i lt r] at h; simp at h
  · simpa using r

theorem through_lt {s e j : Nat} (h : j ∈ through s e) : j < e := by
  simp only [through, List.mem_range'_1] at h; omega

theorem ackedOwn_known (c : Config) (D : Exchange) (i : Nat) (lt : i < D.stages.length) :
    ∀ a ∈ D.ackedOwn c i, D.Known c a := by
  intro a ha
  cases e : D.place i with
  | none =>
    simp only [Exchange.ackedOwn, Exchange.completion, e, List.mem_singleton] at ha
    exact ha ▸ place_inside lt e
  | some km =>
    obtain ⟨k, m⟩ := km
    simp only [Exchange.ackedOwn, Exchange.completion, e, completionNeeds, Needs.own,
      List.map_nil, List.append_nil, List.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact ⟨place_known e, Nat.lt_of_lt_of_le (through_lt hj) (first_le_total c _ _)⟩

theorem consumed_known (c : Config) (D : Exchange) (k e : Nat) (hk : k < D.lines.length)
    (he : e ≤ total c (D.sizes k)) :
    (∀ a ∈ (consumedNeeds c e).own k, D.Known c a) ∧
      ∀ a ∈ (consumedNeeds c e).incoming k, D.Known c a := by
  by_cases z : c.consumeNs = 0
  · constructor
    · simp [consumedNeeds, z, Needs.own]
    · intro a ha
      simp only [consumedNeeds, z, ↓reduceIte, Needs.incoming, List.map_nil, List.nil_append,
        List.mem_map] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      exact ⟨hk, Nat.lt_of_lt_of_le (through_lt hj) he⟩
  · constructor
    · intro a ha
      simp only [consumedNeeds, z, ↓reduceIte, Needs.own, List.map_nil, List.nil_append,
        List.mem_map] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      exact ⟨hk, Nat.lt_of_lt_of_le (through_lt hj) he⟩
    · simp [consumedNeeds, z, Needs.incoming]

theorem delivered_known (c : Config) (D : Exchange) (i : Nat) (lt : i < D.stages.length) :
    (∀ a ∈ D.deliveredOwn c i, D.Known c a) ∧ ∀ a ∈ D.deliveredIncoming c i, D.Known c a := by
  cases e : D.place i with
  | none =>
    simp only [Exchange.deliveredOwn, Exchange.deliveredIncoming, Exchange.delivery, e]
    exact ⟨by simp, by simpa using place_inside lt e⟩
  | some km =>
    obtain ⟨k, m⟩ := km
    simp only [Exchange.deliveredOwn, Exchange.deliveredIncoming, Exchange.delivery, e,
      deliveryNeeds]
    exact consumed_known c D k _ (place_known e) (first_le_total c _ _)

theorem gate_known (c : Config) (D : Exchange) (hd : Linked D) (i : Nat)
    (lt : i < D.stages.length) :
    (∀ a ∈ D.gateOwn c i, D.Known c a) ∧ ∀ a ∈ D.gateIncoming c i, D.Known c a := by
  have near := hd.known i lt
  constructor
  · intro a ha
    simp only [Exchange.gateOwn, List.mem_append, List.mem_flatMap] at ha
    rcases ha with ⟨p, hp, ha⟩ | ⟨p, hp, ha⟩
    · exact ackedOwn_known c D p (near p (List.mem_append_left _ hp)) a ha
    · exact (delivered_known c D p (near p (List.mem_append_right _ hp))).1 a ha
  · intro a ha
    simp only [Exchange.gateIncoming, List.mem_flatMap] at ha
    obtain ⟨p, hp, ha⟩ := ha
    exact (delivered_known c D p (near p (List.mem_append_right _ hp))).2 a ha

/-- A stage of a connection waits only for stages of the collective. -/
theorem task_known (c : Config) (D : Exchange) (hd : Linked D) (k : Nat) (t : Task)
    (hk : k < D.lines.length) (ht : t.index < total c (D.sizes k)) :
    (∀ a ∈ (D.task c k t).own, D.Known c a) ∧ ∀ a ∈ (D.task c k t).incoming, D.Known c a := by
  have run : ∀ {s e j}, j ∈ through s e → e ≤ t.index + 1 → j < total c (D.sizes k) :=
    fun hj he => by have := through_lt hj; omega
  cases t with
  | cts i =>
    have base := consumed_known c D k (i + 1 - c.slots) hk (by simp only [Task.index] at ht; omega)
    have none : (consumedNeeds c (i + 1 - c.slots)).messages = [] := by
      simp only [consumedNeeds]; by_cases z : c.consumeNs = 0 <;> simp [z]
    constructor <;> intro a ha
    · simp only [Exchange.task, Exchange.followed, needs, none, List.map_nil, List.flatMap_nil,
        List.append_nil] at ha
      exact base.1 a ha
    · simp only [Exchange.task, Exchange.followed, needs, none, List.map_nil, List.flatMap_nil,
        List.append_nil] at ha
      exact base.2 a ha
  | data i =>
    have who : ∀ x ∈ D.followed c k (.data i), x < D.stages.length := by
      intro x hx
      simp only [Exchange.followed, needs, List.mem_map, List.mem_eraseDups] at hx
      obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := hx
      exact holder_known (run hj (Nat.le_refl _))
    constructor <;> intro a ha <;>
      simp only [Exchange.task, List.mem_append, List.mem_flatMap] at ha
    · rcases ha with ha | ⟨x, hx, ha⟩
      · simp only [needs, Needs.own, List.map_nil, List.append_nil, List.mem_map] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        exact ⟨hk, run hj (by simp only [Task.index]; omega)⟩
      · exact (gate_known c D hd x (who x hx)).1 a ha
    · rcases ha with ha | ⟨x, hx, ha⟩
      · simp only [needs, Needs.incoming, List.map_nil, List.append_nil, List.mem_map] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        exact ⟨hk, run hj (by simp only [Task.index]; omega)⟩
      · exact (gate_known c D hd x (who x hx)).2 a ha
  | copy i =>
    constructor <;> intro a ha <;>
      simp only [Exchange.task, Exchange.followed, needs, Needs.own, Needs.incoming, List.map_nil,
        List.nil_append, List.flatMap_nil, List.append_nil, List.mem_map, List.mem_singleton] at ha
    · obtain ⟨j, hj, rfl⟩ := ha
      exact ⟨hk, run hj (by simp only [Task.index]; omega)⟩
    · obtain ⟨j, rfl, rfl⟩ := ha
      exact ⟨hk, ht⟩

/-! ## The sum -/

/-- The bytes of the stages that `v` names. -/
def load (c : Config) (D : Exchange) (v : List Wait) : Nat :=
  ((v.flatMap atomsOf).map (D.weight c)).sum

/-- A sum of bytes, or the refusal if it does not fit in 64 bits. -/
def Adds (r : Answer U64 Refused) (sum : Nat) : Prop :=
  match r with
  | .Ok v => v.val = sum
  | .Err .Bytes => 2 ^ 64 ≤ sum
  | .Err _ => False

theorem add_checked (a b : U64) :
    (∃ v, U64.checked_add a b = some v ∧ v.val = a.val + b.val) ∨
      (U64.checked_add a b = none ∧ 2 ^ 64 ≤ a.val + b.val) := by
  have := U64.checked_add_bv_spec a b
  cases e : U64.checked_add a b with
  | none => rw [e] at this; exact .inr ⟨rfl, by scalar_tac⟩
  | some v => rw [e] at this; exact .inl ⟨v, rfl, this.2.1⟩

theorem mul_checked (a b : U64) :
    (∃ v, U64.checked_mul a b = some v ∧ v.val = a.val * b.val) ∨
      (U64.checked_mul a b = none ∧ 2 ^ 64 ≤ a.val * b.val) := by
  have := U64.checked_mul_bv_spec a b
  cases e : U64.checked_mul a b with
  | none =>
    rw [e] at this
    have m : U64.max = 2 ^ 64 - 1 := by scalar_tac
    exact .inr ⟨rfl, by simp only [m] at this; omega⟩
  | some v => rw [e] at this; exact .inl ⟨v, rfl, this.2.1⟩

theorem chunk_bytes_loop_refines (sizes : List Nat) (c : Config) (chunks : Slice RChunk)
    (size : ∀ (j : Nat) (h : j < chunks.val.length), chunks.val[j].bytes.val = sizeOf c sizes j)
    (stop : U32) (total : U64) (i : U32) (hi : i.val < stop.val → stop.val ≤ chunks.val.length) :
    ∃ r, scenario.compile.rendezvous.chunk_bytes_loop chunks stop total i = ok r ∧
      Adds r (total.val + ((List.range' i.val (stop.val - i.val)).map (sizeOf c sizes)).sum) := by
  rw [scenario.compile.rendezvous.chunk_bytes_loop.eq_def]
  by_cases lt : i.val < stop.val
  · have lt' : i < stop := by scalar_tac
    have cv := cast_number i
    have inside := hi lt
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec chunks (UScalar.cast .Usize i)
      (by rw [cv, Slice.length]; omega))
    have xb : x.bytes.val = sizeOf c sizes i.val := by
      rw [← size i.val (by omega), xv]; simp only [cv]
    have span : List.range' i.val (stop.val - i.val) =
        i.val :: List.range' (i.val + 1) (stop.val - (i.val + 1)) := by
      rw [show stop.val - i.val = (stop.val - (i.val + 1)) + 1 by omega, List.range'_succ]
    rw [span, List.map_cons, List.sum_cons, ← xb]
    rcases add_checked total x.bytes with ⟨v, hv, vv⟩ | ⟨hv, over⟩
    · obtain ⟨j, hj, jv⟩ := success (U32.add_spec (x := i) (y := 1#u32) (by scalar_tac))
      simp at jv
      have dec : stop.val - j.val < stop.val - i.val := by omega
      obtain ⟨r, hr, rv⟩ := chunk_bytes_loop_refines sizes c chunks size stop v j
        (fun _ => inside)
      refine ⟨r, by simp only [lt', ↓reduceIte, lift, bind_ok, hx, hv, hj, hr], ?_⟩
      rwa [jv, vv, Nat.add_assoc] at rv
    · exact ⟨.Err .Bytes, by simp only [lt', ↓reduceIte, lift, bind_ok, hx, hv], by
        simp only [Adds]; omega⟩
  · have ge : ¬ i < stop := by scalar_tac
    refine ⟨.Ok total, by simp only [ge, ↓reduceIte], ?_⟩
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt lt)]
    simp [Adds]
termination_by stop.val - i.val
decreasing_by exact dec

theorem load_cons (c : Config) (D : Exchange) (w : Wait) (v : List Wait) :
    load c D (w :: v) = load c D [w] + load c D v := by simp [load]

/-- The bytes of one wait. -/
theorem wait_bytes_refines (c : RConfig) (D : Exchange) (p : RPlan)
    (hp : Planned (configOf c) D p) (ms : Slice RMessage) (hm : Describes D ms.val) (w : Wait)
    (proper : Proper w) (known : ∀ a ∈ atomsOf w, D.Known (configOf c) a) (total : U64) :
    ∃ r, scenario.compile.rendezvous.wait_bytes c p ms w total = ok r ∧
      Adds r (total.val + load (configOf c) D [w]) := by
  have finish : ∀ (more : U64) (sum : Nat), more.val = sum →
      ∃ r, (match U64.checked_add total more with
        | none => ok (core.result.Result.Err scenario.compile.rendezvous.Refusal.Bytes)
        | some total1 => ok (core.result.Result.Ok total1)) = ok r ∧ Adds r (total.val + sum) := by
    intro more sum e
    rcases add_checked total more with ⟨v, hv, vv⟩ | ⟨hv, over⟩
    · exact ⟨.Ok v, by simp only [hv], by simp only [Adds]; omega⟩
    · exact ⟨.Err .Bytes, by simp only [hv], by simp only [Adds]; omega⟩
  cases w with
  | Message i =>
    obtain ⟨s, hs, -⟩ := known (.message i.val) (by simp [atomsOf])
    have ld : i.val < D.stages.length := (List.getElem?_eq_some_iff.1 hs).1
    have lt : i.val < ms.val.length := by rw [hm.length]; exact ld
    have cv := cast_number i
    obtain ⟨m, hmm, mv⟩ := success (Slice.index_usize_spec ms (UScalar.cast .Usize i)
      (by rw [cv]; exact lt))
    have mb : m.bytes.val = load (configOf c) D [.Message i] := by
      have := (hm.message i.val lt ld).2.2.2.1
      have e : m = ms.val[i.val] := by rw [mv]; simp only [cv]
      rw [e, this]
      simp [load, atomsOf, Exchange.weight, List.getElem?_eq_getElem ld]
    obtain ⟨r, hr, ra⟩ := finish m.bytes _ mb
    exact ⟨r, by simp only [scenario.compile.rendezvous.wait_bytes, lift, bind_ok, hmm]; exact hr,
      ra⟩
  | Chunks t k f e =>
    simp only [Proper] at proper
    have sum : load (configOf c) D [.Chunks t k f e] =
        ((List.range' f.val (e.val - f.val)).map fun j =>
          (taskOf t j).bytes (configOf c) (D.sizes k.val)).sum := by
      simp [load, atomsOf, Exchange.weight, Function.comp_def]
    rw [sum]
    cases t with
    | Cts =>
      obtain ⟨n, hn, nv⟩ := success (U32.sub_spec (x := e) (y := f) (by scalar_tac))
      have nv' : (UScalar.cast .U64 n).val = e.val - f.val := by
        rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, ← nv.1]
        apply Nat.mod_eq_of_lt
        have := n.hBounds
        simp only [UScalarTy.U32_numBits_eq] at this
        omega
      have all : ((List.range' f.val (e.val - f.val)).map fun j =>
          (taskOf .Cts j).bytes (configOf c) (D.sizes k.val)).sum =
            c.cts_bytes.val * (e.val - f.val) := by
        simp [taskOf, Task.bytes, configOf, Nat.mul_comm]
      rw [all]
      rcases mul_checked c.cts_bytes (UScalar.cast .U64 n) with ⟨v, hv, vv⟩ | ⟨hv, over⟩
      · rw [nv'] at vv
        obtain ⟨r, hr, ra⟩ := finish v _ vv
        exact ⟨r, by simp only [scenario.compile.rendezvous.wait_bytes, lift, bind_ok, hn, hv];
                     exact hr, ra⟩
      · rw [nv'] at over
        exact ⟨.Err .Bytes, by simp only [scenario.compile.rendezvous.wait_bytes, lift, bind_ok, hn,
          hv], by simp only [Adds]; omega⟩
    | Data =>
      have cv := cast_number k
      obtain ⟨hk, hlast⟩ := known (.chunk k.val (.data (e.val - 1))) (by
        simp only [atomsOf, List.mem_map, List.mem_range'_1]
        exact ⟨e.val - 1, by omega, rfl⟩)
      simp only [Task.index] at hlast
      have lk : k.val < p.connections.val.length := by rw [hp.lined.count]; exact hk
      obtain ⟨line, hline, lv⟩ := success (alloc.vec.Vec.index_usize_spec p.connections
        (UScalar.cast .Usize k) (by rw [cv]; exact lk))
      have hc : line.chunks.val.map pairOf =
          cuts (configOf c) (D.pieces (D.line k.val)) := by
        have e : line = p.connections.val[k.val] := by rw [lv]; simp only [cv]
        rw [e]; exact (hp.lined.line k.val lk).2.2
      have len : line.chunks.val.length = RendezvousSpec.total (configOf c) (D.sizes k.val) := by
        have := congrArg List.length hc
        rwa [List.length_map, cuts_length, ← sizes_pieces] at this
      obtain ⟨r, hr, ra⟩ := chunk_bytes_loop_refines (D.sizes k.val) (configOf c)
        (alloc.vec.Vec.deref line.chunks) (by
          simp only [deref_val]
          exact fun j h => (chunk_get hc j h).2.1) e total f
        (fun _ => by rw [deref_val]; omega)
      exact ⟨r, by simp only [scenario.compile.rendezvous.wait_bytes, lift, bind_ok,
        alloc.vec.Vec.index_slice_index, hline, scenario.compile.rendezvous.chunk_bytes, hr], ra⟩
    | Copy =>
      have all : ((List.range' f.val (e.val - f.val)).map fun j =>
          (taskOf .Copy j).bytes (configOf c) (D.sizes k.val)).sum = 0 := by
        simp [taskOf, Task.bytes]
      rw [all]
      obtain ⟨r, hr, ra⟩ := finish 0#u64 0 rfl
      exact ⟨r, by simp only [scenario.compile.rendezvous.wait_bytes, lift, bind_ok]; exact hr, ra⟩

theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

theorem residual (T : Type) (e : Refused) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame Refused) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The bytes of a list of waits. -/
theorem inbound_bytes_loop_refines (c : RConfig) (D : Exchange) (p : RPlan)
    (hp : Planned (configOf c) D p) (ms : Slice RMessage) (hm : Describes D ms.val)
    (v : Slice Wait) (proper : ∀ w ∈ v.val, Proper w)
    (known : ∀ w ∈ v.val, ∀ a ∈ atomsOf w, D.Known (configOf c) a) (total : U64) (i : Usize) :
    ∃ r, scenario.compile.rendezvous.inbound_bytes_loop c p ms v total i = ok r ∧
      Adds r (total.val + load (configOf c) D (v.val.drop i.val)) := by
  rw [scenario.compile.rendezvous.inbound_bytes_loop.eq_def]
  by_cases lt : i.val < v.val.length
  · have lt' : i < Slice.len v := by scalar_tac
    obtain ⟨w, hw, wv⟩ := success (Slice.index_usize_spec v i lt)
    have cut : v.val.drop i.val = w :: v.val.drop (i.val + 1) := by
      rw [wv]; exact List.drop_eq_getElem_cons lt
    have mem : w ∈ v.val := by rw [wv]; exact List.getElem_mem lt
    obtain ⟨r, hr, ra⟩ := wait_bytes_refines c D p hp ms hm w (proper w mem) (known w mem) total
    rw [cut, load_cons]
    cases r with
    | Ok sum =>
      obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at jv
      have dec : v.val.length - j.val < v.val.length - i.val := by omega
      obtain ⟨q, hq, qa⟩ := inbound_bytes_loop_refines c D p hp ms hm v proper known sum j
      simp only [Adds] at ra
      refine ⟨q, by simp only [lt', ↓reduceIte, hw, bind_ok, hr,
        branch_ok, hj, hq], ?_⟩
      rwa [ra, jv, Nat.add_assoc] at qa
    | Err e =>
      refine ⟨.Err e, by simp only [lt', ↓reduceIte, hw, bind_ok, hr,
        branch_err, residual], ?_⟩
      cases e <;> simp only [Adds] at ra ⊢
      omega
  · have ge : ¬ i < Slice.len v := by scalar_tac
    refine ⟨.Ok total, by simp only [ge, ↓reduceIte], ?_⟩
    rw [List.drop_of_length_le (Nat.le_of_not_lt lt)]
    simp [Adds, load]
termination_by v.val.length - i.val
decreasing_by exact dec

/-- `inbound_bytes` is the sum of the bytes of the stages that the waits name. -/
theorem inbound_bytes_refines (c : RConfig) (D : Exchange) (p : RPlan)
    (hp : Planned (configOf c) D p) (ms : Slice RMessage) (hm : Describes D ms.val)
    (v : Slice Wait) (proper : ∀ w ∈ v.val, Proper w)
    (known : ∀ w ∈ v.val, ∀ a ∈ atomsOf w, D.Known (configOf c) a) :
    ∃ r, scenario.compile.rendezvous.inbound_bytes c p ms v = ok r ∧
      Adds r (load (configOf c) D v.val) := by
  obtain ⟨r, hr, ra⟩ := inbound_bytes_loop_refines c D p hp ms hm v proper known 0#u64 0#usize
  exact ⟨r, hr, by simpa using ra⟩

end RendezvousProof
