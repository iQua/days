import Proof.Collective.Chunk

/-! One ring stage's chunk, and how a lowered stage flow encodes a spec stage. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

abbrev Waits := scenario.compile.PredecessorKeys × scenario.compile.PredecessorKeys × U64
abbrev Stamp := scenario.compile.stages.Stamp
abbrev Flow := scenario.compile.FlowInput

private theorem word : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]

theorem chunk_bounds_spec (total n o : U64) (hn : 0 < n.val) (ho : o.val < n.val) :
    ∃ off b, scenario.compile.stages.collective_chunk_bounds total n o = ok (off, b) ∧
      (off.val, b.val) = block total.val n.val o.val := by
  obtain ⟨base, hbase, basev⟩ := UScalar.div_spec total (y := n) (by omega)
  have prod : o.val * base.val ≤ total.val := by
    rw [basev]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt ho)) (Nat.mul_div_le _ _)
  obtain ⟨off, hoff, offv⟩ := success (UScalar.mul_spec (x := o) (y := base) (by scalar_tac))
  obtain ⟨i, hi, iv⟩ := success (UScalar.add_spec (x := o) (y := 1#u64) (by scalar_tac))
  by_cases last : o.val + 1 = n.val
  · have : i = n := by apply UScalar.eq_of_val_eq; simp at iv; omega
    obtain ⟨b, hb, bv, _⟩ := success (UScalar.sub_spec (x := total) (y := off) (by omega))
    refine ⟨off, b, ?_, ?_⟩
    · simp [scenario.compile.stages.collective_chunk_bounds, hbase, hoff, hi, this, hb]
    · simp [block, last, offv, bv, basev]
  · have : i ≠ n := by intro h; apply last; rw [← h, iv]; simp
    refine ⟨off, base, ?_, ?_⟩
    · simp [scenario.compile.stages.collective_chunk_bounds, hbase, hoff, hi, this]
    · simp [block, last, offv, basev]

/-- The layout agrees with spec collective `C`: its channel count, each channel's ring, and every
ring orders the ranks. -/
structure Agrees (layout : Layout) (C : Collective) : Prop where
  channels : ∃ c, scenario.compile.stages.CollectiveLayout.channels layout = ok c ∧ c.val = C.c
  rings : ∀ k : Usize, k.val < C.c → ChannelIs layout k (C.rings.getD k.val []) C.n
  orders : ∀ k, k < C.c → orders C.n (C.rings.getD k [])

theorem ring_chunk_spec {semantic : Key} {layout : Layout} {S : U64} {pairs : List Nat}
    (hS : semantic.traffic.termination = .Bytes S)
    (hA : Agrees layout (specOf semantic S.val pairs)) (hn : semantic.flow_count.val ≤ 2 ^ 31)
    (sph : Phase) (hph : sph ∈ (algOf semantic.algorithm).phases)
    (k : Usize) (hk : k.val < (specOf semantic S.val pairs).c) (r : U32) (s : U64)
    (hr : r.val < semantic.flow_count.val) (hs1 : 1 ≤ s.val) (hs : s.val < semantic.flow_count.val)
    (hmsg : 1 < semantic.flow_count.val → 0 < message (specOf semantic S.val pairs)) :
    ∃ off b, scenario.compile.stages.ring_chunk semantic layout (phaseOf sph) k r s = ok (off, b) ∧
      (off.val, b.val) = slice (specOf semantic S.val pairs) k.val
        (owner ((specOf semantic S.val pairs).rings.getD k.val []) semantic.flow_count.val
          (algOf semantic.algorithm) sph r.val s.val) := by
  set C := specOf semantic S.val pairs
  have ho := hA.orders k.val hk
  obtain ⟨o, howner, ov⟩ := owner_spec semantic.algorithm sph semantic.flow_count r s
    (hA.rings k hk) ho hn hph hr hs1 hs
  have olt : o.val < semantic.flow_count.val := by
    rw [ov]; exact owner_lt ho _ sph hph hr hs1 hs
  have n0 : 0 < semantic.flow_count.val := by omega
  have chunkS : C.chunk = chunkOf semantic.chunk := rfl
  cases hc : semantic.chunk with
  | UniformFloor =>
    obtain ⟨c, hcount, cv⟩ := hA.channels
    have c0 : 0 < c.val := by
      rw [cv]; simp [C, Collective.c, Collective.rings]; split <;> simp_all
      exact List.length_pos_of_ne_nil (by assumption)
    have ccast : (UScalar.cast .U64 c).val = c.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; have := c.hBounds; simp [UScalar.max] at *
      cases System.Platform.numBits_eq <;> simp_all <;> omega
    have kcast : (UScalar.cast .U64 k).val = k.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; have := k.hBounds; simp [UScalar.max] at *
      cases System.Platform.numBits_eq <;> simp_all <;> omega
    obtain ⟨i1, hi1, i1v⟩ := UScalar.div_spec S (y := semantic.flow_count) (by omega)
    obtain ⟨m, hm, mv⟩ := UScalar.div_spec i1 (y := UScalar.cast .U64 c) (by omega)
    have hmv : m.val = uniform S.val semantic.flow_count.val C.c := by
      rw [mv, i1v, ccast, cv]; rfl
    have m1 : 1 ≤ m.val := by
      have h := hmsg (by omega)
      have hm' : message C = uniform S.val semantic.flow_count.val C.c := by
        cases ha : semantic.algorithm <;> simp [ha, algOf, Algorithm.phases] at hph <;>
          simp [message, C, specOf, ha, algOf, chunkOf, hc]
      rw [hm'] at h
      rw [hmv]; omega
    have inside := uniform_inside S.val semantic.flow_count.val C.c o.val k.val olt hk
    rw [← hmv, ← cv] at inside
    have lin : o.val * c.val + k.val ≤ S.val := by
      have := Nat.mul_le_mul_left (o.val * c.val + k.val) m1
      rw [Nat.mul_one] at this; omega
    obtain ⟨i2, hi2, i2v⟩ := success (UScalar.mul_spec (x := o) (y := UScalar.cast .U64 c) (by
      rw [ccast]; scalar_tac))
    obtain ⟨i4, hi4, i4v⟩ := success (UScalar.add_spec (x := i2) (y := UScalar.cast .U64 k) (by
      rw [i2v, ccast, kcast]; scalar_tac))
    obtain ⟨i5, hi5, i5v⟩ := success (UScalar.mul_spec (x := i4) (y := m) (by
      rw [i4v, i2v, ccast, kcast]; scalar_tac))
    refine ⟨i5, m, ?_, ?_⟩
    · simp [scenario.compile.stages.ring_chunk, total_bytes_eq semantic S hS, howner, hc, hcount,
        lift, hi1, hm, hi2, hi4, hi5]
    · rw [i5v, i4v, i2v, ccast, kcast, mv, i1v, ccast, ← ov]
      simp [slice, C, specOf, chunkOf, hc, uniform, cv]
  | EqualRemainderLast =>
    obtain ⟨off, b, hb, bv⟩ := chunk_bounds_spec S semantic.flow_count o n0 olt
    refine ⟨off, b, ?_, ?_⟩
    · simp [scenario.compile.stages.ring_chunk, total_bytes_eq semantic S hS, howner, hc, hb]
    · rw [bv, ← ov]; simp [slice, C, specOf, chunkOf, hc]
  | Seeded =>
    obtain ⟨off, b, hb, bv⟩ := chunk_bounds_spec S semantic.flow_count o n0 olt
    refine ⟨off, b, ?_, ?_⟩
    · simp [scenario.compile.stages.ring_chunk, total_bytes_eq semantic S hS, howner, hc, hb]
    · rw [bv, ← ov]; simp [slice, C, specOf, chunkOf, hc]

end CollectiveProof

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

/-- A Rust stage position names spec position `q`. -/
def PosIs (pos : scenario.compile.CollectiveStagePosition) (q : Position) : Prop :=
  pos.phase = phaseOf q.phase ∧ pos.channel.val = q.channel ∧ pos.rank.val = q.rank ∧
    pos.step.val = q.step

/-- A Rust stage key names position `q` of the stamped collective. -/
def KeyIs (stamp : Stamp) (key : scenario.compile.StageKey) (q : Position) : Prop :=
  ∃ pos, key = .Collective stamp.collective stamp.duplicate_ordinal (.Message pos) ∧ PosIs pos q

/-- The waits `w` that spec stage `st` resolves to: its rank's entry, a send and receipt, or just a receipt. -/
def WaitsAre {E : Type} (stamp : Stamp) (ent : Nat → core.result.Result Waits E) (st : Stage)
    (w : Waits) : Prop :=
  match st.waits with
  | .entry => ent st.pos.rank = .Ok w
  | .previous own inb b => ∃ k1 k2, w.1 = .One k1 ∧ w.2.1 = .One k2 ∧ KeyIs stamp k1 own ∧
      KeyIs stamp k2 inb ∧ w.2.2.val = b
  | .receipt inb b => ∃ k, w.1 = .None ∧ w.2.1 = .One k ∧ KeyIs stamp k inb ∧ w.2.2.val = b

/-- The image's channel policy of a message pattern. -/
def policyOf : Pattern → days_executor.image.CollectiveChannelPolicy
  | .ringNext => .RingNext
  | .channels => .Channels
  | .allPairs => .AllPairs
  | .pair => .Pair
  | .tree => .Tree
  | .recursive => .Recursive
  | .hierarchy => .Hierarchy
  | .broadcast => .Broadcast
  | .nvls => .Nvls

/-- Flow `f` is spec stage `st` of the key's collective `C`, declaring `S` bytes and waiting for
`w`: its key, endpoints, class, traffic and every stage field. -/
def Encodes (semantic : Key) (S : U64) (C : Collective) (stamp : Stamp) (st : Stage) (w : Waits)
    (f : Flow) : Prop :=
  ∃ pos off b, PosIs pos st.pos ∧ off.val = st.offset ∧ b.val = st.bytes ∧
    f = { key := .CollectiveStage stamp.collective stamp.duplicate_ordinal (.Message pos),
          source := semantic.sources.val[st.pos.rank]!,
          target := semantic.sources.val[st.target]!,
          priority := semantic.priority,
          traffic := { semantic.traffic with termination := .Bytes b },
          collective := some
            { collective_id := stamp.collective_id, algorithm := semantic.algorithm,
              group_size := stamp.group_size, declared_total_bytes := S, position := pos,
              chunk_policy := semantic.chunk, channel_policy := policyOf C.pattern,
              chunk_offset_bytes := off, chunk_bytes := b, «local» := w.1, inbound := w.2.1,
              inbound_predecessor_bytes := w.2.2, notify_delay_ns := none },
          compute := none }

/-- Appending the flows of `sts` to `flows` ends in `res`: each stage's flow in order, or the
first root whose entry refuses. -/
inductive Runs {E : Type} (semantic : Key) (S : U64) (C : Collective) (stamp : Stamp)
    (ent : Nat → core.result.Result Waits E) :
    List Stage → List Flow → core.result.Result (List Flow) E → Prop
  | nil (flows : List Flow) : Runs semantic S C stamp ent [] flows (.Ok flows)
  | push (st : Stage) (rest : List Stage) (flows : List Flow) (w : Waits) (f : Flow)
      (res : core.result.Result (List Flow) E) :
      WaitsAre stamp ent st w → Encodes semantic S C stamp st w f →
      Runs semantic S C stamp ent rest (flows ++ [f]) res →
      Runs semantic S C stamp ent (st :: rest) flows res
  | refuse (st : Stage) (rest : List Stage) (flows : List Flow) (e : E) :
      st.waits = .entry → ent st.pos.rank = .Err e →
      Runs semantic S C stamp ent (st :: rest) flows (.Err e)

section Runs

variable {E : Type} {semantic : Key} {S : U64} {C : Collective} {stamp : Stamp}
  {ent : Nat → core.result.Result Waits E}

theorem Runs.append_ok {l1 l2 : List Stage} {xs ys : List Flow}
    {res : core.result.Result (List Flow) E}
    (h1 : Runs semantic S C stamp ent l1 xs (.Ok ys)) (h2 : Runs semantic S C stamp ent l2 ys res) :
    Runs semantic S C stamp ent (l1 ++ l2) xs res := by
  generalize hr : (core.result.Result.Ok ys : core.result.Result (List Flow) E) = r at h1
  induction h1 with
  | nil flows => cases hr; exact h2
  | push st rest flows w f res' hw he _ ih => exact .push st _ flows w f res hw he (ih hr)
  | refuse => cases hr

theorem Runs.append_err {l1 l2 : List Stage} {xs : List Flow} {e : E}
    (h1 : Runs semantic S C stamp ent l1 xs (.Err e)) :
    Runs semantic S C stamp ent (l1 ++ l2) xs (.Err e) := by
  generalize hr : (core.result.Result.Err e : core.result.Result (List Flow) E) = r at h1
  induction h1 with
  | nil flows => cases hr
  | push st rest flows w f res' hw he _ ih => exact .push st _ flows w f _ hw he (ih hr)
  | refuse st rest flows e2 hs he => cases hr; exact .refuse st _ flows _ hs he

/-- Every flow a run appends is in the result, and only those. -/
theorem Runs.length {l : List Stage} {xs ys : List Flow}
    (h : Runs semantic S C stamp ent l xs (.Ok ys)) : ys.length = xs.length + l.length := by
  generalize hr : (core.result.Result.Ok ys : core.result.Result (List Flow) E) = r at h
  induction h with
  | nil flows => cases hr; simp
  | push st rest flows w f res' _ _ _ ih => have := ih hr; simp at this ⊢; omega
  | refuse => cases hr

end Runs

/-- The Rust result's list. -/
def vals {E : Type} : core.result.Result (alloc.vec.Vec Flow) E → core.result.Result (List Flow) E
  | .Ok v => .Ok v.val
  | .Err e => .Err e

end CollectiveProof
