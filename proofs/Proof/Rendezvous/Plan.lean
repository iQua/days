import Proof.Rendezvous.Waits

/-! The table, the number of stages, and the chunks of every connection. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec

abbrev RMessage := scenario.compile.rendezvous.Message
abbrev RChunk := scenario.compile.rendezvous.Chunk
abbrev RLine := scenario.compile.rendezvous.Connection
abbrev RPlace := scenario.compile.rendezvous.Place
abbrev RPlan := scenario.compile.rendezvous.Plan

/-! ## The table -/

/-- The configuration that the keys of the table ask for. -/
def asked (slots chunkBytes ctsBytes ctsPriority consumeNs : Option U64) : Config :=
  { slots := (slots.map (·.val)).getD Config.default.slots
    chunkBytes := (chunkBytes.map (·.val)).getD Config.default.chunkBytes
    ctsBytes := (ctsBytes.map (·.val)).getD Config.default.ctsBytes
    ctsPriority := ctsPriority.map (·.val)
    consumeNs := (consumeNs.map (·.val)).getD Config.default.consumeNs }

theorem unwrap_val (o : Option U64) (d : U64) :
    (core.option.Option.unwrap_or o d).val = (o.map (·.val)).getD d.val := by cases o <;> rfl

/-- The first invalid field, including when several fields are out of range. -/
def BadSetting (c : Config) : Refused → Prop
  | .Slots => c.slots = 0 ∨ maxSlots < c.slots
  | .ChunkBytes => 1 ≤ c.slots ∧ c.slots ≤ maxSlots ∧ c.chunkBytes = 0
  | .CtsBytes => 1 ≤ c.slots ∧ c.slots ≤ maxSlots ∧ 1 ≤ c.chunkBytes ∧ c.ctsBytes = 0
  | .Priority => 1 ≤ c.slots ∧ c.slots ≤ maxSlots ∧ 1 ≤ c.chunkBytes ∧ 1 ≤ c.ctsBytes ∧
      7 < c.ctsPriority.getD 0
  | _ => False

/-- The table is accepted exactly if the specification has it valid, with the values of the
specification; else the refusal names the first key that is out of its range. -/
theorem settings_refines (slots chunkBytes ctsBytes ctsPriority consumeNs : Option U64) :
    ∃ r, scenario.compile.rendezvous.settings slots chunkBytes ctsBytes ctsPriority consumeNs =
        ok r ∧
      let c := asked slots chunkBytes ctsBytes ctsPriority consumeNs
      match r with
      | .Ok v => c.valid ∧ configOf v = c
      | .Err e => BadSetting c e := by
  have hs := unwrap_val slots 4#u64
  have hb := unwrap_val chunkBytes 1048576#u64
  have ht := unwrap_val ctsBytes 64#u64
  have hc := unwrap_val consumeNs 0#u64
  generalize es : core.option.Option.unwrap_or slots 4#u64 = s at hs
  generalize eb : core.option.Option.unwrap_or chunkBytes 1048576#u64 = b at hb
  generalize et : core.option.Option.unwrap_or ctsBytes 64#u64 = t at ht
  generalize ec : core.option.Option.unwrap_or consumeNs 0#u64 = n at hc
  simp only [scenario.compile.rendezvous.settings, lift, bind_ok, es, eb, et, ec, asked]
  have ds : (4#u64).val = Config.default.slots := rfl
  have db : (1048576#u64).val = Config.default.chunkBytes := rfl
  have dt : (64#u64).val = Config.default.ctsBytes := rfl
  have dc : (0#u64).val = Config.default.consumeNs := rfl
  rw [ds] at hs; rw [db] at hb; rw [dt] at ht; rw [dc] at hc
  rw [← hs, ← hb, ← ht, ← hc]
  have most : maxSlots = 32 := rfl
  have bs := b.hBounds
  have bt := t.hBounds
  have bn := n.hBounds
  simp only [UScalarTy.U64_numBits_eq] at bs bt bn
  have zero : ∀ x : U64, x = 0#u64 ↔ x.val = 0 := fun x => by
    rw [UScalar.eq_equiv]; rfl
  have big : ∀ x : U64, x > scenario.compile.rendezvous.MAX_SLOTS ↔ 32 < x.val := fun x => by
    simp only [scenario.compile.rendezvous.MAX_SLOTS]; scalar_tac
  have high : ∀ x : U64, x > scenario.compile.rendezvous.MAX_PRIORITY ↔ 7 < x.val := fun x => by
    simp only [scenario.compile.rendezvous.MAX_PRIORITY]; scalar_tac
  by_cases s0 : s = 0#u64
  · exact ⟨.Err .Slots, by simp only [s0, ↓reduceIte], Or.inl ((zero s).1 s0)⟩
  by_cases s1 : s > scenario.compile.rendezvous.MAX_SLOTS
  · exact ⟨.Err .Slots, by simp only [s0, s1, ↓reduceIte], Or.inr ((big s).1 s1)⟩
  have lo := Nat.pos_of_ne_zero ((zero s).not.1 s0)
  have hi := Nat.le_of_not_gt ((big s).not.1 s1)
  by_cases b0 : b = 0#u64
  · exact ⟨.Err .ChunkBytes, by simp only [s0, s1, b0, ↓reduceIte],
      lo, hi, (zero b).1 b0⟩
  have chunk := Nat.pos_of_ne_zero ((zero b).not.1 b0)
  by_cases t0 : t = 0#u64
  · exact ⟨.Err .CtsBytes, by simp only [s0, s1, b0, t0, ↓reduceIte],
      lo, hi, chunk, (zero t).1 t0⟩
  have grant := Nat.pos_of_ne_zero ((zero t).not.1 t0)
  have sv : (UScalar.cast .U32 s).val = s.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  cases ctsPriority with
  | none =>
    refine ⟨.Ok ⟨UScalar.cast .U32 s, b, t, none, n⟩, by simp only [s0, s1, b0, t0, ↓reduceIte],
      ?_, ?_⟩
    · simp only [Config.valid, Bool.and_eq_true, decide_eq_true_eq, Option.map_none,
        Option.getD_none]; omega
    · simp [configOf, sv]
  | some p =>
    by_cases p1 : p > scenario.compile.rendezvous.MAX_PRIORITY
    · exact ⟨.Err .Priority, by simp only [s0, s1, b0, t0, p1, ↓reduceIte],
        lo, hi, chunk, grant, by simpa using (high p).1 p1⟩
    · have p1' := (high p).not.1 p1
      have pv : (UScalar.cast .U8 p).val = p.val := by
        rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨.Ok ⟨UScalar.cast .U32 s, b, t, some (UScalar.cast .U8 p), n⟩,
        by simp only [s0, s1, b0, t0, p1, ↓reduceIte], ?_, ?_⟩
      · simp only [Config.valid, Bool.and_eq_true, decide_eq_true_eq, Option.map_some,
        Option.getD_some]; omega
      · simp [configOf, sv, pv]

theorem cts_priority_refines (c : RConfig) (data : U8) :
    ∃ r, scenario.compile.rendezvous.cts_priority c data = ok r ∧
      r.val = (configOf c).priority data.val := by
  refine ⟨_, rfl, ?_⟩
  cases h : c.cts_priority <;> simp [core.option.Option.unwrap_or, configOf, Config.priority, h]

/-! ## The number of stages -/

/-- The messages in Rust are those of `D`. -/
structure Describes (D : Exchange) (ms : List RMessage) : Prop where
  length : ms.length = D.stages.length
  message : ∀ (i : Nat) (h : i < ms.length) (h' : i < D.stages.length),
    ms[i].channel.val = D.stages[i].pos.channel ∧ ms[i].source.val = D.stages[i].pos.rank ∧
    ms[i].target.val = D.stages[i].target ∧ ms[i].bytes.val = D.stages[i].bytes ∧
    ms[i].routed = D.crosses D.stages[i].pos.rank D.stages[i].target ∧
    ms[i].entry = D.entry i ∧ ms[i].local.val.map (·.val) = D.acked i ∧
    ms[i].inbound.val.map (·.val) = D.delivered i

theorem chunk_count_refines (c : Config) (size bytes : U64) (h : size.val = c.chunkBytes)
    (pos : 0 < c.chunkBytes) :
    ∃ r, scenario.compile.rendezvous.chunk_count size bytes = ok r ∧
      r.val = chunkCount c bytes.val := by
  have nz : size.val ≠ 0 := by omega
  obtain ⟨q, hq, qv⟩ := UScalar.div_spec bytes nz
  obtain ⟨m, hm, mv⟩ := success (UScalar.rem_spec bytes nz)
  have qv' : q.val = bytes.val / size.val := qv
  have mv' : m.val = bytes.val % size.val := mv
  have parts := Nat.div_add_mod bytes.val size.val
  have low := Nat.mod_lt bytes.val (show 0 < size.val by omega)
  have bound := bytes.hBounds
  simp only [UScalarTy.U64_numBits_eq] at bound
  rw [← qv', ← mv'] at parts
  rw [← mv'] at low
  by_cases z : m = 0#u64
  · have z' : m.val = 0 := by simp [z]
    refine ⟨q, by simp only [scenario.compile.rendezvous.chunk_count, hq, hm, bind_ok, z,
      ↓reduceIte], ?_⟩
    simp only [chunkCount, ← h]
    symm
    apply Nat.div_eq_of_lt_le <;> · rw [Nat.mul_comm]; first | omega | (rw [Nat.mul_add]; omega)
  · have z' : m.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by simpa using e))
    have small : 2 * q.val ≤ size.val * q.val := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨r, hr, rv⟩ := success (U64.add_spec (x := q) (y := 1#u64) (by scalar_tac))
    simp at rv
    refine ⟨r, by simp only [scenario.compile.rendezvous.chunk_count, hq, hm, bind_ok, z,
      ↓reduceIte, hr], ?_⟩
    simp only [chunkCount, ← h, rv]
    symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm, Nat.mul_add]; omega
    · rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add]; omega

theorem flowCount_snoc (c : Config) (D : Exchange) (i : Nat) (h : i < D.stages.length) :
    flowCount c D.crosses (D.stages.take (i + 1)) = flowCount c D.crosses (D.stages.take i) +
      if D.crosses D.stages[i].pos.rank D.stages[i].target then
        (if c.consumeNs = 0 then 2 else 3) * chunkCount c D.stages[i].bytes else 1 := by
  simp only [take_snoc D i h, flowCount, List.partition_eq_filter_filter, List.filter_append,
    List.length_append, List.map_append, List.sum_append, Nat.mul_add]
  by_cases r : D.crosses D.stages[i].pos.rank D.stages[i].target = true <;> simp [r] <;> omega

theorem flowCount_mono (c : Config) (D : Exchange) (i : Nat) :
    flowCount c D.crosses (D.stages.take i) ≤ flowCount c D.crosses D.stages := by
  have more : ∀ (l r : List CollectiveSpec.Stage), flowCount c D.crosses l ≤
      flowCount c D.crosses (l ++ r) := by
    intro l r
    simp only [flowCount, List.partition_eq_filter_filter, List.filter_append, List.length_append,
      List.map_append, List.sum_append, Nat.mul_add]
    omega
  have := more (D.stages.take i) (D.stages.drop i)
  rwa [List.take_append_drop] at this

/-- What `stage_count` answers. -/
def Counted (c : Config) (D : Exchange) : Answer U32 Refused → Prop
  | .Ok n => (D.stages.any fun s => D.crosses s.pos.rank s.target) = true ∧
      n.val = flowCount c D.crosses D.stages ∧ flowCount c D.crosses D.stages < 2 ^ 32
  | .Err .Local => (D.stages.any fun s => D.crosses s.pos.rank s.target) = false
  | .Err .Count => 2 ^ 32 ≤ flowCount c D.crosses D.stages
  | .Err _ => False

private theorem limit : (UScalar.cast .U64 core.num.U32.MAX).val = 4294967295 := by
  simp [UScalar.cast_val_eq, core.num.U32.MAX, U32.rMax]

theorem stage_count_loop_refines (c : Config) (D : Exchange) (size : U64)
    (hs : size.val = c.chunkBytes) (pos : 0 < c.chunkBytes) (ms : Slice RMessage)
    (hm : Describes D ms.val) (tasks : U64)
    (ht : tasks.val = if c.consumeNs = 0 then 2 else 3) (total : U64) (routed : Bool) (i : Usize)
    (hi : i.val ≤ ms.val.length)
    (tv : total.val = flowCount c D.crosses (D.stages.take i.val)) (room : total.val < 2 ^ 32)
    (rv : routed = (D.stages.take i.val).any fun s => D.crosses s.pos.rank s.target) :
    ∃ r, scenario.compile.rendezvous.stage_count_loop size ms tasks total routed i = ok r ∧
      Counted c D r := by
  rw [scenario.compile.rendezvous.stage_count_loop.eq_def]
  have t3 : tasks.val ≤ 3 := by rw [ht]; split <;> omega
  have t2 : 2 ≤ tasks.val := by rw [ht]; split <;> omega
  by_cases lt : i.val < ms.val.length
  · have lt' : i < Slice.len ms := by scalar_tac
    have ld : i.val < D.stages.length := hm.length ▸ lt
    obtain ⟨m, hmsg, mv⟩ := success (Slice.index_usize_spec ms i lt)
    obtain ⟨-, -, -, bytes, route, -, -, -⟩ := hm.message i.val lt ld
    rw [← mv] at bytes route
    obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp at jv
    have dec : ms.val.length - j.val < ms.val.length - i.val := by omega
    have snoc := flowCount_snoc c D i.val ld
    have mono := flowCount_mono c D (i.val + 1)
    have any : (D.stages.take (i.val + 1)).any (fun s => D.crosses s.pos.rank s.target) =
        (routed || m.routed) := by
      rw [take_snoc D i.val ld, List.any_append, rv, route]; simp
    by_cases r : m.routed = true
    · rw [← route, r] at snoc
      simp only [↓reduceIte] at snoc
      rw [← bytes, ← ht, ← tv] at snoc
      obtain ⟨n, hn, nv⟩ := chunk_count_refines c size m.bytes hs pos
      rw [← nv] at snoc
      by_cases big : n.val ≤ 4294967295
      · have big' : ¬ n > UScalar.cast .U64 core.num.U32.MAX := by
          intro g; have := (UScalar.lt_equiv _ _).1 g; rw [limit] at this; omega
        have prod : tasks.val * n.val ≤ 3 * 4294967295 := Nat.mul_le_mul t3 big
        obtain ⟨p, hp, pv⟩ := success (U64.mul_spec (x := tasks) (y := n) (by scalar_tac))
        obtain ⟨t, htt, ttv⟩ := success (U64.add_spec (x := total) (y := p) (by scalar_tac))
        have pv' : p.val = tasks.val * n.val := pv
        have ttv' : t.val = total.val + p.val := ttv
        by_cases over : t.val ≤ 4294967295
        · have over' : ¬ t > UScalar.cast .U64 core.num.U32.MAX := by
            intro g; have := (UScalar.lt_equiv _ _).1 g; rw [limit] at this; omega
          obtain ⟨a, ha, av⟩ := stage_count_loop_refines c D size hs pos ms hm tasks ht t true j
            (by omega) (by rw [jv, snoc]; omega) (by omega) (by rw [jv, any, r]; simp)
          exact ⟨a, by simp only [lt', ↓reduceIte, hmsg, bind_ok, r, hn, lift, big', hp, htt,
            over', hj, ha], av⟩
        · have over' : t > UScalar.cast .U64 core.num.U32.MAX :=
            (UScalar.lt_equiv _ _).2 (by rw [limit]; omega)
          exact ⟨.Err .Count, by simp only [lt', ↓reduceIte, hmsg, bind_ok, r, hn, lift, big', hp, htt,
            over'], by simp only [Counted]; omega⟩
      · have big' : n > UScalar.cast .U64 core.num.U32.MAX :=
          (UScalar.lt_equiv _ _).2 (by rw [limit]; omega)
        have prod : 2 * n.val ≤ tasks.val * n.val := Nat.mul_le_mul_right _ t2
        exact ⟨.Err .Count, by simp only [lt', ↓reduceIte, hmsg, bind_ok, r, hn, lift, big'],
          by simp only [Counted]; omega⟩
    · have r' : m.routed = false := by simpa using r
      rw [← route, r'] at snoc
      simp only [Bool.false_eq_true, ↓reduceIte] at snoc
      obtain ⟨t, htt, ttv⟩ := success (U64.add_spec (x := total) (y := 1#u64) (by scalar_tac))
      simp at ttv
      by_cases over : t.val ≤ 4294967295
      · have over' : ¬ t > UScalar.cast .U64 core.num.U32.MAX := by
          intro g; have := (UScalar.lt_equiv _ _).1 g; rw [limit] at this; omega
        obtain ⟨a, ha, av⟩ := stage_count_loop_refines c D size hs pos ms hm tasks ht t routed j
          (by omega) (by rw [jv, snoc]; omega) (by omega) (by rw [jv, any, r']; simp)
        exact ⟨a, by simp only [lt', ↓reduceIte, hmsg, bind_ok, r', Bool.false_eq_true, lift, htt,
          over', hj, ha], av⟩
      · have over' : t > UScalar.cast .U64 core.num.U32.MAX :=
          (UScalar.lt_equiv _ _).2 (by rw [limit]; omega)
        exact ⟨.Err .Count, by simp only [lt', ↓reduceIte, hmsg, bind_ok, r', Bool.false_eq_true, lift, htt,
          over'], by simp only [Counted]; omega⟩
  · have ge : ¬ i < Slice.len ms := by scalar_tac
    have all : D.stages.take i.val = D.stages :=
      List.take_of_length_le (by rw [← hm.length]; omega)
    rw [all] at tv rv
    cases routed with
    | true =>
      refine ⟨.Ok (UScalar.cast .U32 total), by simp only [ge, ↓reduceIte, lift, bind_ok], rv.symm, ?_, by omega⟩
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt room, tv]
    | false =>
      exact ⟨.Err .Local, by simp only [ge, ↓reduceIte, Bool.false_eq_true], rv.symm⟩
termination_by ms.val.length - i.val
decreasing_by all_goals exact dec

/-- The count is that of the specification, and the collective is refused if it has no message on
the network or too many stages. -/
theorem stage_count_refines (c : RConfig) (D : Exchange) (pos : 0 < c.chunk_bytes.val)
    (ms : Slice RMessage) (hm : Describes D ms.val) :
    ∃ r, scenario.compile.rendezvous.stage_count c ms = ok r ∧ Counted (configOf c) D r := by
  have zero : flowCount (configOf c) D.crosses (D.stages.take 0) = 0 := by simp [flowCount]
  by_cases z : c.consume_ns = 0#u64
  · have z' : (configOf c).consumeNs = 0 := by simp [configOf, z]
    obtain ⟨r, hr, rv⟩ := stage_count_loop_refines (configOf c) D c.chunk_bytes rfl pos ms hm
      2#u64 (by simp [z']) 0#u64 false 0#usize (by simp) (by simpa using zero.symm) (by simp)
      (by simp)
    exact ⟨r, by simp only [scenario.compile.rendezvous.stage_count, z, ↓reduceIte, bind_ok, hr],
      rv⟩
  · have z' : (configOf c).consumeNs ≠ 0 := fun e =>
      z (UScalar.eq_of_val_eq (by simpa [configOf] using e))
    obtain ⟨r, hr, rv⟩ := stage_count_loop_refines (configOf c) D c.chunk_bytes rfl pos ms hm
      3#u64 (by simp [z']) 0#u64 false 0#usize (by simp) (by simpa using zero.symm) (by simp)
      (by simp)
    exact ⟨r, by simp only [scenario.compile.rendezvous.stage_count, z, ↓reduceIte, bind_ok, hr],
      rv⟩

/-! ## Cutting messages into chunks -/

def pairOf (x : RChunk) : Nat × Nat := (x.message.val, x.bytes.val)

theorem chunks_more (c : Config) (b : Nat) (pos : 0 < c.chunkBytes) (h : c.chunkBytes < b) :
    chunks c b = c.chunkBytes :: chunks c (b - c.chunkBytes) := by
  have n : chunkCount c b = chunkCount c (b - c.chunkBytes) + 1 := by
    simp only [chunkCount]
    rw [show b + c.chunkBytes - 1 = (b - c.chunkBytes + c.chunkBytes - 1) + c.chunkBytes by omega,
      Nat.add_div_right _ pos]
  simp only [chunks, n, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [chunkSize]; omega
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp, chunkSize, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    congr 1
    omega

theorem chunks_last (c : Config) (b : Nat) (h : b ≤ c.chunkBytes) (hb : 0 < b) :
    chunks c b = [b] := by
  have n : chunkCount c b = 1 := by
    simp only [chunkCount]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  simp [chunks, n, chunkSize, h]

theorem chunks_none (c : Config) (pos : 0 < c.chunkBytes) : chunks c 0 = [] := by
  have n : chunkCount c 0 = 0 := by
    simp only [chunkCount]
    exact Nat.div_eq_of_lt (by omega)
  simp [chunks, n]

theorem cut_loop_refines (c : Config) (size : U64) (hs : size.val = c.chunkBytes)
    (pos : 0 < c.chunkBytes) (message : U32) (v : alloc.vec.Vec RChunk) (rest : U64)
    (room : v.val.length + chunkCount c rest.val ≤ Usize.max) :
    ∃ v' rest', scenario.compile.rendezvous.cut_loop v size message rest = ok (v', rest') ∧
      rest'.val ≤ c.chunkBytes ∧ v'.val.length + chunkCount c rest'.val ≤ Usize.max ∧
      v'.val.map pairOf ++ (chunks c rest'.val).map (message.val, ·) =
        v.val.map pairOf ++ (chunks c rest.val).map (message.val, ·) := by
  rw [scenario.compile.rendezvous.cut_loop.eq_def]
  by_cases more : c.chunkBytes < rest.val
  · have more' : rest > size := by scalar_tac
    have step := chunks_more c rest.val pos more
    have n : chunkCount c rest.val = chunkCount c (rest.val - c.chunkBytes) + 1 := by
      have := congrArg List.length step
      simpa [chunks_length] using this
    obtain ⟨w, hw, wv⟩ := success (alloc.vec.Vec.push_spec v
      ({ message, bytes := size } : RChunk) (by omega))
    obtain ⟨r, hr, rv⟩ := success (U64.sub_spec (x := rest) (y := size) (by scalar_tac))
    have rv' : r.val = rest.val - c.chunkBytes := by rw [← hs]; exact rv.1
    have dec : r.val < rest.val := by omega
    obtain ⟨v', rest', run, low, len, eq⟩ := cut_loop_refines c size hs pos message w r
      (by rw [wv, rv', List.length_append, List.length_singleton]; omega)
    refine ⟨v', rest', by simp only [more', ↓reduceIte, hw, bind_ok, hr, run], low, len, ?_⟩
    rw [eq, wv, step, rv']
    simp [pairOf, hs]
  · have less : ¬ rest > size := by scalar_tac
    exact ⟨v, rest, by simp only [less, ↓reduceIte], by omega, room, rfl⟩
termination_by rest.val
decreasing_by exact dec

/-- `cut` appends the chunks of the message. -/
theorem cut_refines (c : Config) (size : U64) (hs : size.val = c.chunkBytes)
    (pos : 0 < c.chunkBytes) (message : U32) (v : alloc.vec.Vec RChunk) (bytes : U64)
    (room : v.val.length + chunkCount c bytes.val ≤ Usize.max) :
    ∃ v', scenario.compile.rendezvous.cut v size message bytes = ok v' ∧
      v'.val.map pairOf = v.val.map pairOf ++ (chunks c bytes.val).map (message.val, ·) := by
  obtain ⟨w, rest, run, low, len, eq⟩ := cut_loop_refines c size hs pos message v bytes room
  by_cases z : 0 < rest.val
  · have z' : rest > 0#u64 := by scalar_tac
    have one := chunks_last c rest.val low z
    have n : chunkCount c rest.val = 1 := by
      have := congrArg List.length one
      simpa [chunks_length] using this
    obtain ⟨r, hr, rv⟩ := success (alloc.vec.Vec.push_spec w
      ({ message, bytes := rest } : RChunk) (by omega))
    refine ⟨r, ?_, ?_⟩
    · simp only [scenario.compile.rendezvous.cut, run, bind_ok, uncurry_apply_pair, z',
        ↓reduceIte, hr]
    rw [← eq, one, rv]
    simp [pairOf]
  · have z' : ¬ rest > 0#u64 := by scalar_tac
    refine ⟨w, ?_, ?_⟩
    · simp only [scenario.compile.rendezvous.cut, run, bind_ok, uncurry_apply_pair, z',
        ↓reduceIte]
    rw [← eq, show rest.val = 0 by omega, chunks_none c pos]
    simp

/-! ## Connections -/

/-- The map from channel, source and target to the number of a connection: `read` is its content.
This is the boundary to `HashMap`. -/
structure Table {N : Type} (NI : scenario.compile.rendezvous.Numbers N)
    (read : N → U32 × U32 × U32 → Option U32) : Prop where
  get : ∀ n k, NI.get n k = ok (read n k)
  put : ∀ n k v, ∃ n', NI.put n k v = ok n' ∧
    ∀ q, read n' q = if q = k then some v else read n q

def lineOf (k : U32 × U32 × U32) : Connection := ⟨k.1.val, k.2.1.val, k.2.2.val⟩

theorem lineOf_inj {a b : U32 × U32 × U32} (h : lineOf a = lineOf b) : a = b := by
  simp only [lineOf, Connection.mk.injEq] at h
  exact Prod.ext (u32_val h.1) (Prod.ext (u32_val h.2.1) (u32_val h.2.2))

/-- The table numbers the connections in the order of their first messages. -/
def Numbered {N : Type} (read : N → U32 × U32 × U32 → Option U32) (n : N)
    (L : List Connection) : Prop :=
  ∀ k, (read n k).map (·.val) = if lineOf k ∈ L then some (L.idxOf (lineOf k)) else none

/-- The lines are the connections of `D` with their chunks. -/
structure Lined (c : Config) (D : Exchange) (lines : List RLine) : Prop where
  count : lines.length = D.lines.length
  line : ∀ (k : Nat) (h : k < lines.length), lines[k].source.val = (D.line k).source ∧
    lines[k].target.val = (D.line k).target ∧
    lines[k].chunks.val.map pairOf = cuts c (D.pieces (D.line k))

/-- For each message its connection and the number of chunks up to its end. -/
def Placed (c : Config) (D : Exchange) (places : List (Option RPlace)) : Prop :=
  ∀ (i : Nat) (h : i < places.length), places[i].map (fun p => (p.connection.val, p.end.val)) =
    (D.place i).map fun p => (p.1, first c (D.sizes p.1) (p.2 + 1))

/-- The plan that `lower` returns, by which later stages find what they wait for. -/
structure Planned (c : Config) (D : Exchange) (p : RPlan) : Prop where
  lined : Lined c D p.connections.val
  length : p.places.val.length = D.stages.length
  placed : Placed c D p.places.val

end RendezvousProof
