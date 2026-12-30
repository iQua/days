import Proof.Rendezvous.Bytes

/-! `lower` returns the stages of the specification in its order. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open scenario.compile.rendezvous (Wait)

abbrev RStage := scenario.compile.rendezvous.Stage
abbrev RLowering := scenario.compile.rendezvous.Lowering
abbrev RIdentity := scenario.compile.rendezvous.Identity

def atomOf (message : Nat) : RIdentity → Atom
  | .Message => .message message
  | .Chunk q => .chunk q.connection.val (taskOf q.task q.chunk.val)

/-- A stage in Rust is stage `o` of the specification: the same task, message, ends, bytes and
entry. Its waits stand for the predecessors of the specification, and `inbound_bytes` is the number
of bytes that they deliver. -/
structure Same (c : Config) (D : Exchange) (s : RStage) (o : Out) : Prop where
  atom : atomOf s.message.val s.identity = o.atom
  message : s.message.val = o.message
  ends : s.source.val = o.source ∧ s.target.val = o.target
  bytes : s.bytes.val = o.bytes
  entry : s.entry = o.entry
  merged : Merged c s.local.val o.own
  incoming : Stands c s.inbound.val o.incoming
  inboundBytes : s.inbound_bytes.val = load c D s.inbound.val

theorem Same.own {c : Config} {D : Exchange} {s : RStage} {o : Out} (h : Same c D s o) :
    Stands c s.local.val o.own := h.merged.stands

/-- The bytes of all predecessors of a stage that send to its host. -/
def demand (c : Config) (D : Exchange) (o : Out) : Nat := (o.incoming.map (D.weight c)).sum

theorem load_le (c : Config) (D : Exchange) {v : List Wait} {A : List Atom} (h : Stands c v A) :
    load c D v ≤ (A.map (D.weight c)).sum := by
  have sub : (v.flatMap atomsOf).Subperm A := h.once.subperm h.sound
  obtain ⟨l, perm, less⟩ := sub
  rw [load, ← (perm.map (D.weight c)).sum_eq]
  exact List.Sublist.sum_le_sum (less.map _) (by simp)

/-- What a step of `lower` does: it appends the stages `os`, or it refuses the collective because
the bytes that one of them waits for do not fit in 64 bits. -/
def Appends (c : Config) (D : Exchange)
    (run : Result (Answer Unit Refused × alloc.vec.Vec RStage)) (stages : alloc.vec.Vec RStage)
    (os : List Out) : Prop :=
  ∃ r v, run = ok (r, v) ∧ match r with
    | .Ok _ => ∃ l, v.val = stages.val ++ l ∧ List.Forall₂ (Same c D) l os
    | .Err .Bytes => ∃ o ∈ os, 2 ^ 64 ≤ demand c D o
    | .Err _ => False

theorem push_refines (c : RConfig) (D : Exchange) (p : RPlan) (hp : Planned (configOf c) D p)
    (ms : Slice RMessage) (hm : Describes D ms.val) (stages : alloc.vec.Vec RStage)
    (room : stages.val.length < Usize.max) (identity : RIdentity) (message source target : U32)
    (bytes : U64) (w : RWaits) (o : Out) (hw : Meets (configOf c) w o)
    (known : ∀ a ∈ o.incoming, D.Known (configOf c) a)
    (atom : atomOf message.val identity = o.atom) (hmessage : message.val = o.message)
    (ends : source.val = o.source ∧ target.val = o.target) (hbytes : bytes.val = o.bytes) :
    Appends (configOf c) D (scenario.compile.rendezvous.push stages ⟨c, ms, p⟩ (identity, message)
      (source, target, bytes) w) stages [o] := by
  obtain ⟨r, hr, ra⟩ := inbound_bytes_refines c D p hp ms hm (alloc.vec.Vec.deref w.inbound)
    (by rw [deref_val]; exact hw.proper) (by
      rw [deref_val]
      exact fun x hx a ha => known a (hw.incoming.sound a (List.mem_flatMap.2 ⟨x, hx, ha⟩)))
  rw [deref_val] at ra
  cases r with
  | Ok sum =>
    obtain ⟨v, hv, vv⟩ := success (alloc.vec.Vec.push_spec stages
      (⟨identity, message, source, target, bytes, w.entry, w.local, w.inbound, sum⟩ : RStage) room)
    refine ⟨.Ok (), v, by simp only [scenario.compile.rendezvous.push, uncurry_apply_pair, hr,
      bind_ok, branch_ok, hv], _, vv, ?_⟩
    exact .cons ⟨atom, hmessage, ends, hbytes, hw.entry, hw.own, hw.incoming, ra⟩ .nil
  | Err e =>
    refine ⟨.Err e, stages, by simp only [scenario.compile.rendezvous.push, uncurry_apply_pair, hr,
      bind_ok, branch_err, residual], ?_⟩
    cases e <;> simp only [Adds] at ra
    exact ⟨o, by simp, Nat.le_trans ra (load_le _ D hw.incoming)⟩

theorem Appends.nil {c : Config} {D : Exchange} (stages : alloc.vec.Vec RStage) :
    Appends c D (ok (.Ok (), stages)) stages [] := ⟨.Ok (), stages, rfl, [], by simp, .nil⟩

/-- One step and the rest. -/
theorem Appends.andThen {c : Config} {D : Exchange}
    {run : Result (Answer Unit Refused × alloc.vec.Vec RStage)} {stages : alloc.vec.Vec RStage}
    {os rest : List Out}
    {next : alloc.vec.Vec RStage → Result (Answer Unit Refused × alloc.vec.Vec RStage)}
    (h : Appends c D run stages os)
    (hn : ∀ v : alloc.vec.Vec RStage, v.val.length = stages.val.length + os.length →
      Appends c D (next v) v rest) :
    Appends c D (do
      let (r, v) ← run
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => next v
      | .Break e =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame Refused) e
        ok (r1, v)) stages (os ++ rest) := by
  obtain ⟨r, v, hr, ra⟩ := h
  cases r with
  | Ok u =>
    obtain ⟨l, hl, all⟩ := ra
    obtain ⟨r2, v2, hr2, ra2⟩ := hn v (by rw [hl, List.length_append, all.length_eq])
    refine ⟨r2, v2, by simp only [hr, bind_ok, uncurry_apply_pair, branch_ok, hr2], ?_⟩
    cases r2 with
    | Ok _ =>
      obtain ⟨l2, hl2, all2⟩ := ra2
      exact ⟨l ++ l2, by rw [hl2, hl, List.append_assoc], List.rel_append all all2⟩
    | Err e =>
      cases e <;> simp only at ra2 ⊢
      obtain ⟨o, ho, big⟩ := ra2
      exact ⟨o, List.mem_append_right _ ho, big⟩
  | Err e =>
    refine ⟨.Err e, v, by simp only [hr, bind_ok, uncurry_apply_pair, branch_err, residual], ?_⟩
    cases e <;> simp only at ra ⊢
    obtain ⟨o, ho, big⟩ := ra
    exact ⟨o, List.mem_append_left _ ho, big⟩

/-! ## Messages inside a server -/

/-- The messages inside a server from message `i` on. -/
def insideFrom (c : Config) (D : Exchange) (i : Nat) : List Out :=
  (((D.stages.drop i).zipIdx i).filter fun s => !D.crosses s.1.pos.rank s.1.target).map
    (D.inside c)

theorem insideFrom_succ (c : Config) (D : Exchange) (i : Nat) (h : i < D.stages.length) :
    insideFrom c D i = (if D.crosses D.stages[i].pos.rank D.stages[i].target then [] else
      [D.inside c (D.stages[i], i)]) ++ insideFrom c D (i + 1) := by
  simp only [insideFrom, List.drop_eq_getElem_cons h, List.zipIdx_cons, List.filter_cons]
  by_cases r : D.crosses D.stages[i].pos.rank D.stages[i].target = true <;> simp [r]

theorem inside_loop_refines (c : RConfig) (D : Exchange) (hs : 1 ≤ c.slots.val) (p : RPlan)
    (hp : Planned (configOf c) D p) (hd : Linked D) (ms : Slice RMessage)
    (hm : Describes D ms.val) (few : ms.val.length < 2 ^ 32) (stages : alloc.vec.Vec RStage)
    (i : Usize) (hi : i.val ≤ ms.val.length)
    (room : stages.val.length + (insideFrom (configOf c) D i.val).length ≤ Usize.max) :
    Appends (configOf c) D (scenario.compile.rendezvous.inside_loop stages c ms p i) stages
      (insideFrom (configOf c) D i.val) := by
  rw [scenario.compile.rendezvous.inside_loop.eq_def]
  by_cases lt : i.val < ms.val.length
  · have lt' : i < Slice.len ms := by scalar_tac
    have ld : i.val < D.stages.length := hm.length ▸ lt
    obtain ⟨m, hmsg, mv⟩ := success (Slice.index_usize_spec ms i lt)
    obtain ⟨-, src, dst, bytes, route, -, -, -⟩ := hm.message i.val lt ld
    rw [← mv] at src dst bytes route
    obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp at jv
    have dec : ms.val.length - j.val < ms.val.length - i.val := by omega
    have step := insideFrom_succ (configOf c) D i.val ld
    by_cases r : m.routed = true
    · rw [← route, r] at step
      simp only [↓reduceIte, List.nil_append] at step
      have rest := inside_loop_refines c D hs p hp hd ms hm few stages j (by omega)
        (by rw [jv, ← step]; exact room)
      rw [step, ← jv]
      simpa only [lt', ↓reduceIte, hmsg, bind_ok, r, hj] using rest
    · have r' : m.routed = false := by simpa using r
      rw [← route, r'] at step
      simp only [Bool.false_eq_true, ↓reduceIte] at step
      rw [step, List.length_append, List.length_singleton] at room
      obtain ⟨w0, h0, hold, -, -⟩ := none_holds (configOf c)
      have weight : 0 + burden D i.val ≤ Usize.max := by
        have := hd.few i.val ld
        rw [show maxSlots = 32 from rfl] at this
        simp only [burden]; omega
      obtain ⟨w1, h1, r1⟩ := gate_refines c D p hp hd ms.val hm m i.val lt mv w0 _ _ _ _ hold
        weight
      have iv := cast_index i (by omega)
      have pushed := push_refines c D p hp ms hm stages (by omega) .Message
        (UScalar.cast .U32 i) m.source m.target m.bytes w1
        (D.inside (configOf c) (D.stages[i.val], i.val))
        (r1.meets hs (by simp [Exchange.inside]) (by simp [Exchange.inside])
          (by simp [Exchange.inside]))
        (by simpa only [Exchange.inside] using (gate_known (configOf c) D hd i.val ld).2)
        (by simp only [atomOf, iv, Exchange.inside]) (by simp only [iv, Exchange.inside])
        ⟨src, dst⟩ bytes
      rw [step]
      have all := pushed.andThen (next := fun v => do
          let index1 ← i + 1#usize
          scenario.compile.rendezvous.inside_loop v c ms p index1)
        (rest := insideFrom (configOf c) D (i.val + 1)) (by
          intro v hv
          have rest := inside_loop_refines c D hs p hp hd ms hm few v j (by omega)
            (by rw [jv, hv, List.length_singleton]; omega)
          simpa only [hj, bind_ok, jv] using rest)
      simp only [lt', ↓reduceIte, hmsg, bind_ok, r', Bool.false_eq_true, h0, h1, lift]
      exact all
  · have ge : ¬ i < Slice.len ms := by scalar_tac
    have none : insideFrom (configOf c) D i.val = [] := by
      simp only [insideFrom]
      rw [List.drop_of_length_le (by rw [← hm.length]; omega)]
      simp
    rw [none]
    simpa only [ge, ↓reduceIte] using Appends.nil stages
termination_by ms.val.length - i.val
decreasing_by all_goals exact dec

/-! ## The chunks of a connection -/

theorem ends_refines (c : RConfig) (D : Exchange) (p : RPlan) (hp : Planned (configOf c) D p)
    (k i : Nat) (lk : k < p.connections.val.length)
    (t : scenario.compile.rendezvous.Task) (bytes : U64)
    (hb : bytes.val = sizeOf (configOf c) (D.sizes k) i) :
    ∃ r, scenario.compile.rendezvous.chunk_ends c p.connections.val[k] t bytes = ok r ∧
      (r.1.val = (D.ends k (taskOf t i)).1 ∧ r.2.1.val = (D.ends k (taskOf t i)).2) ∧
      r.2.2.val = (taskOf t i).bytes (configOf c) (D.sizes k) := by
  obtain ⟨src, dst, -⟩ := hp.lined.line k lk
  cases t
  · exact ⟨_, rfl, ⟨dst, src⟩, rfl⟩
  · exact ⟨_, rfl, ⟨src, dst⟩, hb⟩
  · exact ⟨_, rfl, ⟨dst, dst⟩, rfl⟩

theorem chunk_stage_refines (c : RConfig) (hv : (configOf c).valid = true) (D : Exchange)
    (p : RPlan) (hp : Planned (configOf c) D p) (hd : Linked D) (ms : Slice RMessage)
    (hm : Describes D ms.val) (stages : alloc.vec.Vec RStage)
    (room : stages.val.length < Usize.max) (t : scenario.compile.rendezvous.Task) (k i : U32)
    (hk : k.val < D.lines.length) (hi : i.val < total (configOf c) (D.sizes k.val))
    (small : i.val < U32.max) :
    Appends (configOf c) D (scenario.compile.rendezvous.chunk_stage stages ⟨c, ms, p⟩ t k i)
      stages [D.task (configOf c) k.val (taskOf t i.val)] := by
  obtain ⟨hs, most⟩ := slots_range hv
  have kv := cast_number k
  have iv := cast_number i
  have lk : k.val < p.connections.val.length := by rw [hp.lined.count]; exact hk
  obtain ⟨line, hline, lv⟩ := success (alloc.vec.Vec.index_usize_spec p.connections
    (UScalar.cast .Usize k) (by rw [kv]; exact lk))
  have lv' : line = p.connections.val[k.val] := by rw [lv]; simp only [kv]
  have hc : line.chunks.val.map pairOf = cuts (configOf c) (D.pieces (D.line k.val)) := by
    rw [lv']; exact (hp.lined.line k.val lk).2.2
  have len : line.chunks.val.length = total (configOf c) (D.sizes k.val) := by
    have := congrArg List.length hc
    rwa [List.length_map, cuts_length, ← sizes_pieces] at this
  have li : i.val < line.chunks.val.length := by rw [len]; exact hi
  obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec line.chunks
    (UScalar.cast .Usize i) (by rw [iv]; exact li))
  have xv' : x = line.chunks.val[i.val] := by rw [xv]; simp only [iv]
  obtain ⟨who, size, -⟩ := chunk_get hc i.val li
  rw [← xv'] at who size
  obtain ⟨⟨src, dst, b⟩, he, ends, bytes⟩ := ends_refines c D p hp k.val i.val lk t x.bytes size
  rw [← lv'] at he
  have index : (taskOf t i.val).index = i.val := by cases t <;> rfl
  have waits : ∃ w, scenario.compile.rendezvous.chunk_waits ⟨c, ms, p⟩ t k i = ok w ∧
      Meets (configOf c) w (D.task (configOf c) k.val (taskOf t i.val)) := by
    cases t
    · exact cts_waits_refines c D k i hs
    · exact data_waits_refines c D hs most p hp hd ms hm k i hk hi small
    · exact copy_waits_refines c D k i small
  obtain ⟨w, hw, meets⟩ := waits
  have pushed := push_refines c D p hp ms hm stages room (.Chunk ⟨t, i, k⟩) x.message src dst b w
    (D.task (configOf c) k.val (taskOf t i.val)) meets
    (task_known (configOf c) D hd k.val _ hk (by rw [index]; exact hi)).2 rfl
    (by simp only [Exchange.task, index]; exact who) ends bytes
  simpa only [scenario.compile.rendezvous.chunk_stage, lift, bind_ok,
    alloc.vec.Vec.index_slice_index, hline, hx, he, hw] using pushed

theorem task_stages_loop_refines (c : RConfig) (hv : (configOf c).valid = true) (D : Exchange)
    (p : RPlan) (hp : Planned (configOf c) D p) (hd : Linked D) (ms : Slice RMessage)
    (hm : Describes D ms.val) (t : scenario.compile.rendezvous.Task) (k count : U32)
    (hk : k.val < D.lines.length) (hcount : count.val = total (configOf c) (D.sizes k.val))
    (stages : alloc.vec.Vec RStage) (i : U32)
    (room : stages.val.length + (count.val - i.val) ≤ Usize.max) :
    Appends (configOf c) D (scenario.compile.rendezvous.task_stages_loop stages c ms p.connections
      p.places t k count i) stages
      ((List.range' i.val (count.val - i.val)).map fun j =>
        D.task (configOf c) k.val (taskOf t j)) := by
  rw [scenario.compile.rendezvous.task_stages_loop.eq_def]
  by_cases lt : i.val < count.val
  · have lt' : i < count := by scalar_tac
    obtain ⟨j, hj, jv⟩ := success (U32.add_spec (x := i) (y := 1#u32) (by scalar_tac))
    simp at jv
    have dec : count.val - j.val < count.val - i.val := by omega
    have span : List.range' i.val (count.val - i.val) =
        [i.val] ++ List.range' (i.val + 1) (count.val - (i.val + 1)) := by
      rw [show count.val - i.val = (count.val - (i.val + 1)) + 1 by omega, List.range'_succ]
      rfl
    rw [span, List.map_append]
    have one := chunk_stage_refines c hv D p hp hd ms hm stages (by omega) t k i hk (by omega)
      (by scalar_tac)
    have all := one.andThen (next := fun v => do
        let j ← i + 1#u32
        scenario.compile.rendezvous.task_stages_loop v c ms p.connections p.places t k count j)
      (rest := (List.range' (i.val + 1) (count.val - (i.val + 1))).map fun j =>
        D.task (configOf c) k.val (taskOf t j)) (by
        intro v hv'
        have rest := task_stages_loop_refines c hv D p hp hd ms hm t k count hk hcount v j
          (by rw [hv', List.length_singleton]; omega)
        simpa only [hj, bind_ok, jv] using rest)
    simp only [lt', ↓reduceIte]
    exact all
  · have ge : ¬ i < count := by scalar_tac
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt lt)]
    simpa only [ge, ↓reduceIte, List.range'_zero, List.map_nil] using Appends.nil stages
termination_by count.val - i.val
decreasing_by exact dec

theorem task_stages_refines (c : RConfig) (hv : (configOf c).valid = true) (D : Exchange)
    (p : RPlan) (hp : Planned (configOf c) D p) (hd : Linked D) (ms : Slice RMessage)
    (hm : Describes D ms.val) (t : scenario.compile.rendezvous.Task) (k : U32)
    (hk : k.val < D.lines.length) (few : total (configOf c) (D.sizes k.val) < 2 ^ 32)
    (stages : alloc.vec.Vec RStage)
    (room : stages.val.length + total (configOf c) (D.sizes k.val) ≤ Usize.max) :
    Appends (configOf c) D (scenario.compile.rendezvous.task_stages stages ⟨c, ms, p⟩ t k) stages
      ((List.range (total (configOf c) (D.sizes k.val))).map fun j =>
        D.task (configOf c) k.val (taskOf t j)) := by
  have kv := cast_number k
  have lk : k.val < p.connections.val.length := by rw [hp.lined.count]; exact hk
  obtain ⟨line, hline, lv⟩ := success (alloc.vec.Vec.index_usize_spec p.connections
    (UScalar.cast .Usize k) (by rw [kv]; exact lk))
  have len : line.chunks.val.length = total (configOf c) (D.sizes k.val) := by
    have hc : line.chunks.val.map pairOf = cuts (configOf c) (D.pieces (D.line k.val)) := by
      have e : line = p.connections.val[k.val] := by rw [lv]; simp only [kv]
      rw [e]; exact (hp.lined.line k.val lk).2.2
    have := congrArg List.length hc
    rwa [List.length_map, cuts_length, ← sizes_pieces] at this
  have cv : (UScalar.cast .U32 (alloc.vec.Vec.len line.chunks)).val =
      total (configOf c) (D.sizes k.val) := by
    rw [cast_index _ (by simp only [alloc.vec.Vec.len_val, len]; exact few)]
    simp only [alloc.vec.Vec.len_val, len]
  have loop := task_stages_loop_refines c hv D p hp hd ms hm t k _ hk cv stages 0#u32
    (by rw [cv]; simpa using room)
  rw [cv] at loop
  simpa only [scenario.compile.rendezvous.task_stages, lift, bind_ok,
    alloc.vec.Vec.index_slice_index, hline, List.range_eq_range', Nat.sub_zero,
    UScalar.ofNatCore_val_eq] using loop

/-- The stages of connection `k`. -/
def connectionOuts (c : Config) (D : Exchange) (k : Nat) : List Out :=
  (tasks c (D.sizes k)).map (D.task c k)

theorem connection_stages_refines (c : RConfig) (hv : (configOf c).valid = true) (D : Exchange)
    (p : RPlan) (hp : Planned (configOf c) D p) (hd : Linked D) (ms : Slice RMessage)
    (hm : Describes D ms.val) (k : U32) (hk : k.val < D.lines.length)
    (few : total (configOf c) (D.sizes k.val) < 2 ^ 32) (stages : alloc.vec.Vec RStage)
    (room : stages.val.length + (connectionOuts (configOf c) D k.val).length ≤ Usize.max) :
    Appends (configOf c) D (scenario.compile.rendezvous.connection_stages stages ⟨c, ms, p⟩ k)
      stages (connectionOuts (configOf c) D k.val) := by
  let n := total (configOf c) (D.sizes k.val)
  let seg := fun t => (List.range n).map fun j => D.task (configOf c) k.val (taskOf t j)
  have segLen : ∀ t, (seg t).length = n := by simp [seg]
  have parts : connectionOuts (configOf c) D k.val =
      seg .Cts ++ (seg .Data ++ if c.consume_ns.val = 0 then [] else seg .Copy) := by
    simp only [connectionOuts, tasks, seg, n]
    by_cases z : c.consume_ns.val = 0 <;>
      simp [configOf, z, taskOf, Function.comp_def]
  rw [parts] at room ⊢
  simp only [List.length_append, segLen] at room
  have step := fun t (v : alloc.vec.Vec RStage) (h : v.val.length + n ≤ Usize.max) =>
    task_stages_refines c hv D p hp hd ms hm t k hk few v h
  have last : ∀ v : alloc.vec.Vec RStage, v.val.length = stages.val.length + n + n →
      Appends (configOf c) D (if c.consume_ns != 0#u64 then do
          let (r, v') ← scenario.compile.rendezvous.task_stages v ⟨c, ms, p⟩ .Copy k
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue _ => ok (.Ok (), v')
          | .Break e =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
              (core.convert.FromSame Refused) e
            ok (r1, v')
        else ok (.Ok (), v)) v (if c.consume_ns.val = 0 then [] else seg .Copy) := by
    intro v hl
    by_cases z : c.consume_ns.val = 0
    · have e : c.consume_ns = 0#u64 := UScalar.eq_of_val_eq z
      have e' : (c.consume_ns != 0#u64) = false := by rw [e]; rfl
      simp only [e', Bool.false_eq_true, ↓reduceIte, z]
      exact Appends.nil v
    · have e' : (c.consume_ns != 0#u64) = true := by
        rw [bne_iff_ne]; intro e; exact z (by rw [e]; rfl)
      simp only [z, ↓reduceIte, segLen] at room
      simp only [e', ↓reduceIte, z]
      have := (step .Copy v (by omega)).andThen (next := fun v => ok (.Ok (), v)) (rest := [])
        (fun v _ => Appends.nil v)
      rw [List.append_nil] at this
      exact this
  exact (step .Cts stages (by omega)).andThen fun v hl =>
    (step .Data v (by rw [hl, segLen]; omega)).andThen fun v2 hl2 =>
      last v2 (by rw [hl2, hl, segLen, segLen])

theorem routed_loop_refines (c : RConfig) (hv : (configOf c).valid = true) (D : Exchange)
    (p : RPlan) (hp : Planned (configOf c) D p) (hd : Linked D) (ms : Slice RMessage)
    (hm : Describes D ms.val) (small : D.lines.length ≤ U32.max)
    (few : ∀ k < D.lines.length, total (configOf c) (D.sizes k) < 2 ^ 32)
    (stages : alloc.vec.Vec RStage) (k : U32)
    (room : stages.val.length + ((List.range' k.val (D.lines.length - k.val)).flatMap
      (connectionOuts (configOf c) D)).length ≤ Usize.max) :
    Appends (configOf c) D (scenario.compile.rendezvous.routed_loop stages c ms p k) stages
      ((List.range' k.val (D.lines.length - k.val)).flatMap
        (connectionOuts (configOf c) D)) := by
  rw [scenario.compile.rendezvous.routed_loop.eq_def]
  have kv := cast_number k
  have count := hp.lined.count
  by_cases lt : k.val < D.lines.length
  · have lt' : UScalar.cast .Usize k < alloc.vec.Vec.len p.connections := by
      rw [UScalar.lt_equiv, kv, alloc.vec.Vec.len_val]
      show _ < p.connections.val.length
      omega
    obtain ⟨j, hj, jv⟩ := success (U32.add_spec (x := k) (y := 1#u32) (by scalar_tac))
    simp at jv
    have dec : D.lines.length - j.val < D.lines.length - k.val := by omega
    have span : List.range' k.val (D.lines.length - k.val) =
        k.val :: List.range' (k.val + 1) (D.lines.length - (k.val + 1)) := by
      rw [show D.lines.length - k.val = (D.lines.length - (k.val + 1)) + 1 by omega,
        List.range'_succ]
    rw [span, List.flatMap_cons] at room ⊢
    rw [List.length_append] at room
    have one := connection_stages_refines c hv D p hp hd ms hm k lt (few _ lt) stages (by omega)
    have all := one.andThen (next := fun v => do
        let j ← k + 1#u32
        scenario.compile.rendezvous.routed_loop v c ms p j)
      (rest := (List.range' (k.val + 1) (D.lines.length - (k.val + 1))).flatMap
        (connectionOuts (configOf c) D)) (by
        intro v hv'
        have rest := routed_loop_refines c hv D p hp hd ms hm small few v j
          (by rw [hv', jv]; omega)
        simpa only [hj, bind_ok, jv] using rest)
    simp only [lift, bind_ok, lt', ↓reduceIte]
    exact all
  · have ge : ¬ UScalar.cast .Usize k < alloc.vec.Vec.len p.connections := by
      rw [UScalar.lt_equiv, kv, alloc.vec.Vec.len_val]
      show ¬ _ < p.connections.val.length
      omega
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt lt)]
    simp only [lift, bind_ok, ge, ↓reduceIte]
    exact Appends.nil stages
termination_by D.lines.length - k.val
decreasing_by exact dec

/-! ## The whole lowering -/

/-- The answer of `lower`: the plan and the stages of the specification in its order, or the
reason for which the specification has no such collective. -/
def Lowers (c : Config) (D : Exchange) : Answer (RPlan × alloc.vec.Vec RStage) Refused → Prop
  | .Ok (p, v) => (D.stages.any fun s => D.crosses s.pos.rank s.target) = true ∧
      flowCount c D.crosses D.stages < 2 ^ 32 ∧ Planned c D p ∧
      List.Forall₂ (Same c D) v.val (D.outs c)
  | .Err .Local => (D.stages.any fun s => D.crosses s.pos.rank s.target) = false
  | .Err .Count => 2 ^ 32 ≤ flowCount c D.crosses D.stages
  | .Err .Bytes => ∃ o ∈ D.outs c, 2 ^ 64 ≤ demand c D o
  | .Err _ => False

/-- `lower` returns the stages of the specification, for every valid configuration and every
collective of fewer than `2 ^ 32` messages. -/
theorem lower_refines {N : Type} (NI : scenario.compile.rendezvous.Numbers N)
    (read : N → U32 × U32 × U32 → Option U32) (ht : Table NI read) (c : RConfig)
    (hv : (configOf c).valid = true) (D : Exchange) (hd : Linked D) (ms : Slice RMessage)
    (hm : Describes D ms.val) (few : ms.val.length < 2 ^ 32) (n : N)
    (empty : ∀ k, read n k = none) :
    ∃ r n', scenario.compile.rendezvous.lower NI c ms n = ok (r, n') ∧
      Lowers (configOf c) D r := by
  have pos := chunk_positive hv
  obtain ⟨r, hr, counted⟩ := stage_count_refines c D pos ms hm
  cases r with
  | Err e =>
    refine ⟨.Err e, n, by simp only [scenario.compile.rendezvous.lower, hr, bind_ok, branch_err,
      residual], ?_⟩
    cases e <;> simp only [Counted, Lowers] at counted ⊢ <;> exact counted
  | Ok count =>
    obtain ⟨some, hcount, fits⟩ := (by simpa only [Counted] using counted :
      _ ∧ _ ∧ _)
    obtain ⟨n', p, hp, plan⟩ := plan_refines NI read ht c D pos ms hm few fits n empty
    have big : 2 ^ 32 ≤ Usize.max + 1 := by scalar_tac
    have all := outs_length (configOf c) D
    have split : D.outs (configOf c) = insideFrom (configOf c) D 0 ++
        (List.range' 0 (D.lines.length - 0)).flatMap (connectionOuts (configOf c) D) := by
      simp only [Exchange.outs, Exchange.insides, insideFrom, List.drop_zero, Nat.sub_zero,
        ← List.range_eq_range']
      rfl
    have lengths := congrArg List.length split
    rw [all, List.length_append] at lengths
    have lines : D.lines.length ≤ U32.max := by
      have := lines_length_le D D.stages.length (Nat.le_refl _)
      rw [Exchange.take_all] at this
      have e := hm.length
      have m : U32.max = 2 ^ 32 - 1 := by scalar_tac
      omega
    have first := inside_loop_refines c D (slots_range hv).1 p plan hd ms hm few
      (alloc.vec.Vec.with_capacity RStage (UScalar.cast .Usize count)) 0#usize (by simp) (by
        simp [alloc.vec.Vec.with_capacity]; omega)
    obtain ⟨r1, v1, h1, a1⟩ := first
    have h1' : scenario.compile.rendezvous.inside
        (alloc.vec.Vec.with_capacity RStage (UScalar.cast .Usize count)) ⟨c, ms, p⟩ =
          ok (r1, v1) := h1
    cases r1 with
    | Err e =>
      refine ⟨.Err e, n', by simp only [scenario.compile.rendezvous.lower, hr, bind_ok, branch_ok,
        hp, uncurry_apply_pair, lift, h1', branch_err, residual], ?_⟩
      cases e <;> simp only at a1
      obtain ⟨o, ho, more⟩ := a1
      exact ⟨o, split ▸ List.mem_append_left _ ho, more⟩
    | Ok u =>
      obtain ⟨l1, e1, f1⟩ := a1
      have e1' : v1.val = l1 := by simpa [alloc.vec.Vec.with_capacity] using e1
      have rest := routed_loop_refines c hv D p plan hd ms hm lines
        (fun k hk => by have := total_le (configOf c) D k hk; omega) v1 0#u32 (by
          rw [e1', f1.length_eq]; simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨r2, v2, h2, a2⟩ := rest
      have h2' : scenario.compile.rendezvous.routed v1 ⟨c, ms, p⟩ = ok (r2, v2) := h2
      cases r2 with
      | Err e =>
        refine ⟨.Err e, n', by simp only [scenario.compile.rendezvous.lower, hr, bind_ok, branch_ok,
          hp, uncurry_apply_pair, lift, h1', h2', branch_err, residual], ?_⟩
        cases e <;> simp only at a2
        obtain ⟨o, ho, more⟩ := a2
        exact ⟨o, split ▸ List.mem_append_right _ ho, more⟩
      | Ok u =>
        obtain ⟨l2, e2, f2⟩ := a2
        refine ⟨.Ok (p, v2), n', by simp only [scenario.compile.rendezvous.lower, hr, bind_ok,
          branch_ok, hp, uncurry_apply_pair, lift, h1', h2'], some, by omega, plan, ?_⟩
        rw [e2, e1', split]
        exact List.rel_append f1 f2

end RendezvousProof
