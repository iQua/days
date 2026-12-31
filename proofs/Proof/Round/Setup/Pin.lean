import Proof.Round.Setup.Events
import Proof.Dispatch.SackSender

/-! # Which packets the loader pins, and where

`share_packet` looks at one packet of the image. A timer packet of a queue pair stays at its host. A TCP segment goes to the ledger of the host that sent it,
unless this sender has a SACK row. A packet that nothing brings and that waits
nowhere stays at the LP that uses it, or else at the source of its flow. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at vec_at carried isTcpData sacked sacked_read seeding)

abbrev Tokens := PacketMap Usize

variable {H M : Type} {ps : List Packet} {U : Uses} {im : image.SimulationImage} {toks : Tokens} {p : Packet} {f : cpu.start.Found}

/-- A timer packet of a queue pair. -/
def isTimer (p : Packet) : Bool := match p.kind with
  | .RocePacingTimer => true
  | .SwiftPacingTimer => true
  | .SwiftDrainTimer => true
  | .FalconPacingTimer | .FalconAckTimer | .TcpPacingTimer => true
  | .HpccPacingTimer => true
  | _ => false

/-- LP `k` is the source of flow `f`. -/
def sourceAt (im : image.SimulationImage) (f : event.FlowId) (k : Nat) : Bool :=
  (im.flows.val[(UScalar.cast .Usize f : Usize).val]?).any fun w => decide (w.id = f) && (im.nodes.val[k]?).any fun n => decide (n.id = w.source)

/-- `source_slot` returns the place of the source of a flow. -/
theorem source_run (ids : (im.nodes.val.map (·.id)).Nodup) {f : event.FlowId} {k : Usize} (run : cpu.start.source_slot im f = ok (.Ok k)) :
    (∃ n, im.nodes.val[k.val]? = some n) ∧ ∀ j, sourceAt im f j = decide (j = k.val) := by
  unfold cpu.start.source_slot at run
  obtain ⟨i, cast, run⟩ := bound run
  cases same cast
  dsimp only at run
  split at run
  swap
  · cases same run
  obtain ⟨w, read, run⟩ := bound run
  obtain ⟨b, test, run⟩ := bound run
  cases b with
  | false => cases same run
  | true =>
    have own : w.id = f := by simpa [event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] using test
    obtain ⟨n, place, id⟩ := slot_run run
    refine ⟨⟨n, place⟩, fun j => ?_⟩
    rw [← place_one ids place id j]
    unfold sourceAt
    rw [vec_at read]
    simp [own]

/-- A packet that stays at LP `k` because nothing brings it and it waits nowhere. -/
structure Rests (im : image.SimulationImage) (U : Uses) (p : Packet) (k : Nat) : Prop where
  waits : ∀ j, ¬U j p.id .Waits
  completes : (∃ j, U j p.id .InService) → ∃ j, U j p.id .Completes
  place : (∃ u, U k p.id u) ∨ (∀ j u, ¬U j p.id u) ∧ sourceAt im p.flow k = true

/-- **The loader pins packet `p` at LP `k`.** -/
inductive Pins (im : image.SimulationImage) (U : Uses) (toks : Tokens) (p : Packet) (k : Nat) : Prop
  | timer (is : isTimer p = true) (j : Usize) (named : (p.id, j) ∈ toks.entries) (at' : j.val = k)
  | rest (no : isTimer p = true → ∀ j, (p.id, j) ∉ toks.entries) (rests : Rests im U p k) (served : isTcpData p = true → ∃ j, U j p.id .InService)

/-- **The loader leaves packet `p` alone**: it waits somewhere, or an LP transmits it and no event ends this transmission, or it is a TCP segment that nobody transmits. -/
def Skips (U : Uses) (p : Packet) : Prop :=
  (∃ j, U j p.id .Waits) ∨ ((∃ j, U j p.id .InService) ∧ ¬∃ j, U j p.id .Completes) ∨ (isTcpData p = true ∧ ¬∃ j, U j p.id .InService)

/-- The loader keeps `p` in the share at place `k`. -/
def KeptAt (k : Nat) (p : Packet) (a b : List (cpu.start.Share H M)) : Prop := ∃ s s', a[k]? = some s ∧ cpu.start.keep s p = ok s' ∧ b = a.set k s'

/-- Keeps `p` in the share `slot`. -/
def keepAt (shares : Slice (cpu.start.Share H M)) (slot : Usize) (p : Packet) : Result (core.result.Result Unit scalar.ExecutionError × Slice (cpu.start.Share H M)) := do
  let (s, back) ← Slice.index_mut_usize shares slot
  let s1 ← cpu.start.keep s p
  ok (.Ok (), back s1)

theorem keepAt_run {a b : Slice (cpu.start.Share H M)} {k : Usize} {r} (run : keepAt a k p = ok (r, b)) : KeptAt k.val p a.val b.val := by
  unfold keepAt at run
  obtain ⟨⟨s, back⟩, borrow, run⟩ := bound run
  obtain ⟨s1, keep, run⟩ := bound run
  obtain ⟨at', write⟩ := lent borrow
  cases same run
  exact ⟨s, s1, at', keep, write _⟩

/-- The end of `share_packet`. `src` is the place of the source of the flow. -/
def tail (src : Result (core.result.Result Usize scalar.ExecutionError)) (f : cpu.start.Found) (shares : Slice (cpu.start.Share H M)) (p : Packet) :
    Result (core.result.Result Unit scalar.ExecutionError × Slice (cpu.start.Share H M)) :=
  let last := match f.holder with
    | none => do
      let r ← src
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val => keepAt shares val p
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) residual
        ok (r1, shares)
    | some slot => keepAt shares slot p
  if f.waits then ok (.Ok (), shares) else if f.in_service then if f.completes then last else ok (.Ok (), shares) else last

theorem tail_run {src} {a b : Slice (cpu.start.Share H M)} (K : Marked U p.id f) (source : ∀ k : Usize, src = ok (.Ok k) → sourceAt im p.flow k.val = true) (run : tail src f a p = ok (.Ok (), b)) :
    (b = a ∧ Skips U p) ∨ ∃ k, Rests im U p k ∧ KeptAt k p a.val b.val := by
  have last : (∀ j, ¬U j p.id .Waits) → ((∃ j, U j p.id .InService) → ∃ j, U j p.id .Completes) → (match f.holder with
    | none => do
      let r ← src
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val => keepAt a val p
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) residual
        ok (r1, a)
    | some slot => keepAt a slot p) = ok (.Ok (), b) → ∃ k, Rests im U p k ∧ KeptAt k p a.val b.val := by
    intro waits completes run
    cases first : f.holder with
    | some slot => rw [first] at run; exact ⟨_, ⟨waits, completes, .inl (K.holder _ first)⟩, keepAt_run run⟩
    | none =>
      rw [first] at run
      obtain ⟨r, find, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨k, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · exact ⟨_, ⟨waits, completes, .inr ⟨K.none' first, source k find⟩⟩, keepAt_run run⟩
      · obtain ⟨r1, res, run⟩ := bound run
        cases same run
        exact absurd rfl (no_break res)
  unfold tail at run
  cases w : f.waits with
  | true => rw [w] at run; cases same run; exact .inl ⟨rfl, .inl (K.waits.mp w)⟩
  | false =>
    have waits : ∀ j, ¬U j p.id .Waits := fun j u => by have := K.waits.mpr ⟨j, u⟩; rw [w] at this; cases this
    rw [w] at run
    cases s : f.in_service with
    | false =>
      rw [s] at run
      exact .inr (last waits (fun u => by have := K.serves.mpr u; rw [s] at this; cases this) run)
    | true =>
      rw [s] at run
      cases c : f.completes with
      | false => rw [c] at run; cases same run; exact .inl ⟨rfl, .inr (.inl ⟨K.serves.mp s, fun u => by have := K.completes.mpr u; rw [c] at this; cases this⟩)⟩
      | true => rw [c] at run; exact .inr (last waits (fun _ => K.completes.mp c) run)

/-- The part of `share_packet` for a TCP segment. -/
def segment (im : image.SimulationImage) (f : cpu.start.Found) (shares : Slice (cpu.start.Share H M)) (p : Packet) :
    Result (core.result.Result Unit scalar.ExecutionError × Slice (cpu.start.Share H M)) := do
  let r ← cpu.start.source_slot im p.flow
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | .Continue val => do
    let (s, back) ← Slice.index_mut_usize shares val
    let v ← alloc.vec.Vec.push s.tcp_segments p
    if f.waits || f.in_service then tail (ok r) f (back { s with tcp_segments := v }) p else ok (.Ok (), back { s with tcp_segments := v })
  | .Break residual => do
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) residual
    ok (r1, shares)

/-- Only a sender without a SACK row has its segment in the ledger. -/
def ledger (im : image.SimulationImage) (f : cpu.start.Found) (shares : Slice (cpu.start.Share H M)) (p : Packet) :
    Result (core.result.Result Unit scalar.ExecutionError × Slice (cpu.start.Share H M)) := do
  let row ← im.sack_sender p.flow
  if core.option.Option.is_none row then segment im f shares p else
  if f.waits || f.in_service then tail (cpu.start.source_slot im p.flow) f shares p else ok (.Ok (), shares)

private theorem after {α β : Type} {m : Result α} {f g : α → Result β} (all : ∀ a, f a = g a) : (do let a ← m; f a) = (do let a ← m; g a) := by
  cases (funext all : f = g); rfl

/-- `share_packet` in parts. -/
theorem share_packet_eq (im : image.SimulationImage) (f : cpu.start.Found) (toks : Tokens) (a : Slice (cpu.start.Share H M)) (p : Packet) :
    cpu.start.share_packet im f toks a p = (do
      let o ← (if isTimer p then alloc.collections.btree.map.BTreeMap.get alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket event.PayloadId)
        event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd toks p.id else ok none)
      match o with
      | some slot => keepAt a slot p
      | none => if isTcpData p then ledger im f a p else tail (cpu.start.source_slot im p.flow) f a p) := by
  unfold cpu.start.share_packet
  cases kind : p.kind
  case TcpData =>
    simp only [isTimer, isTcpData, kind, image.PacketKind.is_timer_token, bind_ok, Bool.false_eq_true, ite_false, ite_true, ledger, segment, tail, keepAt]
    refine after fun row => ?_
    split
    swap
    · cases f.waits <;> cases f.in_service <;> cases f.completes <;> cases f.holder <;> first | (simp; done) | (simp; rfl)
    refine after fun r => after fun c => ?_
    cases c with
    | Break x => rfl
    | Continue val =>
      refine after fun ⟨s, back⟩ => after fun v => ?_
      cases f.waits <;> cases f.in_service <;> cases f.completes <;> cases f.holder <;> first | (simp; done) | (simp; rfl)
  all_goals
    simp only [isTimer, isTcpData, kind, image.PacketKind.is_timer_token, bind_ok, Bool.false_eq_true, ite_false, ite_true, tail, keepAt]
    first | rfl | (refine after fun o => ?_; cases o <;> rfl)

/-! ## One packet -/

/-- **What the loader did to the share at place `k`** when it looked at the packets `qs`. -/
structure Looked (im : image.SimulationImage) (U : Uses) (toks : Tokens) (ps qs : List Packet) (k : Nat) (s s' : cpu.start.Share H M) : Prop where
  sound : Sound ps s'
  once : s'.pinned.entries.Nodup
  futures : s'.futures = s.futures
  more : ∀ q, Has s q → Has s' q
  has : ∀ q, Has s' q → Has s q ∨ q ∈ s'.pinned.entries
  still : ∀ q ∈ s.pinned.entries, q ∈ s'.pinned.entries
  pins : ∀ q ∈ s'.pinned.entries, q ∈ s.pinned.entries ∨ Has s' q ∧ ∃ p ∈ qs, p.id = q ∧ Pins im U toks p k
  timers : ∀ p ∈ qs, isTimer p = true → ∀ j : Usize, (p.id, j) ∈ toks.entries → j.val = k → p.id ∈ s'.pinned.entries
  segments : s'.tcp_segments.val = s.tcp_segments.val ++ qs.filter fun p => seeding im p && sourceAt im p.flow k

theorem Looked.nil {k : Nat} {s : cpu.start.Share H M} (S : Sound ps s) (once : s.pinned.entries.Nodup) : Looked im U toks ps [] k s s :=
  ⟨S, once, rfl, fun _ => id, fun _ => .inl, fun _ => id, fun _ => .inl, by simp, by simp⟩

theorem Looked.trans {qs rs : List Packet} {k : Nat} {a b c : cpu.start.Share H M} (one : Looked im U toks ps qs k a b) (two : Looked im U toks ps rs k b c) : Looked im U toks ps (qs ++ rs) k a c where
  sound := two.sound
  once := two.once
  futures := two.futures.trans one.futures
  more := fun q h => two.more q (one.more q h)
  has := fun q h => (two.has q h).elim (fun h => (one.has q h).imp_right (two.still q)) .inr
  still := fun q h => two.still q (one.still q h)
  pins := fun q h => (two.pins q h).elim (fun h => (one.pins q h).imp_right fun ⟨has, p, mem, rest⟩ => ⟨two.more q has, p, List.mem_append_left _ mem, rest⟩)
    fun ⟨has, p, mem, rest⟩ => .inr ⟨has, p, List.mem_append_right _ mem, rest⟩
  timers := fun p mem is j named at' => (List.mem_append.mp mem).elim (fun mem => two.still _ (one.timers p mem is j named at')) fun mem => two.timers p mem is j named at'
  segments := by rw [two.segments, one.segments, List.filter_append, List.append_assoc]

/-- What `keep` does. -/
theorem keep_run {s s' : cpu.start.Share H M} (S : Sound ps s) (once : s.pinned.entries.Nodup) (real : p ∈ ps) (run : cpu.start.keep s p = ok s') :
    Sound ps s' ∧ s'.pinned.entries.Nodup ∧ s'.futures = s.futures ∧ s'.tcp_segments = s.tcp_segments ∧ (∀ q, Has s' q ↔ Has s q ∨ q = p.id) ∧
      ∀ q, q ∈ s'.pinned.entries ↔ q = p.id ∨ q ∈ s.pinned.entries := by
  unfold cpu.start.keep at run
  obtain ⟨⟨_, m⟩, put, run⟩ := bound run
  obtain ⟨⟨_, t⟩, pin, run⟩ := bound run
  cases same run
  have ⟨keyed, all, has⟩ := put_packet S real rfl put
  have ⟨once', mem⟩ := put_set once pin
  exact ⟨⟨keyed, all⟩, once', rfl, rfl, has, mem⟩

private theorem timer_no_segment (is : isTimer p = true) : isTcpData p = false := by
  unfold isTimer at is; unfold isTcpData
  cases kind : p.kind <;> simp_all

/-- What `share_packet` did: `mid` are the shares after the TCP segment. -/
private theorem share_packet_parts (ids : (im.nodes.val.map (·.id)).Nodup) {a b : Slice (cpu.start.Share H M)} (K : Marked U p.id f) (keyed : Keyed toks.entries)
    (run : cpu.start.share_packet im f toks a p = ok (.Ok (), b)) :
    ∃ mid : List (cpu.start.Share H M), (mid.length = a.val.length ∧ ∀ (k : Nat) s m, a.val[k]? = some s → mid[k]? = some m → m = { s with tcp_segments := m.tcp_segments } ∧
        m.tcp_segments.val = s.tcp_segments.val ++ [p].filter fun p => seeding im p && sourceAt im p.flow k) ∧
      ((b.val = mid ∧ (isTimer p = true → ∀ j, (p.id, j) ∉ toks.entries) ∧ Skips U p) ∨
        ∃ k, KeptAt k p mid b.val ∧ Pins im U toks p k ∧ (isTimer p = true → ∀ j : Usize, (p.id, j) ∈ toks.entries → j.val = k)) := by
  have stay : seeding im p = false → a.val.length = a.val.length ∧ ∀ (k : Nat) s m, a.val[k]? = some s → a.val[k]? = some m → m = { s with tcp_segments := m.tcp_segments } ∧
      m.tcp_segments.val = s.tcp_segments.val ++ [p].filter fun p => seeding im p && sourceAt im p.flow k := fun no =>
    ⟨rfl, fun k s m one two => by cases one.symm.trans two; simp [no]⟩
  rw [share_packet_eq] at run
  obtain ⟨o, look, run⟩ := bound run
  have named : isTimer p = true → ∀ j, o = some j ↔ (p.id, j) ∈ toks.entries := fun is => by rw [is] at look; exact look_map keyed look
  cases o with
  | some slot =>
    have is : isTimer p = true := by
      cases is : isTimer p with
      | true => rfl
      | false => rw [is] at look; cases same look
    refine ⟨a.val, stay (by simp [seeding, timer_no_segment is]), .inr ⟨slot.val, keepAt_run run, .timer is slot ((named is _).mp rfl) rfl, fun _ j mem => ?_⟩⟩
    cases (named is j).mpr mem; rfl
  | none =>
    have no : isTimer p = true → ∀ j, (p.id, j) ∉ toks.entries := fun is j mem => by cases (named is j).mpr mem
    simp only at run
    cases data : isTcpData p with
    | false =>
      rw [data] at run
      refine ⟨a.val, stay (by simp [seeding, data]), ?_⟩
      rcases tail_run K (fun k find => by rw [(source_run ids find).2]; simp) run with ⟨rfl, skips⟩ | ⟨k, rests, kept⟩
      · exact .inl ⟨rfl, no, skips⟩
      · exact .inr ⟨k, kept, .rest no rests (by simp [data]), fun is j mem => absurd mem (no is j)⟩
    | true =>
      rw [data] at run
      simp only [ite_true, ledger] at run
      obtain ⟨row, asked, run⟩ := bound run
      have row' := sacked_read asked
      split at run
      swap
      · rename_i some'
        have off : seeding im p = false := by rw [seeding, row']; cases row <;> simp_all [core.option.Option.is_none]
        refine ⟨a.val, stay off, ?_⟩
        split at run
        · rename_i held
          rcases tail_run K (fun k find => by rw [(source_run ids find).2]; simp) run with ⟨rfl, skips⟩ | ⟨k, rests, kept⟩
          · exact .inl ⟨rfl, no, skips⟩
          · refine .inr ⟨k, kept, .rest no rests fun _ => ?_, fun is j mem => absurd mem (no is j)⟩
            rcases Bool.or_eq_true_iff.mp held with waits | serves
            · obtain ⟨j, u⟩ := K.waits.mp waits; exact absurd u (rests.waits j)
            · exact K.serves.mp serves
        · rename_i held
          cases same run
          exact .inl ⟨rfl, no, .inr (.inr ⟨data, fun u => held (by rw [K.serves.mpr u]; simp)⟩)⟩
      rename_i none'
      have on : seeding im p = true := by rw [seeding, row', data]; cases row <;> simp_all [core.option.Option.is_none]
      simp only [segment] at run
      obtain ⟨r, find, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨src, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      swap
      · obtain ⟨r1, res, run⟩ := bound run
        cases same run
        exact absurd rfl (no_break res)
      obtain ⟨⟨s, back⟩, borrow, run⟩ := bound run
      obtain ⟨v, push, run⟩ := bound run
      obtain ⟨at', write⟩ := lent borrow
      have source := (source_run ids find).2
      have pushed : v.val = s.tcp_segments.val ++ [p] := by
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · cases same push; simp
        · simp at push
      refine ⟨(back { s with tcp_segments := v }).val, ⟨by rw [write]; simp, fun k x m here there => ?_⟩, ?_⟩
      · rw [write] at there
        by_cases eq : k = src.val
        · subst eq
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
          cases there; cases at'.symm.trans here
          exact ⟨rfl, by simp [pushed, on, source]⟩
        · rw [List.getElem?_set_ne (Ne.symm eq)] at there
          cases here.symm.trans there
          exact ⟨rfl, by simp [source, eq]⟩
      · split at run
        · rename_i held
          rcases tail_run K (fun k find' => by cases same find'; rw [source]; simp) run with ⟨rfl, skips⟩ | ⟨k, rests, kept⟩
          · exact .inl ⟨rfl, no, skips⟩
          · refine .inr ⟨k, kept, .rest no rests fun _ => ?_, fun is j mem => absurd mem (no is j)⟩
            rcases Bool.or_eq_true_iff.mp held with waits | serves
            · obtain ⟨j, u⟩ := K.waits.mp waits; exact absurd u (rests.waits j)
            · exact K.serves.mp serves
        · rename_i held
          cases same run
          exact .inl ⟨rfl, no, .inr (.inr ⟨data, fun u => held (by rw [K.serves.mpr u]; simp)⟩)⟩

/-- **`share_packet` looks at one packet**: it leaves the packet alone, or some share has it pinned after the call. -/
theorem share_packet_run (ids : (im.nodes.val.map (·.id)).Nodup) {a b : Slice (cpu.start.Share H M)} (real : p ∈ ps) (K : Marked U p.id f) (keyed : Keyed toks.entries)
    (S : ∀ s ∈ a.val, Sound ps s ∧ s.pinned.entries.Nodup) (run : cpu.start.share_packet im f toks a p = ok (.Ok (), b)) :
    a.val.length = b.val.length ∧ (∀ (k : Nat) s s', a.val[k]? = some s → b.val[k]? = some s' → Looked im U toks ps [p] k s s') ∧
      (Skips U p ∨ ∃ (k : Nat) (s' : cpu.start.Share H M), b.val[k]? = some s' ∧ p.id ∈ s'.pinned.entries) := by
  obtain ⟨mid, ⟨long, first⟩, second⟩ := share_packet_parts ids K keyed run
  -- the share after the segment
  have before : ∀ (k : Nat) s m, a.val[k]? = some s → mid[k]? = some m → Sound ps m ∧ m.pinned.entries.Nodup ∧ m.futures = s.futures ∧ m.packets = s.packets ∧ m.pinned = s.pinned ∧
      m.tcp_segments.val = s.tcp_segments.val ++ [p].filter fun p => seeding im p && sourceAt im p.flow k := fun k s m here there => by
    obtain ⟨eq, seg⟩ := first k s m here there
    obtain ⟨⟨k1, k2⟩, once⟩ := S s (List.mem_of_getElem? here)
    refine ⟨?_, ?_, ?_, ?_, ?_, seg⟩ <;> rw [eq]
    · exact ⟨k1, k2⟩
    · exact once
  rcases second with ⟨eq, no, skips⟩ | ⟨j, ⟨m, m', at', keep, eq⟩, pins, own⟩
  · refine ⟨by rw [eq, long], fun k s s' here there => ?_, .inl skips⟩
    obtain ⟨sound, once, fut, pk, pn, seg⟩ := before k s s' here (eq ▸ there)
    exact ⟨sound, once, fut, fun q => by simp [Has, pk], fun q h => .inl (by simpa [Has, pk] using h), by simp [pn], fun q h => .inl (pn ▸ h),
      fun x mem is i named _ => by cases List.mem_singleton.mp mem; exact absurd named (no is i), seg⟩
  · have kept : p.id ∈ m'.pinned.entries := by
      have low : j < a.val.length := long ▸ (List.getElem?_eq_some_iff.mp at').1
      obtain ⟨sound, once, _⟩ := before j _ m (List.getElem?_eq_getElem low) at'
      exact ((keep_run sound once real keep).2.2.2.2.2 _).mpr (.inl rfl)
    refine ⟨by rw [eq, List.length_set, long], fun k s s' here there => ?_, .inr ⟨j, m', by rw [eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1, kept⟩⟩
    rw [eq] at there
    by_cases same' : k = j
    · subst same'
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
      cases there
      obtain ⟨sound, once, fut, pk, pn, seg⟩ := before k s m here at'
      obtain ⟨sound', once', fut', seg', has, pin⟩ := keep_run sound once real keep
      have has : ∀ q, Has m' q ↔ Has s q ∨ q = p.id := fun q => by rw [has, Has, Has, pk]
      rw [pn] at pin
      refine ⟨sound', once', fut'.trans fut, fun q h => (has q).mpr (.inl h), fun q h => ((has q).mp h).imp_right fun eq => (pin q).mpr (.inl eq), fun q h => (pin q).mpr (.inr h), fun q h => ?_,
        fun x mem is i named eq => ?_, by rw [seg', seg]⟩
      · rcases (pin q).mp h with rfl | h
        · exact .inr ⟨(has _).mpr (.inr rfl), p, List.mem_singleton_self p, rfl, pins⟩
        · exact .inl h
      · cases List.mem_singleton.mp mem; exact (pin _).mpr (.inl rfl)
    · rw [List.getElem?_set_ne (Ne.symm same')] at there
      obtain ⟨sound, once, fut, pk, pn, seg⟩ := before k s s' here there
      exact ⟨sound, once, fut, fun q => by simp [Has, pk], fun q h => .inl (by simpa [Has, pk] using h), by simp [pn], fun q h => .inl (pn ▸ h),
        fun x mem is i named eq => by cases List.mem_singleton.mp mem; exact absurd (eq.symm.trans (own is i named)) same', seg⟩

end SetupProof
