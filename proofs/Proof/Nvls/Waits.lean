import Proof.Nvls.Exits
import Proof.Nvls.Admission

/-! A head contributes its own input by waiting for its entry. Append
one receipt from each other rank, preserving external wait order. Only
the timer's completion can release a return leg. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (nvlsPosition)

abbrev Entries := Nat → core.result.Result Waits Unit

def stageKey (p : Profile) (a : Rail) (stamp : Stamp) (e : Action) : SKey :=
  let pos := nvlsPosition p a.width e
  .Collective stamp.collective stamp.duplicate_ordinal
    (.Message { phase := phaseOf pos.phase, channel := u32 pos.channel, rank := u32 pos.rank, step := u32 pos.step })

def WaitsFor (p : Profile) (a : Rail) (stamp : Stamp) (ent : Entries) (e : Action)
    (w : Waits) : Prop :=
  match e with
  | .send _ r => ent r = .Ok w
  | .deliver j _ => w = (.One (stageKey p a stamp (.reduce j)),.None,0#u64)
  | .reduce j => ∃ base, ent (p.head j) = .Ok base ∧ w.1 = base.1 ∧
    keysOf w.2.1 = keysOf base.2.1 ++ (p.inputs j).map (stageKey p a stamp) ∧
    w.2.2.val = base.2.2.val + payload p (p.inputs j)

def stage (p : Profile) (a : Rail) (e : Action) : CollectiveSpec.Stage :=
  ⟨nvlsPosition p a.width e, e.target p, (p.range e.index).1, (p.range e.index).2, .entry⟩

def TimerFlow (p : Profile) (a : Rail) (key : Key) (stamp : Stamp)
    (j : Nat) (w : Waits) (f : Flow) : Prop :=
  ∃ pos, ∃ id dur : U64, PosIs pos (nvlsPosition p a.width (.reduce j)) ∧
    id.val = NvlsSpec.timerId stamp.collective_id.val j ∧ dur.val = p.duration a j ∧
    f = { key := .CollectiveStage stamp.collective stamp.duplicate_ordinal (.Message pos),
          source := key.sources.val[p.head j]!, target := key.sources.val[p.head j]!,
          priority := 0#u8,
          traffic := {
            initial_delay_ns := 0#u64, interval_ns := dur, packet_size_bytes := 0#u64,
            termination := .Bytes 0#u64, kind := .Constant },
          collective := none,
          compute := some {
            compute_id := id, group_size := 1#u32, rank := 0#u32,
            duration_ns := dur, «local» := w.1, inbound := w.2.1,
            inbound_predecessor_bytes := w.2.2 } }

def Emitted (p : Profile) (a : Rail) (key : Key) (S : U64) (stamp : Stamp) (ent : Entries)
    (e : Action) (f : Flow) : Prop :=
  ∃ w, WaitsFor p a stamp ent e w ∧
    if e.isTimer then TimerFlow p a key stamp e.index w f
    else Encodes key S (specOf key S.val (parameters p a)) stamp (stage p a e) w f

variable {p : Profile} {a : Rail} {key : Key} {stamp : Stamp} {ent : Entries}
    {e : Action} {j : Nat} {s : Slot} {r : U32}

theorem key_eq {actual : SKey}
    (h : KeyIs stamp actual (nvlsPosition p a.width e)) :
    actual = stageKey p a stamp e := by
  obtain ⟨⟨phase, ch, r, i⟩, rfl, hp, hc, hr, hi⟩ := h
  simp only at hp hc hr hi
  simp only [stageKey, hp, ← hc, ← hr, ← hi, u32_of_val]

theorem gather_refines (hs : At p a j s) (r : U32) :
    ∃ pos, scenario.compile.nvls.gather s r = ok pos ∧
      PosIs pos (nvlsPosition p a.width (p.gather j r.val)) := by
  unfold scenario.compile.nvls.gather Profile.gather
  simp only [UScalar.eq_equiv,hs.head]
  split
  · next eq => exact ⟨_,rfl,rfl,hs.channel,eq,rfl⟩
  · obtain ⟨i,step,iv⟩ := step_refines s.head r
    rw [hs.head] at iv
    rw [step,bind_ok]
    exact ⟨_,rfl,rfl,hs.channel,rfl,iv⟩

theorem deliver_refines (hs : At p a j s) (r : U32) :
    ∃ i pos, scenario.compile.nvls.step s.head r = ok i ∧
      scenario.compile.nvls.deliver s i = ok pos ∧
      PosIs pos (nvlsPosition p a.width (.deliver j r.val)) := by
  obtain ⟨i,step,iv⟩ := step_refines s.head r
  rw [hs.head] at iv
  exact ⟨i,_,step,rfl,rfl,hs.channel,hs.head,iv⟩

theorem local_key (hs : At p a j s) (stamp : Stamp) :
    ∃ pos, scenario.compile.nvls.gather s s.head = ok pos ∧
      PosIs pos (nvlsPosition p a.width (.reduce j)) ∧
      scenario.compile.nvls.key stamp pos = ok (stageKey p a stamp (.reduce j)) := by
  obtain ⟨pos,get,shape⟩ := gather_refines hs s.head
  simp only [Profile.gather,hs.head,↓reduceIte] at shape
  exact ⟨pos,get,shape,congrArg Result.ok (key_eq (stamp := stamp)
    (actual := .Collective stamp.collective stamp.duplicate_ordinal (.Message pos)) ⟨pos,rfl,shape⟩)⟩

private def peersFrom (p : Profile) (j r k : Nat) :=
  ((List.range' r k).filter (· != p.head j)).map (Action.send j)

private theorem inputs_loop (h : p.valid = true) (hs : At p a j s)
    (hn : stamp.group_size.val = p.ranks)
    (k : Nat) (r : U32) (len : r.val + k = p.ranks)
    (ks : PKeys) (room : (keysOf ks).length + k < Usize.max) :
    ∃ out, scenario.compile.nvls.inputs_loop stamp s ks r = ok out ∧
      keysOf out = keysOf ks ++ (peersFrom p j r.val k).map (stageKey p a stamp) := by
  induction k generalizing ks r with
  | zero =>
    have stop : ¬ r < stamp.group_size := by scalar_tac
    rw [scenario.compile.nvls.inputs_loop.eq_def,ite_eq_right stop]
    exact ⟨ks,rfl,by simp [peersFrom]⟩
  | succ k ih =>
    have more : r < stamp.group_size := by scalar_tac
    obtain ⟨r',inc,rv⟩ := next_word (x := r) (by omega : r.val < p.ranks) (rank_bound h)
    rw [scenario.compile.nvls.inputs_loop.eq_def,ite_eq_left more]
    by_cases same : r.val = p.head j
    · have eq : r = s.head := UScalar.eq_of_val_eq (same.trans hs.head.symm)
      obtain ⟨out,run,ok⟩ := ih r' (by omega) ks (by omega)
      have stays : (r != s.head) = false := by simp [eq]
      refine ⟨out,by simp only [stays,Bool.false_eq_true,↓reduceIte,bind_ok,inc,run],?_⟩
      simp only [peersFrom,rv] at ok
      simpa [peersFrom,List.range'_succ,same] using ok
    · have ne : (r != s.head) = true := by rw [bne_iff_ne,ne_eq,UScalar.eq_equiv,hs.head]; exact same
      obtain ⟨pos,read,props⟩ := gather_refines hs r
      rw [Profile.gather,ite_eq_right same] at props
      have row : scenario.compile.nvls.key stamp pos = ok (stageKey p a stamp (.send j r.val)) :=
        congrArg Result.ok (key_eq (stamp := stamp)
          (actual := .Collective stamp.collective stamp.duplicate_ordinal (.Message pos)) ⟨pos,rfl,props⟩)
      obtain ⟨ks',push,keys⟩ := keys_push_spec ks (stageKey p a stamp (.send j r.val)) (by omega)
      obtain ⟨out,run,ok⟩ := ih r' (by omega) ks' (by rw [keys,List.length_append]; simp; omega)
      refine ⟨out,by simp only [ne,↓reduceIte,read,row,bind_ok,push,inc,run],?_⟩
      simp [ok,keys,peersFrom,List.range'_succ,rv,same]

theorem inputs_refines (h : p.valid = true) (hs : At p a j s)
    (hn : stamp.group_size.val = p.ranks) (ks : PKeys)
    (room : (keysOf ks).length + p.ranks < Usize.max) :
    ∃ out, scenario.compile.nvls.inputs stamp s ks = ok out ∧
      keysOf out = keysOf ks ++ (p.inputs j).map (stageKey p a stamp) := by
  simpa [scenario.compile.nvls.inputs,peersFrom,Profile.inputs,peers,List.range_eq_range'] using
    inputs_loop h hs hn p.ranks 0#u32 (by simp) ks room

end NvlsCompiler
