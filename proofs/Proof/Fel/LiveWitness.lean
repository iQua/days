import Proof.Fel.Instances
import Proof.Fel.Diagnose
import Proof.Fel.Pull
import Proof.Fel.Witness

/-! # Instantiating the live calls on the checked TCP cut -/

namespace FelProof.Live.Sample

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor Lists
open FelProof.Witness

def unmarked : Mark := fun _ => false

def rawRemote (i : Nat) : Raw :=
  { key := { time_ns := 1117#u64, phase := 0#u16, origin_node := word i, origin_seq := 4#u64 }
    target := word (routes[i]?.getD 0), kind := .RemoteArrival, payload := word i }

def completions : L := (List.range 16).map rawTx ++ (List.range 16).map rawRemote
def timeouts : L := recordedTimers.map Recorded.event
def rawCut : L := completions ++ timeouts
def small : Small L L := { heap := completions, timers := timeouts }

set_option maxRecDepth 8192 in
theorem cut_rep : Rep (store.small unmarked small) pending := by
  obtain ⟨_, _, _, _, valid, _⟩ := live_cut
  have sh : Shape (store.small unmarked small) := by
    constructor
    · unfold Ordered; decide +kernel
    · unfold Ordered; decide +kernel
    · intro a ha
      refine ⟨?_, .inl rfl⟩
      have h : ∀ e ∈ (store.small unmarked small).heap, e.kind ≠ .retransmissionTimeout := by
        decide +kernel
      exact h a ha
    · intro a ha
      have h : ∀ e ∈ (store.small unmarked small).timers, e.kind = .retransmissionTimeout := by
        decide +kernel
      exact ⟨h a ha, Nat.zero_le _⟩
    · simp [Store.small]
  have eq : (store.small unmarked small).contents = pending := by decide +kernel
  exact ⟨sh, valid.valid, by rw [eq], valid.fits, fun _ => by decide +kernel⟩

set_option maxRecDepth 8192 in
/-- Reconstruct the 48 raw input records and load through the extracted
    loop with its real insertion body. -/
theorem cut_loader :
    captured.pending = (rawCut.map (project unmarked)).map fields ∧
    ∃ out, scalar.load_events (loader unmarked).next (loader unmarked).fresh
      (loader unmarked).put rawCut [] (.Small {heap := [], timers := []}) = ok (.Ok (), out) ∧
      store.models unmarked out pending := by
  have eq : rawCut.map (project unmarked) = pending := by decide +kernel
  have size : rawCut.length ≤ Usize.max := by
    change 48 ≤ Usize.max
    scalar_tac
  have view : store.view unmarked (.Small {heap := [], timers := []}) (empty rawCut.length) := by
    change empty 48 = _
    simp [empty, Store.small, store]
  obtain ⟨result, out, call, done⟩ :=
    load_events store unmarked (loader unmarked) rawCut [] (.Small {heap := [], timers := []}) view rfl size
  have success : FelSpec.load pending = .ok pending := by
    obtain ⟨q, loaded, rq⟩ := load_sorted cut_rep.valid cut_rep.fits
    have corr := load_refines pending cut_rep.fits
    rw [loaded] at corr
    cases h : FelSpec.load pending with
    | error => rw [h] at corr; contradiction
    | ok ps =>
      rw [h] at corr
      have eqp : Rep q ps := corr
      rw [canonicalPending_eq_of_perm eqp.valid rq.valid (eqp.perm.symm.trans rq.perm)]
  change Loaded store unmarked out result (FelSpec.load (rawCut.map (project unmarked))) at done
  rw [eq, success] at done
  obtain ⟨rfl, q, viewed, good, _⟩ := done
  exact ⟨by rw [eq]; rfl, out, call, q, viewed, good⟩

/-- A single-bin reference move, used only on the one-event state below.
    It is never installed as an unconditional redistribution contract. -/
def oneBin (r : Radix L L) (b : Usize) (time : U64) : Result (Radix L L) := do
  let v ← Array.index_usize r.buckets b
  let cleared := { zero with last_time_ns := time, timers := r.timers }
  let (_, queue, now, _) ← fel.RadixFutureEvents.scatter_bucket heap timers cleared
    (alloc.vec.Vec.from [] (by simp)) v time 64#usize
  ok { queue with current := now.val }

theorem cut_pop :
    ∃ a out, fel.ScalarFutureEvents.pop_hot heap timers (storage oneBin) (.Small small) =
      ok (.Ok (some a), out) ∧ project unmarked a = tx 0 ∧
      store.models unmarked out pending.tail := by
  have size : pending.length ≤ Usize.max := by change 48 ≤ Usize.max; scalar_tac
  obtain ⟨item, out, q, run, head, view, rep, _⟩ := pop_hot store unmarked (storage oneBin)
    (bit_scan oneBin) (.Small small) _ _ rfl cut_rep size trivial
  cases item with
  | none => contradiction
  | some a => exact ⟨a, out, run, Option.some.inj head, q, view, rep⟩

/-- Keep the first completion's full key and change its payload. A raw
    insertion succeeds and the very next pop detects the duplicate. -/
def repeated : Raw := { rawTx 0 with payload := 27#u64 }

set_option maxRecDepth 8192 in
theorem cut_duplicate :
    ∃ mid raw out, fel.ScalarFutureEvents.insert_with heap timers allocate (.Small small) repeated () =
      ok (.Ok (), mid) ∧ fel.ScalarFutureEvents.pop_hot heap timers (storage oneBin) mid =
      ok (.Err (.DuplicateEventKey raw), out) ∧ key raw = (tx 0).key := by
  have room : pending.length < Usize.max := by change 48 < Usize.max; scalar_tac
  have plain : kind repeated.kind ≠ .retransmissionTimeout := by decide
  obtain ⟨mid, after, call, _, _, check⟩ :=
    insert_then_pop store unmarked (storage oneBin) allocate () (allocates _) (bit_scan oneBin)
      (.Small small) _ repeated pending rfl cut_rep (Nat.zero_le _) room plain
  have move : Movement store unmarked (storage oneBin) mid after := by
    have size : (store.hs small.heap).length ≤ Usize.max := by change 32 ≤ Usize.max; scalar_tac
    have skip : needsPromotion (store.small unmarked small) (project unmarked repeated) ≠ true := by
      decide +kernel
    obtain ⟨s, add, _⟩ := small_insert store unmarked small repeated
      (cut_rep.perm.length_eq.trans_lt room) (by simp [timerCollision, plain])
    rw [fel.ScalarFutureEvents.insert_with, needs_promotion store unmarked small repeated size,
      bind_ok, ite_eq_right skip, add, bind_ok] at call
    simp at call
    subst mid
    trivial
  have hit : key repeated.key ∈ pending.map Event.key ∧ ∀ e ∈ pending, key repeated.key ≤ e.key := by
    decide +kernel
  obtain ⟨raw, out, pop, eq⟩ := (check move).mpr hit
  exact ⟨mid, raw, out, call, pop, eq⟩

theorem cut_cancel :
    ∃ a out, fel.ScalarFutureEvents.remove_superseded_timer search.ops (.Small small) request =
      ok (.Ok a, out) ∧ project unmarked a = Witness.timeout 0 ∧
      store.models unmarked out (pending.erase (Witness.timeout 0)) := by
  have found : cancelledTimer (tx 0) (some timer) pending = some (Witness.timeout 0) := by
    decide +kernel
  obtain ⟨result, out, call, done⟩ :=
    Live.cancel_refines store unmarked search request (tx 0) timer ⟨rfl,rfl,rfl⟩
      (.Small small) pending ⟨_,rfl,cut_rep⟩
  rw [found] at done
  obtain ⟨a, rfl, eq, rep, _⟩ := done
  exact ⟨a, out, call, eq, rep⟩

/-- On the first completion of the actual cut, even a singleton radix
    queue requires a nontrivial pull before returning the minimum. -/
theorem cut_radix :
    ∃ r out a, fel.RadixFutureEvents.insert heap timers zero (rawTx 0) = ok (.Ok (),r) ∧
      fel.ScalarFutureEvents.pop_hot heap timers (storage oneBin) (.Radix r) =
        ok (.Ok (some a),out) ∧ project unmarked a = tx 0 ∧ store.models unmarked out [] := by
  have size : 1 ≤ Usize.max := by scalar_tac
  have before : store.radix unmarked zero [] = empty 513 := by
    simp [Store.radix, store, zero, empty]
  obtain ⟨r, ys, call, good, eq⟩ :=
    radix_insert store unmarked zero [] (rawTx 0) (empty_bins _) (Nat.zero_le _)
      (by rw [before]; exact size) (by rw [before]; exact List.nodup_singleton _)
  let a := project unmarked (rawTx 0)
  have tag : a.kind ≠ .retransmissionTimeout := by decide
  have gt : 0 < a.key.timeNs := by decide +kernel
  let idx := bucket 0 a.key.timeNs
  have layout : store.radix unmarked r ys =
      { floor := some 0, later := [(idx,a)] } := by
    rw [eq, before]
    change (empty 513).put a = _
    simp [Layout.put, Layout.base, empty, tag, gt, idx]
  have entries : ys = [(idx,a)] := congrArg Layout.later layout
  subst ys
  have valid : Rep (store.radix unmarked r [(idx,a)]) [a] := by
    rw [eq, before]
    exact put_rep (empty_rep _) (by simp) (Nat.zero_le _) (fits _ _)
      (by simp [needsPromotion, empty])
  have move : Move store unmarked (storage oneBin) r [(idx,a)] := by
    apply move_of_adapter store unmarked (storage oneBin) good valid.toShape size
    intro b t _ low _
    have coords : idx = b.val ∧ a.key.timeNs = t.val := by
      simpa [lowest, cachedMin, times, bin] using low
    have bound : b.val < 64 := coords.1 ▸ bucket_range gt (fits unmarked (rawTx 0))
    have inside : b.val < r.buckets.val.length := by simpa using bound
    obtain ⟨v, get, veq⟩ := Protocols.success
      (Array.index_usize_spec r.buckets b (by simpa using bound))
    have single : v.val.map (project unmarked) = [a] := by
      rw [veq]
      simpa [bin, coords.1] using good.bins b.val inside
    let cleared := { zero with last_time_ns := t, timers := r.timers }
    let init : Scan L L := ⟨0#usize, cleared, alloc.vec.Vec.from [] (by simp), v⟩
    have vacant : Placed unmarked cleared [] :=
      ⟨(empty_bins unmarked).bins, (empty_bins unmarked).cached⟩
    have source : buffer unmarked r b.val = [a] := by
      simpa [bin, coords.1] using good.buffer_perm b.val
    have staged : Detached unmarked r b.val t.val 64#usize init := by
      refine ⟨rfl, .inr rfl, rfl, single.trans source.symm, ?_, ?_, rfl, rfl⟩
      · intro i
        have blank : buffer unmarked cleared i = [] := (vacant.buffer_perm i).eq_nil
        change buffer unmarked cleared i = _
        rw [blank]
        split
        · rfl
        next neq => simpa [bin, coords.1, Ne.symm neq] using (good.buffer_perm i).symm
      · have emptyCache := good.cached.clear bound
        rw [show otherBins [(idx,a)] b.val = [] by simp [otherBins, coords.1]] at emptyCache
        change cache cleared = _
        exact cache_unique vacant.cached emptyCache
    refine ⟨64#usize, init, staged, ?_⟩
    intro after step _ effect
    let out := { after.r with current := after.now.val }
    refine ⟨out, ?_, ?_, .refl _, ?_, rfl, rfl, rfl⟩
    · change oneBin r b t = _
      simp only [oneBin, get, bind_ok]
      change (fel.RadixFutureEvents.scatter_bucket store.heap store.map init.r init.now init.src t
        64#usize >>= _) = _
      simp only [step, bind_tc_ok, Scan.result, out]
      rfl
    · change Ordered (after.now.val.map (project unmarked))
      rw [effect.now, staged.empty, staged.src, source]
      simp [Ordered, atTime, coords.2]
    · intro i
      have never : ¬(i = (64#usize).val ∧ i < 64) := by
        change ¬(i = 64 ∧ i < 64)
        omega
      rw [Scan.bin, ite_eq_right never]
      rfl
  obtain ⟨item, out, q, run, head, view, rest, _⟩ := pop_hot store unmarked (storage oneBin)
    (bit_scan oneBin) (.Radix r) _ [a] ⟨_,good,rfl⟩ valid size move
  cases item with
  | none => contradiction
  | some x => exact ⟨r, out, x, call, run, Option.some.inj head, q, view, rest⟩

end FelProof.Live.Sample
