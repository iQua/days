import Proof.Tcp.Channel

/-! The two projections of the validator's single ordered event scan.
The first scans every event. The second scans the ACKs for one source,
including those after stop. Both use the extracted loop body. -/

namespace TcpProof.Runtime

open Aeneas Aeneas.Std Result RustTime Admit

set_option maxHeartbeats 750000

def scan (stop : U64) : Option U64 → List U64 → Result (Option U64)
  | f, [] => ok f
  | f, t :: ts => do
    let r ← validate.tcp.include_instant f t stop
    scan stop r.2 ts

theorem val_inj {x y : Option U64} (eq : x.map UScalar.val = y.map UScalar.val) : x = y := by
  cases x <;> cases y <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at eq ⊢
  exact UScalar.eq_of_val_eq eq

theorem scan_within (stop : U64) (ts : List U64) (f : Option U64) (h : Within stop f) :
    ∃ r, scan stop f ts = ok r ∧ Within stop r := by
  induction ts generalizing f with
  | nil => exact ⟨_,rfl,h⟩
  | cons t ts ih =>
    obtain ⟨b, f', run, _, _, valid⟩ := include_instant f t stop h
    simpa only [scan, run, bind_ok] using ih f' valid

/-- Once the first table element has been processed, later elements
cannot change it or bring an out-of-horizon table into this run. -/
theorem scan_later (stop t : U64) (ts : List U64) (least : ∀ u ∈ ts, t.val ≤ u.val) :
    let f := if t.val ≤ stop.val then some t else none
    scan stop f ts = ok f := by
  intro f
  have valid : Within stop f := by unfold f; split <;> simp_all [Within]
  induction ts with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨b, f', run, _, val, _⟩ := include_instant f u stop valid
    have le := least u (by simp)
    have same : f' = f := by
      have eq : f'.map UScalar.val = f.map UScalar.val := by
        rw [val]
        unfold f includeTime
        split_ifs <;> first | rfl | omega | simp [min_eq_left le]
      exact val_inj eq
    simp only [scan,run,bind_ok,same]
    exact ih (fun x hx => least x (List.mem_cons_of_mem _ hx))

def head (stop : U64) : List U64 → Option U64
  | [] => none
  | t :: _ => if t.val ≤ stop.val then some t else none

theorem scan_first (stop : U64) (ts : List U64)
    (sort : ts.Pairwise (fun t u => t.val ≤ u.val)) :
    scan stop none ts = ok (head stop ts) ∧ Within stop (head stop ts) := by
  cases ts with
  | nil => exact ⟨rfl,by simp [head,Within]⟩
  | cons t ts =>
    obtain ⟨b, f', run, _, val, valid⟩ := include_instant none t stop (by simp [Within])
    have same : f' = head stop (t :: ts) := by
      apply val_inj
      rw [val, head, includeTime]
      split <;> simp
    rw [same] at valid
    refine ⟨?_,valid⟩
    simp only [scan,run,bind_ok,same]
    exact scan_later stop t ts (List.pairwise_cons.mp sort).1

theorem index_valid (stop : ℕ) (imp : List Arrival) :
    ValidCounts (index stop imp) ∧ (index stop imp).total = imp.length := by
  induction imp using List.reverseRecOn with
  | nil => exact ⟨⟨le_rfl,le_rfl⟩,rfl⟩
  | append_singleton xs a ih =>
    simp only [index,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton]
    exact ⟨observe_valid _ _ _ _ ih.1, congrArg (· + 1) ih.2⟩

def countRow {T : Type} (get : core.ops.function.FnOnce T Unit Bool) (arg : Arrival → T)
    (stop : ℕ) (v : Result Acks) (a : Arrival) : Result Acks := do
  let c ← v
  c.observe get a.event.key.time_ns (a.inside stop) (arg a)

def emptyIndex : Acks := ⟨0#u64,0#u64,0#u64,0#u64⟩

theorem scan_index {T : Type} (get : core.ops.function.FnOnce T Unit Bool) (arg : Arrival → T)
    (stop : ℕ) (imp : List Arrival) (read : ∀ e ∈ imp, get.call_once (arg e) () = ok e.serial)
    (size : imp.length ≤ TcpStream.word) :
    ∃ a, imp.foldl (countRow get arg stop) (ok emptyIndex) = ok a ∧ counts a = index stop imp := by
  induction imp using List.reverseRecOn with
  | nil => exact ⟨_,rfl,rfl⟩
  | append_singleton xs e ih =>
    simp only [List.length_append,List.length_singleton] at size
    obtain ⟨a, run, val⟩ := ih (fun x hx => read x (by simp [hx])) (by omega)
    obtain ⟨valid,len⟩ := index_valid stop xs
    rw [← val] at valid len
    have space : a.total.val < TcpStream.word := lt_of_eq_of_lt len size
    obtain ⟨b, step, out, _⟩ := observe_refines get (arg e) a e.event.key.time_ns
      (e.inside stop) e.serial (read e (by simp)) valid space
    refine ⟨b,?_,?_⟩
    · simp only [List.foldl_append,run,List.foldl_cons,List.foldl_nil,countRow,bind_ok,step]
    · rw [out,val]
      simp only [index,List.foldl_append,List.foldl_cons,List.foldl_nil,Arrival.atNs]

end TcpProof.Runtime
