import Proof.Time.Funs
import Proof.Tcp.Stream
import Proof.Words
import Mathlib.Data.Nat.Find

/-! The sender's segment ledger (`tcp_ledger.rs`). The per-flow steps `record` and
`acknowledge` are generic over the ordered-map trait `Segments`; `MapContract` states what
`BTreeMap` provides (a sorted association list), and the proofs cover the ledger logic around
it. On validation's queue domain a cumulative ACK is exactly `TcpStream.acknowledge`: entirely
acknowledged segments are removed and a partly acknowledged one is trimmed to begin at the ACK
(RFC 9293 §3.10.7.4, RFC 1122 §4.2.2.15); the domain is preserved. -/

namespace TcpProof.Ledger

open Aeneas Aeneas.Std Result RustTime TcpStream

abbrev D := image.PacketDescriptor

/-- A recorded segment's length. -/
def size (d : D) : ℕ := d.size_bytes.val

/-- A 64-bit word from a natural number below `2 ^ 64`. -/
def word64 (n : ℕ) : U64 := ⟨BitVec.ofNat 64 n⟩

theorem word64_val {n : ℕ} (h : n < 2 ^ 64) : (word64 n).val = n := by
  show (BitVec.ofNat 64 n).toNat = n
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- The same TCP segment without its first `k` bytes. -/
def cut (d : D) (k : ℕ) : D :=
  match d.kind with
  | .TcpData h => { d with size_bytes := word64 (size d - k),
                           kind := .TcpData { h with sequence := word64 (h.sequence.val + k) } }
  | _ => d

/-! ### The ordered-map contract -/

/-- `BTreeMap<u64, PacketDescriptor>` as a sorted association list `view`. -/
structure MapContract {S : Type} (ops : tcp_ledger.Segments S) (view : S → List (ℕ × D)) :
    Prop where
  is_empty : ∀ m, ops.is_empty m = ok (view m).isEmpty
  sorted : ∀ m, (view m).Pairwise (fun a b => a.1 < b.1)
  fits : ∀ m, ∀ e ∈ view m, e.1 < 2 ^ 64
  split_off : ∀ m (k : U64), ∃ hi lo, ops.split_off m k = ok (hi, lo) ∧
    view hi = (view m).filter (fun e => decide (k.val ≤ e.1)) ∧
    view lo = (view m).filter (fun e => decide (e.1 < k.val))
  pop_none : ∀ m, view m = [] → ∃ m', ops.pop_last m = ok (none, m') ∧ view m' = []
  pop_some : ∀ m init (e : ℕ × D), view m = init ++ [e] →
    ∃ m', ops.pop_last m = ok (some (word64 e.1, e.2), m') ∧ view m' = init
  get : ∀ m (k : U64), ops.get m k = ok (((view m).find? (fun e => decide (e.1 = k.val))).map Prod.snd)
  insert : ∀ m (k : U64) (d : D), ∃ m', ops.insert m k d =
      ok ((((view m).find? (fun e => decide (e.1 = k.val))).map Prod.snd), m') ∧
    view m' = TcpStream.record k.val d (view m)
  first_from : ∀ m (k : U64), ∃ o, ops.first_from m k = ok o ∧
    o.map (fun p => (p.1.val, p.2)) = (view m).find? (fun e => decide (k.val ≤ e.1))

/-! ### List facts -/

theorem filter_split (k : ℕ) (q : List (ℕ × D)) (s : q.Pairwise (fun a b => a.1 < b.1)) :
    q = q.filter (fun e => decide (e.1 < k)) ++ q.filter (fun e => decide (k ≤ e.1)) := by
  induction q with
  | nil => rfl
  | cons e q ih =>
    rw [List.pairwise_cons] at s
    by_cases h : e.1 < k
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.cons_append,
        show ¬k ≤ e.1 by omega, decide_false, Bool.false_eq_true]
      rw [← ih s.2]
    · have none : q.filter (fun e => decide (e.1 < k)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; have := s.1 x hx; simp; omega
      have all : q.filter (fun e => decide (k ≤ e.1)) = q := by
        rw [List.filter_eq_self]; intro x hx; have := s.1 x hx; simp; omega
      simp [h, show k ≤ e.1 by omega, none, all]

theorem tiles_keys {a b : ℕ} {T : List (ℕ × D)} (t : Tiles size a T b) :
    a ≤ b ∧ ∀ e ∈ T, a ≤ e.1 ∧ e.1 + size e.2 ≤ b := by
  induction T generalizing a with
  | nil => simp only [Tiles] at t; subst t; simp
  | cons e T ih =>
    obtain ⟨s, p, rest⟩ := t
    obtain ⟨ab, keys⟩ := ih rest
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := keys x hx; omega

theorem record_front (k : ℕ) (d : D) (L : List (ℕ × D)) (h : ∀ e ∈ L, k < e.1) :
    TcpStream.record k d L = (k, d) :: L := by
  cases L with
  | nil => rfl
  | cons e L => simp [TcpStream.record, h e (List.mem_cons_self ..)]

/-- Acknowledging `k` over tiles of `[a, b)` with `a ≤ k ≤ b`: either one segment straddles `k`
and is trimmed, or every segment below `k` ends by `k`. -/
theorem tiles_ack {a b k : ℕ} {T : List (ℕ × D)} (t : Tiles size a T b) (ak : a ≤ k)
    (kb : k ≤ b) :
    (∃ lo s d, T.filter (fun e => decide (e.1 < k)) = lo ++ [(s, d)] ∧ s < k ∧ k < s + size d ∧
        (∀ e ∈ T.filter (fun e => decide (k ≤ e.1)), s + size d ≤ e.1) ∧ s + size d ≤ b ∧
        TcpStream.acknowledge size cut k T =
          (k, cut d (k - s)) :: T.filter (fun e => decide (k ≤ e.1)) ∧
        Tiles size (s + size d) (T.filter (fun e => decide (k ≤ e.1))) b) ∨
    ((∀ init (e : ℕ × D), T.filter (fun e => decide (e.1 < k)) = init ++ [e] →
        e.1 + size e.2 ≤ k) ∧
      TcpStream.acknowledge size cut k T = T.filter (fun e => decide (k ≤ e.1)) ∧
      Tiles size k (T.filter (fun e => decide (k ≤ e.1))) b) := by
  induction T generalizing a with
  | nil =>
    right
    simp only [Tiles] at t
    refine ⟨by simp, by simp [TcpStream.acknowledge], ?_⟩
    simp only [List.filter_nil, Tiles]; omega
  | cons e T ih =>
    obtain ⟨s, p, rest⟩ := t
    obtain ⟨-, keys⟩ := tiles_keys rest
    by_cases whole : e.1 + size e.2 ≤ k
    · have lt : e.1 < k := by omega
      have drop : TcpStream.acknowledge size cut k (e :: T) = TcpStream.acknowledge size cut k T := by
        simp [TcpStream.acknowledge, whole]
      rw [drop]
      have lo : (e :: T).filter (fun e => decide (e.1 < k)) =
          e :: T.filter (fun e => decide (e.1 < k)) := by simp [lt]
      have hi : (e :: T).filter (fun e => decide (k ≤ e.1)) = T.filter (fun e => decide (k ≤ e.1)) := by
        simp [show ¬k ≤ e.1 by omega]
      rw [lo, hi]
      rcases ih rest whole with ⟨lo', s', d', eq, a1, a2, a3, a4, a5, a6⟩ | ⟨last, eq, a6⟩
      · left; exact ⟨e :: lo', s', d', by rw [eq]; rfl, a1, a2, a3, a4, a5, a6⟩
      · right
        refine ⟨fun init x h => ?_, eq, a6⟩
        cases hT : T.filter (fun e => decide (e.1 < k)) with
        | nil =>
          rw [hT] at h
          have hx : x = e := by
            have := congrArg List.getLast? h; simp at this; exact this.symm
          rw [hx]; exact whole
        | cons y ys =>
          rw [hT] at h
          obtain ⟨init', -, h'⟩ : ∃ init', init = e :: init' ∧ y :: ys = init' ++ [x] := by
            rcases List.cons_eq_append_iff.mp h with ⟨rfl, hx⟩ | ⟨init', rfl, hx⟩
            · simp at hx
            · exact ⟨init', rfl, hx⟩
          exact last init' x (by rw [hT]; exact h')
    · by_cases straddle : e.1 < k
      · left
        have tail : ∀ x ∈ T, k < x.1 := fun x hx => by have := keys x hx; omega
        have none : T.filter (fun e => decide (e.1 < k)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; have := tail x hx; simp; omega
        have all : T.filter (fun e => decide (k ≤ e.1)) = T := by
          rw [List.filter_eq_self]; intro x hx; have := tail x hx; simp; omega
        have hi : (e :: T).filter (fun e => decide (k ≤ e.1)) = T := by
          simp [show ¬k ≤ e.1 by omega, all]
        refine ⟨[], e.1, e.2, by simp [straddle, none], straddle, by omega, ?_, ?_, ?_, ?_⟩
        · rw [hi]; intro x hx; have := keys x hx; omega
        · have := tiles_keys rest; omega
        · simp [TcpStream.acknowledge, whole, straddle, show ¬k ≤ e.1 by omega, all]
        · rw [hi]; exact rest
      · right
        have ek : e.1 = k := by omega
        have tail : ∀ x ∈ T, k < x.1 := fun x hx => by have := keys x hx; omega
        have none : T.filter (fun e => decide (e.1 < k)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; have := tail x hx; simp; omega
        have all : T.filter (fun e => decide (k ≤ e.1)) = T := by
          rw [List.filter_eq_self]; intro x hx; have := tail x hx; simp; omega
        have hi : (e :: T).filter (fun e => decide (k ≤ e.1)) = e :: T := by
          simp [show k ≤ e.1 by omega, all]
        refine ⟨fun init x h => ?_, ?_, ?_⟩
        · simp [straddle, none] at h
        · simp [TcpStream.acknowledge, whole, straddle, show k ≤ e.1 by omega, all]
        · rw [hi, ← ek]; exact ⟨rfl, p, rest⟩

/-- Validation's domain for one flow's ledger with cumulative ACK `una` and next sequence
`nxt`: `TcpStream.QueueAdmitted`, every entry a TCP data segment recorded under its own
sequence number, and every length positive (validation refuses empty packets). -/
structure Admitted (una nxt : ℕ) (q : List (ℕ × D)) : Prop where
  queue : QueueAdmitted size una nxt q
  data : ∀ e ∈ q, ∃ h, e.2.kind = .TcpData h ∧ h.sequence.val = e.1
  pos : ∀ e ∈ q, 0 < size e.2

theorem ack_keep {k : ℕ} {L : List (ℕ × D)} (h : ∀ e ∈ L, k ≤ e.1 ∧ 0 < size e.2) :
    TcpStream.acknowledge size cut k L = L := by
  cases L with
  | nil => rfl
  | cons e L =>
    have := h e (List.mem_cons_self ..)
    simp [TcpStream.acknowledge, show ¬e.1 + size e.2 ≤ k by omega, show ¬e.1 < k by omega]

theorem ack_append {k : ℕ} (T U : List (ℕ × D)) (h : ∀ e ∈ U, k ≤ e.1 ∧ 0 < size e.2) :
    TcpStream.acknowledge size cut k (T ++ U) = TcpStream.acknowledge size cut k T ++ U := by
  induction T with
  | nil => exact ack_keep h
  | cons e T ih =>
    simp only [List.cons_append, TcpStream.acknowledge]
    split_ifs
    · exact ih
    · rfl
    · rfl

/-- The view of the ledger after `acknowledge`, when the ACK lies within the sent bytes. -/
theorem acknowledge_refines {S : Type} {ops : tcp_ledger.Segments S} {view : S → List (ℕ × D)}
    (c : MapContract ops view) (m : S) (flow : event.FlowId) (ack : U64) {una nxt : ℕ}
    (adm : Admitted una nxt (view m)) (le : ack.val ≤ nxt) :
    ∃ m', tcp_ledger.acknowledge ops m flow ack = ok (core.result.Result.Ok (), m') ∧
      view m' = TcpStream.acknowledge size cut ack.val (view m) := by
  set q := view m with hq
  obtain ⟨⟨keys, tiles⟩, data, pos⟩ := adm
  have sorted := c.sorted m
  rw [← hq] at sorted
  set T := q.filter (fun e => decide (e.1 < nxt)) with hT
  set U := q.filter (fun e => decide (nxt ≤ e.1)) with hU
  have qTU : q = T ++ U := filter_split nxt q sorted
  have memT : ∀ e ∈ T, e ∈ q := fun e he => List.mem_of_mem_filter he
  have memU : ∀ e ∈ U, e ∈ q := fun e he => List.mem_of_mem_filter he
  have Ukeys : ∀ e ∈ U, nxt ≤ e.1 := fun e he => by simpa using (List.mem_filter.mp he).2
  obtain ⟨hi, lo, split, hiv, lov⟩ := c.split_off m ack
  unfold tcp_ledger.acknowledge
  simp only [split, bind_ok, uncurry]
  have Ulo : U.filter (fun e => decide (e.1 < ack.val)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; have := Ukeys x hx; simp; omega
  have Uhi : U.filter (fun e => decide (ack.val ≤ e.1)) = U := by
    rw [List.filter_eq_self]; intro x hx; have := Ukeys x hx; simp; omega
  rw [← hq, qTU, List.filter_append, Ulo, List.append_nil] at lov
  rw [← hq, qTU, List.filter_append, Uhi] at hiv
  have Upos : ∀ e ∈ U, ack.val ≤ e.1 ∧ 0 < size e.2 :=
    fun e he => ⟨by have := Ukeys e he; omega, pos e (memU e he)⟩
  rw [qTU, ack_append T U Upos]
  by_cases below : ack.val < una
  · -- A duplicate ACK below the cumulative ACK removes nothing.
    have Tlo : T.filter (fun e => decide (e.1 < ack.val)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; have := keys x (memT x hx); simp; omega
    have Thi : T.filter (fun e => decide (ack.val ≤ e.1)) = T := by
      rw [List.filter_eq_self]; intro x hx; have := keys x (memT x hx); simp; omega
    rw [Tlo] at lov
    obtain ⟨m2, pop, -⟩ := c.pop_none lo lov
    simp only [pop, bind_ok, uncurry]
    refine ⟨hi, rfl, ?_⟩
    rw [hiv, Thi, ack_keep (fun e he => ⟨by have := keys e (memT e he); omega, pos e (memT e he)⟩)]
  have ak : una ≤ ack.val := by omega
  rcases tiles_ack tiles ak le with ⟨lo', s, d, eq, sk, ks, after, sb, spec, -⟩ | ⟨last, spec, -⟩
  · -- One segment straddles the ACK: it is trimmed to begin there.
    rw [eq] at lov
    obtain ⟨m2, pop, -⟩ := c.pop_some lo lo' (s, d) lov
    simp only [pop, bind_ok, uncurry]
    have mem : (s, d) ∈ q := by
      have : (s, d) ∈ T.filter (fun e => decide (e.1 < ack.val)) := by rw [eq]; simp
      exact memT _ (List.mem_of_mem_filter this)
    have sfit : s < 2 ^ 64 := c.fits m _ mem
    have sv : (word64 s).val = s := word64_val sfit
    obtain ⟨acked, sub, av⟩ := Protocols.success (U64.sub_spec (x := ack) (y := word64 s)
      (by rw [sv]; omega))
    rw [sv] at av
    simp only [sub, bind_ok]
    have lt : acked < d.size_bytes := by
      show acked.val < d.size_bytes.val; have := av.1; unfold size at ks; omega
    rw [if_pos lt]
    obtain ⟨rest, sub2, rv⟩ := Protocols.success (U64.sub_spec (x := d.size_bytes) (y := acked)
      (by have := av.1; unfold size at ks; omega))
    simp only [sub2, bind_ok]
    obtain ⟨h, kind, hseq⟩ := data _ mem
    simp only at kind hseq
    simp only [kind]
    have hiKeys : ∀ e ∈ view hi, ack.val < e.1 := by
      intro e he
      rw [hiv] at he
      rcases List.mem_append.mp he with he | he
      · have := after e he; omega
      · have := Ukeys e he; have := (tiles_keys tiles).2 (s, d) (List.mem_of_mem_filter (by
          rw [eq] at *; simp)); simp at this; omega
    have none : (view hi).find? (fun e => decide (e.1 = ack.val)) = none := by
      rw [List.find?_eq_none]; intro e he; have := hiKeys e he; simp; omega
    rw [c.get hi ack, none]
    simp only [Option.map_none]
    obtain ⟨m3, ins, iv⟩ := c.insert hi ack
      { d with size_bytes := rest, kind := image.PacketKind.TcpData { h with sequence := ack } }
    rw [none] at ins
    simp only [Option.map_none] at ins
    simp only [ins, bind_ok, uncurry]
    refine ⟨m3, rfl, ?_⟩
    rw [iv, record_front _ _ _ hiKeys, hiv, spec]
    simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    simp only [cut, kind]
    have afit : ack.val < 2 ^ 64 := by have := ack.hBounds; simpa using this
    congr 1
    · apply UScalar.eq_of_val_eq
      rw [word64_val (by have := d.size_bytes.hBounds; unfold size; simp at this ⊢; omega), rv.1, av.1]
      rfl
    · congr 2
      apply UScalar.eq_of_val_eq
      rw [word64_val (by rw [hseq]; omega), hseq]; omega
  · -- Every segment below the ACK ends by it: they are removed.
    cases hlo : T.filter (fun e => decide (e.1 < ack.val)) with
    | nil =>
      rw [hlo] at lov
      obtain ⟨m2, pop, -⟩ := c.pop_none lo lov
      simp only [pop, bind_ok, uncurry]
      exact ⟨hi, rfl, by rw [hiv, spec]⟩
    | cons y ys =>
      obtain ⟨init, e, split⟩ : ∃ init e, y :: ys = init ++ [e] :=
        ⟨(y :: ys).dropLast, (y :: ys).getLast (List.cons_ne_nil _ _),
          (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
      have ends := last init e (by rw [hlo, split])
      rw [hlo, split] at lov
      obtain ⟨m2, pop, -⟩ := c.pop_some lo init e lov
      simp only [pop, bind_ok, uncurry]
      have mem : e ∈ q := by
        have : e ∈ T.filter (fun e => decide (e.1 < ack.val)) := by rw [hlo, split]; simp
        exact memT _ (List.mem_of_mem_filter this)
      have efit : e.1 < 2 ^ 64 := c.fits m _ mem
      have ev : (word64 e.1).val = e.1 := word64_val efit
      have elt : e.1 < ack.val := by
        have : e ∈ T.filter (fun e => decide (e.1 < ack.val)) := by rw [hlo, split]; simp
        simpa using (List.mem_filter.mp this).2
      obtain ⟨acked, sub, av⟩ := Protocols.success (U64.sub_spec (x := ack) (y := word64 e.1)
        (by rw [ev]; omega))
      rw [ev] at av
      simp only [sub, bind_ok]
      have nlt : ¬acked < e.2.size_bytes := by
        show ¬acked.val < e.2.size_bytes.val; have := av.1; unfold size at ends; omega
      rw [if_neg nlt]
      exact ⟨hi, rfl, by rw [hiv, spec]⟩

/-! ### The queue domain is preserved -/

theorem cut_spec {d : D} {h : image.TcpDataHeader} (kind : d.kind = .TcpData h) {j : ℕ}
    (hj : h.sequence.val + j < 2 ^ 64) :
    size (cut d j) = size d - j ∧
      (cut d j).kind = .TcpData { h with sequence := word64 (h.sequence.val + j) } ∧
      (word64 (h.sequence.val + j)).val = h.sequence.val + j := by
  have sz : size d - j < 2 ^ 64 := by
    have := d.size_bytes.hBounds; unfold size; simp at this ⊢; omega
  refine ⟨?_, ?_, word64_val hj⟩
  · simp only [cut, kind, size]; exact word64_val sz
  · simp only [cut, kind]

/-- A cumulative ACK within the sent bytes keeps the ledger in validation's domain, now from the
ACK: the queue tiles `[ack, nxt)` and holds every byte not yet acknowledged. -/
theorem acknowledge_admitted {una nxt k : ℕ} {q : List (ℕ × D)} (adm : Admitted una nxt q)
    (sorted : q.Pairwise (fun a b => a.1 < b.1)) (hk : una ≤ k) (kn : k ≤ nxt)
    (kfit : k < 2 ^ 64) : Admitted k nxt (TcpStream.acknowledge size cut k q) := by
  obtain ⟨⟨keys, tiles⟩, data, pos⟩ := adm
  set T := q.filter (fun e => decide (e.1 < nxt)) with hT
  set U := q.filter (fun e => decide (nxt ≤ e.1)) with hU
  have qTU : q = T ++ U := filter_split nxt q sorted
  have memT : ∀ e ∈ T, e ∈ q := fun e he => List.mem_of_mem_filter he
  have memU : ∀ e ∈ U, e ∈ q := fun e he => List.mem_of_mem_filter he
  have Ukeys : ∀ e ∈ U, nxt ≤ e.1 := fun e he => by simpa using (List.mem_filter.mp he).2
  have Tkeys : ∀ e ∈ T, e.1 < nxt := fun e he => by simpa using (List.mem_filter.mp he).2
  have Upos : ∀ e ∈ U, k ≤ e.1 ∧ 0 < size e.2 :=
    fun e he => ⟨by have := Ukeys e he; omega, pos e (memU e he)⟩
  have hiMem : ∀ e ∈ T.filter (fun e => decide (k ≤ e.1)), e ∈ q ∧ k ≤ e.1 ∧ e.1 < nxt :=
    fun e he => ⟨memT e (List.mem_of_mem_filter he), by simpa using (List.mem_filter.mp he).2,
      Tkeys e (List.mem_of_mem_filter he)⟩
  have below : ∀ L : List (ℕ × D), (∀ e ∈ L, e.1 < nxt) →
      (L ++ U).filter (fun e => decide (e.1 < nxt)) = L := by
    intro L hL
    rw [List.filter_append, List.filter_eq_self.mpr (fun e he => by simpa using hL e he),
      List.filter_eq_nil_iff.mpr (fun e he => by have := Ukeys e he; simp; omega), List.append_nil]
  rw [qTU, ack_append T U Upos]
  rcases tiles_ack tiles hk kn with ⟨lo', s, d, eq, sk, ks, after, sb, spec, rest⟩ |
      ⟨-, spec, rest⟩
  · rw [spec]
    have mem : (s, d) ∈ q := by
      have : (s, d) ∈ T.filter (fun e => decide (e.1 < k)) := by rw [eq]; simp
      exact memT _ (List.mem_of_mem_filter this)
    obtain ⟨h, kind, hseq⟩ := data _ mem
    simp only at kind hseq
    obtain ⟨csz, ckind, cval⟩ := cut_spec (j := k - s) kind (by rw [hseq]; omega)
    have kn' : k < nxt := by omega
    refine ⟨⟨fun e he => ?_, ?_⟩, fun e he => ?_, fun e he => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact le_refl _
      · rcases List.mem_append.mp he with he | he
        · exact (hiMem e he).2.1
        · exact (Upos e he).1
    · rw [List.cons_append, List.filter_cons, if_pos (by simpa using kn'),
        below _ (fun e he => (hiMem e he).2.2)]
      refine ⟨rfl, by rw [csz]; omega, ?_⟩
      rw [csz, show k + (size d - (k - s)) = s + size d by omega]; exact rest
    · rcases List.mem_cons.mp he with rfl | he
      · refine ⟨_, ckind, ?_⟩; simp only; rw [cval, hseq]; omega
      · rcases List.mem_append.mp he with he | he
        · exact data e (hiMem e he).1
        · exact data e (memU e he)
    · rcases List.mem_cons.mp he with rfl | he
      · simp only; rw [csz]; omega
      · rcases List.mem_append.mp he with he | he
        · exact pos e (hiMem e he).1
        · exact pos e (memU e he)
  · rw [spec]
    refine ⟨⟨fun e he => ?_, ?_⟩, fun e he => ?_, fun e he => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact (hiMem e he).2.1
      · exact (Upos e he).1
    · rw [below _ (fun e he => (hiMem e he).2.2)]; exact rest
    · rcases List.mem_append.mp he with he | he
      · exact data e (hiMem e he).1
      · exact data e (memU e he)
    · rcases List.mem_append.mp he with he | he
      · exact pos e (hiMem e he).1
      · exact pos e (memU e he)

/-- After acknowledging below the next sequence, the queue holds a segment at the ACK (the one
a retransmission sends). -/
theorem segment_at_ack {k nxt : ℕ} {q : List (ℕ × D)} (adm : Admitted k nxt q) (lt : k < nxt) :
    ∃ d, (k, d) ∈ q := by
  obtain ⟨⟨-, tiles⟩, -, -⟩ := adm
  cases h : q.filter (fun e => decide (e.1 < nxt)) with
  | nil => rw [h] at tiles; simp only [Tiles] at tiles; omega
  | cons e r =>
    rw [h] at tiles
    obtain ⟨s, -, -⟩ := tiles
    have : e ∈ q.filter (fun e => decide (e.1 < nxt)) := by rw [h]; simp
    exact ⟨e.2, by rw [← s]; exact List.mem_of_mem_filter this⟩

/-! ### Recording a sent segment -/

/-- The recorded copy of a sent segment: CE belongs to the live wire copy alone. -/
def unmarked (d : D) : D := { d with ecn_marked := false }

theorem find_key {s : ℕ} {q : List (ℕ × D)} (sorted : q.Pairwise (fun a b => a.1 < b.1)) {e : D}
    (h : (s, e) ∈ q) : q.find? (fun x => decide (x.1 = s)) = some (s, e) := by
  induction q with
  | nil => simp at h
  | cons x q ih =>
    rw [List.pairwise_cons] at sorted
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := sorted.1 _ h
      simp only [List.find?_cons, show ¬x.1 = s by omega, decide_false]
      exact ih sorted.2 h

/-- `record` stores the unmarked segment at its sequence number, as `TcpStream.record` does, and
refuses exactly a recorded segment of a different length there (`TcpStream.Conflicts`). -/
theorem record_refines {S : Type} {ops : tcp_ledger.Segments S} {view : S → List (ℕ × D)}
    (c : MapContract ops view) (m : S) (packet : D) (sequence : U64) :
    ∃ r m', tcp_ledger.record ops m packet sequence = ok (r, m') ∧
      view m' = TcpStream.record sequence.val (unmarked packet) (view m) ∧
      (r = core.result.Result.Ok () ↔ ¬Conflicts size sequence.val (unmarked packet) (view m)) := by
  obtain ⟨m', ins, iv⟩ := c.insert m sequence (unmarked packet)
  unfold tcp_ledger.record
  have sorted := c.sorted m
  have conf : Conflicts size sequence.val (unmarked packet) (view m) ↔
      ∃ e, (view m).find? (fun x => decide (x.1 = sequence.val)) = some (sequence.val, e) ∧
        size e ≠ size packet := by
    constructor
    · rintro ⟨e, he, ne⟩; exact ⟨e, find_key sorted he, ne⟩
    · rintro ⟨e, he, ne⟩
      exact ⟨e, by have := List.mem_of_find?_eq_some he; exact this, ne⟩
  simp only [unmarked] at ins iv conf ⊢
  simp only [ins, bind_ok, uncurry]
  cases hf : (view m).find? (fun x => decide (x.1 = sequence.val)) with
  | none =>
    refine ⟨_, m', rfl, iv, ?_⟩
    simp [conf, hf]
  | some p =>
    have key : p.1 = sequence.val := by
      have := List.find?_some hf; simpa using this
    obtain ⟨k, e⟩ := p
    simp only at key; subst key
    simp only [Option.map_some]
    by_cases ne : e.size_bytes = packet.size_bytes
    · simp only [ne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, m', rfl, iv, ?_⟩
      simp only [conf, hf, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', size, ne,
        ne_eq, not_true_eq_false, not_false_eq_true, iff_true]
    · have ne' : (e.size_bytes != packet.size_bytes) = true := by simpa using ne
      simp only [ne', ↓reduceIte]
      refine ⟨_, m', rfl, iv, ?_⟩
      simp only [conf, hf, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', size]
      constructor
      · intro h; cases h
      · intro h; exact absurd (fun x => ne (UScalar.eq_of_val_eq x)) h

/-! ### Normalization: nothing below the ACK survives -/

theorem record_mem {s : ℕ} {d : D} {L : List (ℕ × D)} {e : ℕ × D}
    (h : e ∈ TcpStream.record s d L) : e.1 = s ∨ e ∈ L := by
  induction L with
  | nil => simp [TcpStream.record] at h; exact Or.inl (by rw [h])
  | cons x L ih =>
    simp only [TcpStream.record] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Whatever TCP data segments the ledger held, a successful `acknowledge` leaves none below the
ACK. This is the normalization validation applies to an imported ledger before checking it. -/
theorem acknowledge_keys {S : Type} {ops : tcp_ledger.Segments S} {view : S → List (ℕ × D)}
    (c : MapContract ops view) (m : S) (flow : event.FlowId) (ack : U64) (m' : S)
    (data : ∀ e ∈ view m, ∃ h, e.2.kind = .TcpData h)
    (run : tcp_ledger.acknowledge ops m flow ack = ok (core.result.Result.Ok (), m')) :
    ∀ e ∈ view m', ack.val ≤ e.1 := by
  obtain ⟨hi, lo, split, hiv, lov⟩ := c.split_off m ack
  have hiKeys : ∀ e ∈ view hi, ack.val ≤ e.1 := fun e he => by
    rw [hiv] at he; simpa using (List.mem_filter.mp he).2
  unfold tcp_ledger.acknowledge at run
  simp only [split, bind_ok, uncurry] at run
  cases hl : view lo using List.reverseRecOn with
  | nil =>
    obtain ⟨m2, pop, -⟩ := c.pop_none lo hl
    simp only [pop, bind_ok, uncurry, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]; exact hiKeys
  | append_singleton init e =>
    obtain ⟨m2, pop, -⟩ := c.pop_some lo init e hl
    simp only [pop, bind_ok, uncurry] at run
    have mem : e ∈ view lo := by rw [hl]; simp
    rw [lov] at mem
    have elt : e.1 < ack.val := by simpa using (List.mem_filter.mp mem).2
    have mem' := List.mem_of_mem_filter mem
    have ev : (word64 e.1).val = e.1 := word64_val (c.fits m _ mem')
    obtain ⟨acked, sub, av⟩ := Protocols.success (U64.sub_spec (x := ack) (y := word64 e.1)
      (by rw [ev]; omega))
    simp only [sub, bind_ok] at run
    by_cases lt : acked < e.2.size_bytes
    · rw [if_pos lt] at run
      obtain ⟨rest, sub2, -⟩ := Protocols.success (U64.sub_spec (x := e.2.size_bytes) (y := acked)
        (by have : acked.val < e.2.size_bytes.val := lt; omega))
      simp only [sub2, bind_ok] at run
      obtain ⟨h, kind⟩ := data e mem'
      simp only [kind, c.get hi ack, bind_ok] at run
      split at run
      · obtain ⟨m3, ins, iv⟩ := c.insert hi ack
          { e.2 with size_bytes := rest, kind := image.PacketKind.TcpData { h with sequence := ack } }
        simp only [ins, bind_ok, uncurry, ok.injEq, Prod.mk.injEq] at run
        rw [← run.2, iv]
        intro x hx
        rcases record_mem hx with hx | hx
        · omega
        · exact hiKeys x hx
      · split at run
        · simp at run
        · simp only [ok.injEq, Prod.mk.injEq] at run; rw [← run.2]; exact hiKeys
    · rw [if_neg lt] at run
      simp only [ok.injEq, Prod.mk.injEq] at run; rw [← run.2]; exact hiKeys

/-! ### Recording keeps the queue domain -/

theorem record_replace {s : ℕ} {d e : D} {q : List (ℕ × D)}
    (sorted : q.Pairwise (fun a b => a.1 < b.1)) (mem : (s, e) ∈ q) :
    TcpStream.record s d q = q.map (fun x => if x.1 = s then (s, d) else x) := by
  induction q with
  | nil => simp at mem
  | cons x q ih =>
    rw [List.pairwise_cons] at sorted
    rcases List.mem_cons.mp mem with rfl | mem
    · have rest : q.map (fun x => if x.1 = s then (s, d) else x) = q := by
        rw [List.map_congr_left (g := id)]; · simp
        intro y hy; have := sorted.1 y hy; simp; omega
      simp [TcpStream.record, rest]
    · have lt := sorted.1 _ mem
      simp only at lt
      simp only [TcpStream.record, show ¬s < x.1 by omega, show ¬s = x.1 by omega, ↓reduceIte,
        List.map_cons, show ¬x.1 = s by omega, ih sorted.2 mem]

theorem tiles_replace {a b s : ℕ} {d : D} {q : List (ℕ × D)} (t : Tiles size a q b)
    (same : ∀ e, (s, e) ∈ q → size d = size e) :
    Tiles size a (q.map (fun x => if x.1 = s then (s, d) else x)) b := by
  induction q generalizing a with
  | nil => exact t
  | cons x q ih =>
    obtain ⟨xs, p, rest⟩ := t
    have tail := ih rest (fun e he => same e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons]
    split_ifs with h
    · have sz := same x.2 (by rw [← h]; exact List.mem_cons_self ..)
      have e1 : s = a := by rw [← h]; exact xs
      have e2 : s + size d = x.1 + size x.2 := by rw [← h, sz]
      exact ⟨e1, by rw [sz]; exact p, by rw [e2]; exact tail⟩
    · exact ⟨xs, p, tail⟩

/-- A retransmission records a recorded segment again with the same length: the queue domain is
unchanged. -/
theorem record_retransmit {una nxt s : ℕ} {d e : D} {q : List (ℕ × D)}
    (adm : Admitted una nxt q) (sorted : q.Pairwise (fun a b => a.1 < b.1)) (mem : (s, e) ∈ q)
    (same : size d = size e) (data : ∃ h, d.kind = .TcpData h ∧ h.sequence.val = s) :
    Admitted una nxt (TcpStream.record s d q) := by
  obtain ⟨⟨keys, tiles⟩, dq, pq⟩ := adm
  have uniq : ∀ e', (s, e') ∈ q → size d = size e' := by
    intro e' he'
    have : e' = e := by
      have h1 := find_key sorted mem; have h2 := find_key sorted he'
      rw [h1] at h2; simp at h2; exact h2.symm
    rw [this]; exact same
  rw [record_replace sorted mem]
  refine ⟨⟨fun p hp => ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    split_ifs with h
    · rw [← h]; exact keys y hy
    · exact keys y hy
  · rw [show (q.map (fun x => if x.1 = s then (s, d) else x)).filter (fun e => decide (e.1 < nxt)) =
        (q.filter (fun e => decide (e.1 < nxt))).map (fun x => if x.1 = s then (s, d) else x) by
      rw [List.filter_map]; congr 1; apply List.filter_congr; intro y _
      simp only [Function.comp]; split_ifs with h <;> simp [h]]
    exact tiles_replace tiles (fun e' he' => uniq e' (List.mem_of_mem_filter he'))
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split_ifs with h
    · exact data
    · exact dq y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split_ifs with h
    · rw [uniq y.2 (by rw [← h]; exact hy)]; exact pq y hy
    · exact pq y hy

theorem tiles_snoc {a b : ℕ} {T : List (ℕ × D)} (t : Tiles size a T b) (d : D)
    (pos : 0 < size d) : Tiles size a (T ++ [(b, d)]) (b + size d) := by
  induction T generalizing a with
  | nil => simp only [Tiles] at t; subst t; exact ⟨rfl, pos, rfl⟩
  | cons x T ih => obtain ⟨xs, p, rest⟩ := t; exact ⟨xs, p, ih rest⟩

/-- A fresh segment sent at the next sequence extends the queue domain to its end, when nothing
else is recorded at or after the next sequence (a recorded scheduled send at `nxt` of the same
length is replaced). -/
theorem record_fresh {una nxt : ℕ} {d : D} {q : List (ℕ × D)} (adm : Admitted una nxt q)
    (sorted : q.Pairwise (fun a b => a.1 < b.1))
    (beyond : ∀ e ∈ q, nxt ≤ e.1 → e.1 = nxt ∧ size e.2 = size d)
    (data : ∃ h, d.kind = .TcpData h ∧ h.sequence.val = nxt) (pos : 0 < size d) :
    Admitted una (nxt + size d) (TcpStream.record nxt d q) := by
  obtain ⟨⟨keys, tiles⟩, dq, pq⟩ := adm
  have qTU := filter_split nxt q sorted
  set T := q.filter (fun e => decide (e.1 < nxt))
  have Tk : ∀ e ∈ T, e.1 < nxt := fun e he => by simpa using (List.mem_filter.mp he).2
  have result : TcpStream.record nxt d q = T ++ [(nxt, d)] := by
    have rT : ∀ L : List (ℕ × D), (∀ e ∈ L, e.1 < nxt) → ∀ U : List (ℕ × D),
        (∀ e ∈ U, e.1 = nxt) → U.length ≤ 1 → TcpStream.record nxt d (L ++ U) = L ++ [(nxt, d)] := by
      intro L hL U hU len
      induction L with
      | nil =>
        cases U with
        | nil => rfl
        | cons u U =>
          have : U = [] := by simpa using len
          subst this
          simp [TcpStream.record, hU u (List.mem_cons_self ..)]
      | cons x L ih =>
        have hx := hL x (List.mem_cons_self ..)
        simp only [List.cons_append, TcpStream.record, show ¬nxt < x.1 by omega,
          show ¬nxt = x.1 by omega, ↓reduceIte]
        rw [ih (fun e he => hL e (List.mem_cons_of_mem _ he))]
    set U := q.filter (fun e => decide (nxt ≤ e.1))
    have Ueq : ∀ e ∈ U, e.1 = nxt := fun e he =>
      (beyond e (List.mem_of_mem_filter he) (by simpa using (List.mem_filter.mp he).2)).1
    have Ulen : U.length ≤ 1 := by
      have Us : U.Pairwise (fun a b => a.1 < b.1) := List.Pairwise.filter _ sorted
      cases hU : U with
      | nil => simp
      | cons u U' =>
        cases U' with
        | nil => simp
        | cons v V =>
          rw [hU] at Us Ueq
          have := (List.pairwise_cons.mp Us).1 v (List.mem_cons_self ..)
          have := Ueq u (List.mem_cons_self ..)
          have := Ueq v (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          omega
    rw [qTU]; exact rT T Tk U Ueq Ulen
  rw [result]
  have memq : ∀ e ∈ T, e ∈ q := fun e he => List.mem_of_mem_filter he
  have una_le : una ≤ nxt := (tiles_keys tiles).1
  refine ⟨⟨fun p hp => ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact keys p (memq p hp)
    · simp at hp; rw [hp]; exact una_le
  · rw [List.filter_append, List.filter_eq_self.mpr (fun e he => by have := Tk e he; simp; omega)]
    rw [show [(nxt, d)].filter (fun e => decide (e.1 < nxt + size d)) = [(nxt, d)] by simp [pos]]
    exact tiles_snoc tiles d pos
  · rcases List.mem_append.mp hx with hx | hx
    · exact dq x (memq x hx)
    · simp at hx; rw [hx]; exact data
  · rcases List.mem_append.mp hx with hx | hx
    · exact pq x (memq x hx)
    · simp at hx; rw [hx]; exact pos

end TcpProof.Ledger
