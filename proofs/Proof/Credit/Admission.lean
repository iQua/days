import Proof.Credit.Units
import Proof.Pfc.ScopeRoute
import Proof.Pfc.GridStatus

/-! The remaining admission checks of the validator: protocol exclusion,
the imported ready and parked states, coverage of every controlled pair,
the host event budget and the credit dependency graph. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image CreditSpec

/-- Credit and pause control are exclusive. A credited host may hold no
outstanding pause assignment in any class. -/
theorem exclusive_refines {C T : Type} (empty : core.ops.function.Fn T C Bool) (ctx : T)
    (credit : Option CreditEgressState) (controllers : Array C 8#usize) (p : C → Bool)
    (reads : ∀ x, empty.call ctx x = ok (p x)) :
    validate.credit.exclusive empty credit controllers ctx =
      ok (credit.isSome && controllers.val.all p) := by
  have loop : ∀ k : Usize, k.val ≤ 8 →
      validate.credit.exclusive_loop empty controllers ctx k =
        ok ((controllers.val.drop k.val).all p) := by
    intro k hk
    induction h : 8 - k.val generalizing k with
    | zero =>
      have : k.val = 8 := by omega
      rw [validate.credit.exclusive_loop.eq_def]
      simp [UScalar.lt_equiv, this]
    | succ n ih =>
      have lt : k.val < 8 := by omega
      have len : controllers.val.length = 8 := by simp
      obtain ⟨k', add, val⟩ := Protocols.success (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      change k'.val = k.val + 1 at val
      rw [validate.credit.exclusive_loop.eq_def]
      have get : Array.index_usize controllers k = ok (controllers.val[k.val]'(by omega)) := by
        simp [Array.index_usize, List.getElem?_eq_getElem (show k.val < controllers.val.length by omega)]
      simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl, lt, ↓reduceIte, get, bind_ok,
        reads]
      rw [List.drop_eq_getElem_cons (by omega), List.all_cons]
      cases hp : p (controllers.val[k.val]'(by omega)) with
      | false => simp
      | true =>
        simp only [↓reduceIte, add, bind_ok, Bool.true_and]
        rw [ih k' (by omega) (by omega), val]
  cases credit with
  | none => simp [validate.credit.exclusive, core.option.Option.is_none]
  | some c =>
    simp only [validate.credit.exclusive, core.option.Option.is_none, Option.isNone_some,
      Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.true_and]
    simpa using loop 0#usize (by decide)

/-- An imported pending ready token on a credited host is justified
exactly when the head fits the grant. An unknown head descriptor or a
zero quantum is left to the descriptor and grant checks. -/
theorem ready_refines {T : Type} (size : core.ops.function.FnOnce T PayloadId (Option U64))
    (ctx : T) (c : CreditEgressState) (hq : 0 < c.unit_bytes.val) (id : PayloadId) (bytes : U64)
    (read : size.call_once ctx id = ok (some bytes)) :
    validate.credit.ready size c none ctx = ok false ∧
    validate.credit.ready size c (some id) ctx =
      ok (decide (bytes.val ≤ c.available_credits.val * c.unit_bytes.val)) := by
  obtain ⟨n, units, value⟩ := egress_units c bytes hq
  have le := cost_le hq bytes.val c.available_credits.val
  rw [← value] at le
  have nonzero : c.unit_bytes ≠ 0#u64 := by
    intro h; rw [h] at hq; simp at hq
  refine ⟨rfl, ?_⟩
  simp only [validate.credit.ready, read, bind_ok, nonzero, ↓reduceIte, units, ge_iff_le,
    UScalar.le_equiv]
  by_cases h : n.val ≤ c.available_credits.val
  · simp [h, le.mp h]
  · simp [h, mt le.mpr h]

/-- A parked imported sender must really be short of credit for its next
payload, compared in bytes (`CreditSpec.member`). -/
theorem blocked_refines (c : CreditEgressState) (r : RoceGenerator) (hq : 0 < c.unit_bytes.val)
    (pending : r.next_psn.val ≤ r.pacer.total_bytes.val) :
    validate.credit.blocked c r = ok (decide (c.available_credits.val * c.unit_bytes.val <
      LeanGuard.Days.Roce.packetSize (PfcControl.Grid.senderConfig r) r.next_psn.val)) := by
  obtain ⟨size, get, bytes⟩ := PfcControl.Grid.packet_size_refines r r.next_psn pending
  obtain ⟨n, units, value⟩ := egress_units c size hq
  have le := cost_le hq size.val c.available_credits.val
  rw [← value] at le
  simp only [validate.credit.blocked, get, bind_ok, units, UScalar.lt_equiv, ← bytes]
  by_cases h : n.val ≤ c.available_credits.val
  · have := le.mp h
    simp [Nat.not_lt.mpr h, Nat.not_lt.mpr this]
  · have := mt le.mpr h
    simp [Nat.lt_of_not_le h, Nat.lt_of_not_le this]

/-- Every consecutive pair whose input is credited, or whose next queue
holds trackers, must be declared (`CreditSpec.monitored`). The first
violation in route order is reported. -/
def pairsOf (route : List LinkId) (src : LinkId → NodeId) : List (LinkId × NodeId) :=
  (route.zip route.tail).map fun (a, b) => (a, src b)

theorem monitored_iff (credited watched declared : Bool) :
    monitored credited watched declared ↔ ((credited || watched) && !declared) = false := by
  cases credited <;> cases watched <;> cases declared <;> simp [monitored]

theorem uncovered_refines {T0 T1 T2 T3 : Type}
    (source : core.ops.function.Fn T0 LinkId NodeId) (credited : core.ops.function.Fn T1 LinkId Bool)
    (monitoring : core.ops.function.Fn T2 NodeId Bool)
    (declared : core.ops.function.Fn T3 (LinkId × NodeId) Bool)
    (s : T0) (c : T1) (m : T2) (d : T3)
    (src : LinkId → NodeId) (isCredited : LinkId → Bool) (isMonitored : NodeId → Bool)
    (isDeclared : LinkId × NodeId → Bool)
    (hs : ∀ l, source.call s l = ok (src l)) (hc : ∀ l, credited.call c l = ok (isCredited l))
    (hm : ∀ n, monitoring.call m n = ok (isMonitored n))
    (hd : ∀ p, declared.call d p = ok (isDeclared p)) (route : Slice LinkId) :
    validate.credit.uncovered source credited monitoring declared route s c m d =
      ok ((pairsOf route.val src).find? fun (l, n) =>
        (isCredited l || isMonitored n) && !isDeclared (l, n)) := by
  have loop : ∀ i : Usize, 1 ≤ i.val → i.val ≤ route.val.length + 1 →
      validate.credit.uncovered_loop source credited monitoring declared route s c m d i =
        ok (((pairsOf route.val src).drop (i.val - 1)).find? fun (l, n) =>
          (isCredited l || isMonitored n) && !isDeclared (l, n)) := by
    intro i lo hi
    induction h : route.val.length + 1 - i.val generalizing i with
    | zero =>
      rw [validate.credit.uncovered_loop.eq_def]
      have stop : ¬ i.val < route.val.length := by omega
      have empty : (pairsOf route.val src).drop (i.val - 1) = [] := by
        apply List.drop_eq_nil_of_le
        simp [pairsOf]; omega
      simp [UScalar.lt_equiv, stop, empty]
    | succ k ih =>
      rw [validate.credit.uncovered_loop.eq_def]
      by_cases stop : i.val < route.val.length
      · have hb : i.val - 1 < route.val.length := by omega
        obtain ⟨j, sub, jval, _⟩ := Protocols.success (Usize.sub_spec (x := i) (y := 1#usize) lo)
        replace jval : j.val = i.val - 1 := jval
        obtain ⟨i', add, ival⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        replace ival : i'.val = i.val + 1 := ival
        have getJ : Slice.index_usize route j = ok (route.val[i.val - 1]'hb) := by
          simp [Slice.index_usize, jval, List.getElem?_eq_getElem hb]
        have getI : Slice.index_usize route i = ok (route.val[i.val]'stop) := by
          simp [Slice.index_usize, List.getElem?_eq_getElem stop]
        have pair : (pairsOf route.val src).drop (i.val - 1) =
            (route.val[i.val - 1]'hb, src (route.val[i.val]'stop)) ::
              (pairsOf route.val src).drop (i'.val - 1) := by
          have len : i.val - 1 < (pairsOf route.val src).length := by simp [pairsOf]; omega
          rw [List.drop_eq_getElem_cons len, ival]
          congr 2
          · simp [pairsOf, List.getElem_zip, List.getElem_tail]
            congr 2; omega
          · omega
        have rest := ih i' (by omega) (by omega) (by omega)
        simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, stop, ↓reduceIte, sub, bind_ok,
          getJ, getI, hs, hc, hm, hd, pair, List.find?_cons]
        cases isCredited (route.val[i.val - 1]'hb) <;>
          cases isMonitored (src (route.val[i.val]'stop)) <;>
          cases isDeclared (route.val[i.val - 1]'hb, src (route.val[i.val]'stop)) <;>
          simp [add, rest]
      · have empty : (pairsOf route.val src).drop (i.val - 1) = [] := by
          apply List.drop_eq_nil_of_le
          simp [pairsOf]; omega
        simp [UScalar.lt_equiv, stop, empty]
  simpa using loop 1#usize (by decide) (by simp)

/-- The imported returns on lanes that target an owner, in lane order. -/
def targeted (owner : NodeId) (amount : Nat → Nat) : List RemoteChannel → Nat → List Nat
  | [], _ => []
  | c :: cs, k => (if c.target = owner then [amount k] else []) ++ targeted owner amount cs (k + 1)

/-- Host event budget: transmissions plus the returns imported on every
lane that targets this owner (`CreditSpec.extraHostEvents`). -/
theorem host_events_refines {T : Type} (imported : core.ops.function.Fn T U32 U64) (ctx : T)
    (owner : NodeId) (channels : Slice RemoteChannel) (transmissions : U128) (amount : Nat → Nat)
    (reads : ∀ i : U32, ∃ v : U64, imported.call ctx i = ok v ∧ v.val = amount i.val)
    (lanes : channels.val.length ≤ U32.max)
    (room : transmissions.val + channels.val.length * U64.max ≤ U128.max) :
    ∃ total, validate.credit.host_events imported owner channels transmissions ctx = ok total ∧
      total.val = extraHostEvents transmissions.val (targeted owner amount channels.val 0) := by
  have loop : ∀ (i : Usize) (count : U128), i.val ≤ channels.val.length →
      count.val + (channels.val.length - i.val) * U64.max ≤ U128.max →
      ∃ total, validate.credit.host_events_loop imported owner channels ctx count i = ok total ∧
        total.val = count.val + (targeted owner amount (channels.val.drop i.val) i.val).sum := by
    intro i count hi hroom
    induction h : channels.val.length - i.val generalizing i count with
    | zero =>
      have stop : ¬ i.val < channels.val.length := by omega
      rw [validate.credit.host_events_loop.eq_def]
      refine ⟨count, by simp [UScalar.lt_equiv, stop], ?_⟩
      simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt stop), targeted]
    | succ k ih =>
      have lt : i.val < channels.val.length := by omega
      obtain ⟨i', add, ival⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      replace ival : i'.val = i.val + 1 := ival
      have get : Slice.index_usize channels i = ok (channels.val[i.val]'lt) := by
        simp [Slice.index_usize, List.getElem?_eq_getElem lt]
      have split : channels.val.drop i.val = channels.val[i.val]'lt :: channels.val.drop i'.val := by
        rw [ival, List.drop_eq_getElem_cons lt]
      rw [validate.credit.host_events_loop.eq_def]
      simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, lt, ↓reduceIte, get, bind_ok]
      rw [split]
      by_cases same : (channels.val[i.val]'lt).target = owner
      · let w : U32 := UScalar.cast .U32 i
        have wv : w.val = i.val := by
          simp only [w, UScalar.cast_val_eq]
          apply Nat.mod_eq_of_lt
          have := U32.max_eq; simp [UScalarTy.numBits]; omega
        obtain ⟨v, call, vv⟩ := reads w
        rw [wv] at vv
        have call' : imported.call ctx (UScalar.cast .U32 i) = ok v := call
        have vmax : v.val ≤ U64.max := by have := U64.max_eq; have := U64.le_max v; omega
        obtain ⟨c', sum, cval⟩ := Protocols.success
          (UScalar.add_spec (x := count) (y := core.convert.num.FromU128U64.from v)
            (by simp only [core.convert.num.FromU128U64.from_val_eq]
                have : 1 ≤ channels.val.length - i.val := by omega
                have := Nat.mul_le_mul_right U64.max this
                have : UScalar.max .U128 = U128.max := by simp [U128.max]
                omega))
        replace cval : c'.val = count.val + v.val := by
          simpa [core.convert.num.FromU128U64.from_val_eq] using cval
        obtain ⟨total, run, value⟩ := ih i' c' (by omega)
          (by rw [cval, ival]
              have : channels.val.length - i.val = (channels.val.length - (i.val + 1)) + 1 := by omega
              rw [this, Nat.add_mul] at hroom
              omega) (by omega)
        refine ⟨total, ?_, ?_⟩
        · simpa [same, lift, call', sum, add] using run
        · rw [value, cval, ival]
          simp [targeted, same, ← vv]
          omega
      · obtain ⟨total, run, value⟩ := ih i' count (by omega)
          (by rw [ival]
              have : channels.val.length - i.val = (channels.val.length - (i.val + 1)) + 1 := by omega
              rw [this, Nat.add_mul] at hroom
              omega) (by omega)
        refine ⟨total, by simpa [same, add] using run, ?_⟩
        rw [value, ival]
        simp [targeted, same]
  obtain ⟨total, run, value⟩ := loop 0#usize transmissions (by simp) (by simpa using room)
  exact ⟨total, by simpa [validate.credit.host_events] using run, by simpa [extraHostEvents] using value⟩

/-- The credited link is one vertex for every priority: both declared
routes add their consecutive pairs at priority zero (`CreditSpec.dependency`). -/
theorem scope_credit_refines {A D : Type} {row : PfcControl.Scope.Rows A}
    {edges : validate.pfc.scope.Adjacency A} {access : validate.pfc.scope.Counts D}
    {value : D → PfcControl.Scope.Raw → Nat} {vs : List PfcControl.Scope.Raw}
    {g : PfcControl.Scope.Graph} {e : A} {d : D}
    (adj : PfcControl.Scope.EdgeOps edges row vs) (cnt : PfcControl.Scope.DegreeOps access value vs)
    (distinct : vs.Nodup) (fits : vs.length ≤ Usize.max)
    (state : PfcControl.Scope.Stored vs row value e d g) (f : FlowDescriptor) :
    ∃ e' d', validate.pfc.scope.credit edges access e d f = ok (e', d') ∧
      PfcControl.Scope.Stored vs row value e' d' (PfcControl.Scope.join g
        (dependency (f.route.val.map UScalar.val) (f.reverse_route.val.map UScalar.val)).edge) := by
  obtain ⟨e₁, d₁, data, a⟩ :=
    PfcControl.Scope.path_refines adj cnt distinct fits f.route.deref 0#u8 0#usize state
  obtain ⟨e₂, d₂, reverse, b⟩ :=
    PfcControl.Scope.path_refines adj cnt distinct fits f.reverse_route.deref 0#u8 0#usize a
  refine ⟨e₂, d₂, by simp only [validate.pfc.scope.credit, data, bind_ok, uncurry, reverse], b.congr ?_⟩
  intro x _ y _
  simp [PfcControl.Scope.join, PfcControl.Scope.along, dependency, PfcControl.Scope.Path.edge,
    alloc.vec.Vec.deref, Bool.or_assoc]

end CreditProof
