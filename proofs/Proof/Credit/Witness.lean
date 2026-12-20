import Proof.Credit.Refund
import Proof.Credit.Release

/-! The CI oracle for credit conservation. `tests/credit_witness.rs` runs
the four-flow fat-tree incast in `tests/credit_witness.toml` on Scalar,
validates each unedited cut, and projects every credited link at that cut:
its grant, free balance, data in flight on it, every downstream tracker with
the packets that crossed it and wait there, and the returns in flight back
to it. The kernel checks that each projection meets the per-link premises
of the step theorems (`Ledger.conserved` and `Pool.valid`), then runs the
shipped return and release steps on every captured in-flight return and
waiting packet. -/

namespace CreditWitness

open CreditSpec

structure LinkRow where
  link : Nat
  units : Nat
  quantum : Nat
  free : Nat
  forward : List Nat
  pools : List (List Nat)
  waiting : List (List Nat)
  returns : List Nat
  deriving DecidableEq, Repr, Inhabited

structure Cut where
  time : Nat
  links : List LinkRow
  deriving DecidableEq, Repr

structure Capture where
  cuts : List Cut
  deriving DecidableEq, Repr

/-- A tracker row is `[occupancy, pending return, coalescing threshold]`. -/
def tracker (p : List Nat) : Pool := ⟨p.getD 0 0, p.getD 1 0⟩
def threshold (p : List Nat) : Nat := p.getD 2 0

def LinkRow.grant (x : LinkRow) : Grant := ⟨x.units, x.quantum⟩

def LinkRow.ledger (x : LinkRow) : Ledger :=
  inventory x.quantum x.free x.forward (x.pools.map tracker) x.returns

def LinkRow.check (x : LinkRow) : Bool :=
  x.ledger.total == x.units && decide (0 < x.quantum) && x.pools.length == x.waiting.length &&
    (x.pools.zip x.waiting).all fun pw =>
      (tracker pw.1).held == (pw.2.map (cost x.quantum)).sum &&
        decide ((tracker pw.1).owed < threshold pw.1) &&
        ((tracker pw.1).held != 0 || (tracker pw.1).owed == 0)

/-- The per-link premises the arrival, release and return theorems take. -/
structure LinkRow.Holds (x : LinkRow) : Prop where
  conserved : x.ledger.conserved x.grant
  quantum : 0 < x.quantum
  aligned : x.pools.length = x.waiting.length
  pools : ∀ pw ∈ x.pools.zip x.waiting, (tracker pw.1).valid x.quantum (threshold pw.1) pw.2

theorem LinkRow.check_sound (x : LinkRow) (h : x.check = true) : x.Holds := by
  simp only [LinkRow.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨total, positive⟩, aligned⟩, pools⟩ := h
  refine ⟨total, positive, aligned, fun pw mem => ?_⟩
  obtain ⟨⟨held, owed⟩, empty⟩ := pools pw mem
  refine ⟨held, owed, fun zero => ?_⟩
  simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at empty
  omega

def Capture.check (c : Capture) : Bool := c.cuts.all fun cut => cut.links.all LinkRow.check

def Realized (c : Capture) : Prop := ∀ cut ∈ c.cuts, ∀ x ∈ cut.links, x.Holds

theorem sound (c : Capture) (h : c.check = true) : Realized c := by
  simp only [Capture.check, List.all_eq_true] at h
  exact fun cut mem x row => LinkRow.check_sound x (h cut mem x row)


/-! ## The shipped steps on the captured values -/

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image CreditProof

def word (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩

theorem word_val {n : Nat} (h : n ≤ U64.max) : (word n).val = n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := U64.max_eq
  omega

def small (n : Nat) : Bool := decide (n ≤ 18446744073709551615)

/-- Every captured number fits a 64-bit word; returns and sizes are positive. -/
def LinkRow.ranged (x : LinkRow) : Bool :=
  small x.link && small x.units && small x.quantum && small x.free &&
    x.pools.all (fun p => p.all small) && x.waiting.all (fun w => w.all fun b => 0 < b && small b) &&
    x.returns.all fun r => 0 < r && small r

def Capture.ranged (c : Capture) : Bool := c.cuts.all fun cut => cut.links.all LinkRow.ranged

/-- The upstream counter and the downstream tracker the cut describes. -/
def LinkRow.egress (x : LinkRow) : CreditEgressState := ⟨word x.free, word x.units, word x.quantum⟩

def LinkRow.input (x : LinkRow) (p : List Nat) : CreditIngressState :=
  ⟨word x.link, 0#u32, word x.quantum, word (threshold p), word (p.getD 0 0), word (p.getD 1 0)⟩

def LinkRow.header (x : LinkRow) (r : Nat) : CreditReturnHeader := ⟨word x.link, word r⟩

def waiter (b : Nat) : PacketDescriptor := ⟨0#u64, 0#u64, word b, false, .Data⟩

/-- The link's ledger without its only tracker. -/
def LinkRow.rest (x : LinkRow) : Ledger :=
  ⟨x.free, (x.forward.map (cost x.quantum)).sum, 0, 0, x.returns.sum⟩

private theorem small_le {n : Nat} (h : small n = true) : n ≤ U64.max := by
  have := U64.max_eq
  simp only [small, decide_eq_true_eq] at h
  omega

private theorem small_val {n : Nat} (h : small n = true) : (word n).val = n := word_val (small_le h)

/-- Each in-flight return is accepted by the shipped refund at the host or
switch that owns the link, and the receive keeps the link conserved. -/
theorem return_applies (node : NodeId) (x : LinkRow) (holds : x.Holds) (ranged : x.ranged = true)
    (r : Nat) (mem : r ∈ x.returns) :
    ∃ c', scalar.credit.refund node (word x.link) x.egress (x.header r) = ok (.Ok (), c') ∧
      c'.available_credits.val = x.free + r ∧ (x.ledger.receive r).conserved x.grant := by
  simp only [LinkRow.ranged, Bool.and_eq_true, List.all_eq_true] at ranged
  obtain ⟨⟨⟨⟨⟨⟨_, units⟩, quantum⟩, free⟩, _⟩, _⟩, returns⟩ := ranged
  have hr := returns r mem
  simp only [decide_eq_true_eq] at hr
  obtain ⟨positive, rsmall⟩ := hr
  have grantEq : grant x.egress = x.grant := by
    simp [grant, LinkRow.egress, LinkRow.grant, small_val units, small_val quantum]
  have run := receive_refines node x.egress (x.header r) x.ledger
    (by simp [LinkRow.ledger, inventory, LinkRow.egress, small_val free])
    (by rw [grantEq]; exact holds.conserved)
    (by simp [LinkRow.header, small_val rsmall]; omega)
    (by simp [LinkRow.header, LinkRow.ledger, inventory, small_val rsmall]
        exact List.le_sum_of_mem mem)
  obtain ⟨c', call, value, sameGrant, conserved⟩ := run
  refine ⟨c', by simpa [LinkRow.header] using call, ?_, ?_⟩
  · rw [value]; simp [Ledger.receive, LinkRow.ledger, inventory, LinkRow.header,
      small_val rsmall]
  · rw [sameGrant, grantEq] at conserved
    simpa [LinkRow.header, small_val rsmall] using conserved

/-- Serving any waiting packet of a single-tracker link releases its
units through the shipped release, flushes a positive batch if any, and
keeps the link conserved with that batch in flight. -/
theorem release_applies (node : NodeId) (x : LinkRow) (holds : x.Holds) (ranged : x.ranged = true)
    (p w : List Nat) (one : x.pools = [p]) (waits : x.waiting = [w]) (b : Nat) (mem : b ∈ w) :
    ∃ plan left owed, scalar.credit.release node (some (x.input p)) (waiter b) =
        ok (.Ok plan, some (update (x.input p) left owed)) ∧ routes (x.input p) (waiter b) plan ∧
      (∀ n ∈ amount plan, 0 < n) ∧
      ((x.rest.withPool (pool (update (x.input p) left owed))).issue (amount plan)).conserved
        x.grant := by
  simp only [LinkRow.ranged, Bool.and_eq_true, List.all_eq_true] at ranged
  obtain ⟨⟨⟨⟨⟨⟨_, units⟩, quantum⟩, _⟩, pools⟩, waiting⟩, _⟩ := ranged
  have ps := pools p (by simp [one])
  have p0 : small (p.getD 0 0) = true := by
    cases p with
    | nil => rfl
    | cons a _ => exact ps a (by simp)
  have p1 : small (p.getD 1 0) = true := by
    match p, ps with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: b :: _, ps => exact ps b (by simp)
  have hb := (waiting w (by simp [waits])) b mem
  simp only [decide_eq_true_eq] at hb
  obtain ⟨positive, bsmall⟩ := hb
  have valid := holds.pools (p, w) (by simp [one, waits])
  obtain ⟨held, _, _⟩ := valid
  have q := holds.quantum
  have unitEq : (x.input p).unit_bytes.val = x.quantum := small_val quantum
  have poolEq : pool (x.input p) = tracker p := by
    simp only [pool, LinkRow.input, tracker, small_val p0, small_val p1]
  have whole : (x.rest.withPool (pool (x.input p))).conserved x.grant := by
    have c := holds.conserved
    simp only [Ledger.conserved, Ledger.total, LinkRow.ledger, inventory, one, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at c
    simp only [Ledger.conserved, Ledger.total, LinkRow.rest, Ledger.withPool, poolEq]
    omega
  have bound : x.units ≤ U64.max := small_le units
  obtain ⟨plan, left, owed, run, path, positive', conserved⟩ :=
    release_conserves (node := node) (pkt := waiter b) whole (by simpa [LinkRow.grant] using bound)
      (by rw [unitEq]; exact q)
      (by simp [waiter, small_val bsmall]; omega)
      (by
        rw [unitEq]
        simp only [waiter, small_val bsmall]
        rw [show (x.input p).occupancy_units.val = (tracker p).held by
          simp only [LinkRow.input, tracker, small_val p0], held]
        exact List.le_sum_of_mem (List.mem_map_of_mem mem))
  exact ⟨plan, left, owed, run, path, positive', conserved⟩

def captured : Capture := ⟨[
  ⟨400, [
      ⟨1, 4, 1000, 3, [1000], [[0, 0, 2]], [[]], []⟩,
      ⟨2, 4, 1000, 0, [1500, 1500], [[0, 0, 2]], [[]], []⟩,
      ⟨4, 4, 1000, 3, [1000], [[0, 0, 2]], [[]], []⟩,
      ⟨6, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨13, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨15, 4, 1000, 2, [1500], [[0, 0, 2]], [[]], []⟩,
      ⟨22, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨27, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨32, 4, 1000, 4, [], [[0, 0, 2]], [[]], []⟩,
      ⟨36, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨42, 4, 1000, 2, [1500], [[0, 0, 2]], [[]], []⟩,
      ⟨54, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨59, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨64, 4, 1000, 4, [], [[0, 0, 2]], [[]], []⟩,
      ⟨68, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨72, 4, 1000, 3, [1000], [[0, 0, 2]], [[]], []⟩]⟩,
  ⟨1000, [
      ⟨1, 4, 1000, 2, [1000], [[1, 0, 2]], [[1000]], []⟩,
      ⟨2, 4, 1000, 2, [1500], [[0, 0, 2]], [[]], []⟩,
      ⟨4, 4, 1000, 3, [1000], [[0, 0, 2]], [[]], []⟩,
      ⟨6, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨13, 4, 1000, 0, [], [[3, 1, 2]], [[1000, 1000, 1000]], []⟩,
      ⟨15, 4, 1000, 0, [1500], [[2, 0, 2]], [[1500]], []⟩,
      ⟨22, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨27, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨32, 4, 1000, 1, [], [[3, 0, 2]], [[1500, 700]], []⟩,
      ⟨36, 4, 1000, 1, [1000], [[1, 1, 2]], [[1000]], []⟩,
      ⟨42, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨54, 4, 1000, 2, [1000], [[1, 0, 2]], [[1000]], []⟩,
      ⟨59, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨64, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨68, 4, 1000, 1, [700], [[2, 0, 2]], [[700, 700]], []⟩,
      ⟨72, 4, 1000, 0, [1000], [[2, 1, 2]], [[1000, 1000]], []⟩]⟩,
  ⟨1500, [
      ⟨1, 4, 1000, 2, [], [[2, 0, 2]], [[1000, 1000]], []⟩,
      ⟨2, 4, 1000, 4, [], [[0, 0, 2]], [[]], []⟩,
      ⟨4, 4, 1000, 4, [], [[0, 0, 2]], [[]], []⟩,
      ⟨6, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨13, 4, 1000, 0, [], [[3, 1, 2]], [[1000, 1000, 1000]], []⟩,
      ⟨15, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨22, 4, 1000, 2, [], [[1, 1, 2]], [[1000]], []⟩,
      ⟨27, 4, 1000, 2, [700], [[1, 0, 2]], [[700]], []⟩,
      ⟨32, 4, 1000, 1, [], [[1, 0, 2]], [[700]], [2]⟩,
      ⟨36, 4, 1000, 1, [1000, 1000], [[1, 0, 2]], [[1000]], []⟩,
      ⟨42, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨54, 4, 1000, 1, [1000], [[2, 0, 2]], [[1000, 1000]], []⟩,
      ⟨59, 4, 1000, 0, [], [[4, 0, 2]], [[700, 700, 700, 700]], []⟩,
      ⟨64, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨68, 4, 1000, 0, [], [[3, 1, 2]], [[700, 700, 700]], []⟩,
      ⟨72, 4, 1000, 0, [1000], [[2, 1, 2]], [[1000, 1000]], []⟩]⟩]⟩

theorem applies : Realized captured := sound captured (by decide +kernel)

theorem ranged_applies : captured.ranged = true := by decide +kernel

/-- The capture meets every premise, and the shipped return and release
steps run on its values. -/
theorem witnessed {c : Capture} (h : c = captured) : Realized c ∧
    (∀ node, ∀ cut ∈ c.cuts, ∀ x ∈ cut.links, ∀ r ∈ x.returns,
      ∃ c', scalar.credit.refund node (word x.link) x.egress (x.header r) = ok (.Ok (), c') ∧
        c'.available_credits.val = x.free + r ∧ (x.ledger.receive r).conserved x.grant) ∧
    (∀ node, ∀ cut ∈ c.cuts, ∀ x ∈ cut.links, ∀ p w, x.pools = [p] → x.waiting = [w] → ∀ b ∈ w,
      ∃ plan left owed, scalar.credit.release node (some (x.input p)) (waiter b) =
          ok (.Ok plan, some (update (x.input p) left owed)) ∧ routes (x.input p) (waiter b) plan ∧
        (∀ n ∈ amount plan, 0 < n) ∧
        ((x.rest.withPool (pool (update (x.input p) left owed))).issue (amount plan)).conserved
          x.grant) := by
  subst h
  have ranged : ∀ cut ∈ captured.cuts, ∀ x ∈ cut.links, x.ranged = true := by
    have := ranged_applies
    simp only [Capture.ranged, List.all_eq_true] at this
    exact this
  refine ⟨applies, fun node cut mc x mx r mr => ?_, fun node cut mc x mx p w one waits b mb => ?_⟩
  · exact return_applies node x (applies cut mc x mx) (ranged cut mc x mx) r mr
  · exact release_applies node x (applies cut mc x mx) (ranged cut mc x mx) p w one waits b mb

end CreditWitness
