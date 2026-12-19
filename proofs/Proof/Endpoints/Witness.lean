import Proof.Endpoints.Grid
import Proof.Endpoints.Sample

/-! The CUBIC k=4 fingerprint case uses every host as a source. Its member rows
therefore reveal the entire workload permutation. The Boolean state distinguishes
the two sides of that call. It carries no claim about generator internals. -/

namespace EndpointWitness

open Aeneas Aeneas.Std Result EndpointProof EndpointSpec
open RustEndpoints.topos.build RustEndpoints.topos.build.endpoints

structure Capture where
  hosts : List Nat
  switches : List Nat
  count : Nat
  order : List Nat
  targets : List Nat
  deriving DecidableEq, Repr

def hosts := List.range 16
def switches := List.range 8 ++ List.range 8
def order := [3, 7, 1, 0, 14, 8, 12, 15, 13, 11, 10, 9, 4, 6, 5, 2]
def targets := [13, 11, 10, 9, 4, 6, 5, 2, 3, 7, 1, 0, 14, 8, 12, 15]
def captured : Capture := ⟨hosts, switches, 16, order, targets⟩

def count : Usize := 16#usize

private def asSlice (xs : List Nat) (len : xs.length = 16) (fit : ∀ i ∈ xs, i ≤ 15) : Slice Usize :=
  Slice.from (xs.attach.map fun i => Usize.ofNat i.val
    (Nat.le_trans (fit i.val i.property) (by decide : 15 ≤ UScalar.cMax .Usize)))
    (by simp only [List.length_map, List.length_attach, len]; scalar_tac)

def ids := asSlice hosts rfl (by decide)
def shuffled := asSlice order rfl (by decide)

theorem ids_values : names ids.val = hosts := by
  simp only [ids, asSlice, Slice.from_val]
  rfl

theorem shuffled_values : names shuffled.val = order := by
  simp only [shuffled, asSlice, Slice.from_val]
  rfl

/-- Realize the observed shuffle. On other inputs use the identity permutation.
The independent branch can always choose positions 0 and 1 when two hosts exist. -/
def draws : Draws Bool where
  shuffle_hosts s xs := if names xs.val = hosts then ok (true, shuffled) else ok (s, xs)
  sample_pair s _ := ok ((0#usize, 1#usize), s)

theorem shuffle (s : Bool) (ids : Slice Usize) :
    ∃ t order, draws.shuffle_hosts s ids = ok (t, order) ∧ (names order.val).Perm (names ids.val) := by
  simp only [draws]
  split
  · rename_i h
    exact ⟨true, shuffled, rfl, by rw [shuffled_values, h]; decide⟩
  · exact ⟨s, ids, rfl, List.Perm.refl _⟩

theorem pair (n : Usize) (h : 2 ≤ n.val) : pairContract draws n := by
  intro s
  exact ⟨0#usize, 1#usize, s, rfl, Nat.lt_trans (by decide : (0#usize).val < 1) h, h, by decide⟩

def Realized (c : Capture) : Prop :=
  names ids.val = c.hosts ∧ c.switches = c.hosts.map (· % 8) ∧
  count.val = c.count ∧ names shuffled.val = c.order ∧
  uniform_host_count 8#usize 2#usize = ok (some count) ∧
  ∃ out, sample draws ids true false count = ok (.Ok out, true) ∧
    Distinct c.hosts c.order c.count (members out) ∧ members out = c.order.zip c.targets

theorem applies : Realized captured := by
  refine ⟨ids_values, by decide, rfl, shuffled_values, ?_, ?_⟩
  · obtain ⟨result, run, value⟩ := uniform_host_count_refines 8#usize 2#usize
    rw [ite_eq_left (by unfold gridFits; decide)] at value
    have size : result.map (·.val) = some count.val := value
    cases result with
    | none => contradiction
    | some n =>
      have := (UScalar.eq_equiv n count).mpr (Option.some.inj size)
      exact this ▸ run
  · have valid : (names ids.val).Nodup := by rw [ids_values]; exact List.nodup_range
    have actual := sample_refines draws ids true count false valid
      (fun _ _ _ => shuffle false ids) (fun _ h => pair ids.len h)
    have size : ids.length = 16 := by
      have h := congrArg List.length ids_values
      simpa only [names, List.length_map, hosts, List.length_range] using h
    rw [size, show refusal 16 count.val true = none by decide] at actual
    obtain ⟨out, t, run, _, step⟩ := actual
    simp only [↓reduceIte, draws, ids_values, ok.injEq, Prod.mk.injEq] at step
    obtain ⟨_, ⟨rfl, rfl⟩, done⟩ := step
    rw [shuffled_values] at done
    exact ⟨out, run, done, done.pattern.trans (by decide)⟩

end EndpointWitness
