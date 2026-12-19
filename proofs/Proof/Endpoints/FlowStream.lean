import Proof.Endpoints.Capacity
import Proof.Endpoints.FlowTables
import Proof.Endpoints.Policy

namespace FlowProof

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.scenario.compile
  RustEndpoints.scenario.compile.flow_sets RustEndpoints.topos.build
  EndpointProof KeyProof FlowSpec

open RustEndpoints.topos.build.endpoints RustEndpoints.topos.build.grid

variable {T A State : Type} {ops : Tables T} {tables : T} {sort : GridSort A} {order : A}
  {draws : Draws State} {rs : List RoceTrafficKey}

/-- The first unsuccessful declaration, following exactly the stream prefix
that was completed. Failure never advances the generator past that prefix. -/
def Stopped (ops : Tables T) (tables : T) (c : Calls State) (p : Population)
    (todo : List (SetKey × Nat)) (s t : State) (error : FlowError) : Prop :=
  ∃ before k d after rows, todo = before ++ (k, d) :: after ∧
    FlowSpec.Stream c p before s rows t ∧
    ((error = .Count ∧ Usize.max < k.count) ∨
     (InvalidRequest p Usize.max k ∧ PolicyError p k error) ∨
     Unavailable ops tables error)

def Expansion (ops : Tables T) (tables : T) (rs : List RoceTrafficKey)
    (c : Calls State) (p : Population) (todo : List (SetKey × Nat))
    (flows : Vec FlowInput) (s t : State) :
    core.result.Result (Vec FlowInput) FlowError → Prop
  | .Ok out => ∃ rows, FlowSpec.Stream c p todo s rows t ∧ Writes rs flows out rows
  | .Err err => Stopped ops tables c p todo s t err

private theorem advance {c : Calls State} {p : Population} {todo : List (SetKey × Nat)}
    {k : SetKey} {d : Nat} {pairs} {s t u : State} {flows more : Vec FlowInput} {result}
    (done : Endpoints c p k s pairs t) (add : Writes rs flows more (memberRows k d pairs))
    (tail : Expansion ops tables rs c p todo more t u result) :
    Expansion ops tables rs c p ((k, d) :: todo) flows s u result := by
  cases result with
  | Ok out =>
    obtain ⟨_, stream, writes⟩ := tail
    exact ⟨_, .next done stream, add.append writes⟩
  | Err err =>
    obtain ⟨before, key, dup, after, _, eq, stream, why⟩ := tail
    exact ⟨(k, d) :: before, key, dup, after, _, by rw [eq, List.cons_append],
      .next done stream, why⟩

theorem set_fields {k : SetKey} {semantic : FlowSetKey} (key : setKey rs semantic = some k) :
    semantic.flow_count.val = k.count ∧ pairing semantic.pairing = k.pairing := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp key
  exact ⟨rfl, rfl⟩

/-- Run all remaining requests, without resetting the generator on a duplicate,
on a policy change or after an empty request. -/
theorem stream_refines (lib : Library ops tables) (sorting : GridOrder sort order)
    (vendor : DrawContract draws) (canon : Canonical rs)
    (a : HostAttachments) (hosts : Vec Usize) (valid : Configured (population a hosts.deref))
    (keys : Slice FlowSetKey) (todo : List (SetKey × Nat))
    (flows : Vec FlowInput) (s : State) (i : Usize) (prev : U64)
    (cur : Cursor (setKey rs) keys.val i.val prev todo) :
    ∃ result t, assemble_loop ops sort draws tables order a keys s hosts flows prev i =
        ok (result, t) ∧
      Expansion ops tables rs (calls draws) (population a hosts.deref) todo flows s t result := by
  rw [assemble_loop.eq_def]
  by_cases stop : i = keys.len
  · have endAt : i.val = keys.length := by rw [stop, Slice.len_val]
    rw [cur.finished endAt]
    exact ⟨.Ok flows, s, by simp [stop], [], .empty, .empty⟩
  have hi : i.val < keys.length := by
    have le : i.val ≤ keys.length := cur.bound
    rw [UScalar.eq_equiv, Slice.len_val] at stop
    omega
  let semantic := keys.val[i.val]
  obtain ⟨k, d, rest, hit, dup, rfl, tail⟩ := set_next canon cur hi
  obtain ⟨size, policy⟩ := set_fields hit
  simp only [stop, ↓reduceIte, read_at keys i hi, bind_ok, dup, lift, UScalar.lt_equiv,
    cast_host, show core.num.Usize.MAX.val = Usize.max by rfl, size]
  by_cases overflow : Usize.max < k.count
  · exact ⟨.Err .Count, s, by simp [overflow], [], k, d.val, rest, [], rfl,
      .empty, .inl ⟨rfl, overflow⟩⟩
  let n := UScalar.cast .Usize semantic.flow_count
  change semantic.flow_count.val = k.count at size
  have count : n.val = k.count := by
    rw [← size]
    exact cast_count _ (by omega)
  rw [ite_eq_right overflow]
  rcases lib.reserve flows n with ⟨reserve, room⟩ | ⟨error, failed⟩
  · dsimp only [n, semantic] at reserve
    simp only [reserve, bind_ok, uncurry]
    rcases policy_refines sorting vendor a hosts.deref valid semantic.pairing n k policy count s
      with ⟨pairs, t, call, len, done⟩ | ⟨e, call, invalid, reason⟩
    · obtain ⟨more, push, rows⟩ :=
        append_refines semantic k hit d pairs flows (by rw [len, ← count]; exact room)
      obtain ⟨next, add, hn⟩ := Protocols.success
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change next.val = i.val + 1 at hn
      rw [← hn] at tail
      obtain ⟨res, u, run, link⟩ :=
        stream_refines lib sorting vendor canon a hosts valid keys rest more t next d tail
      refine ⟨res, u, ?_, advance done rows link⟩
      dsimp only [n, semantic] at call push
      simp only [call, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        push, add, run]
    · refine ⟨.Err e, s, ?_, [], k, d.val, rest, [], rfl, .empty,
        .inr (.inl ⟨invalid, reason⟩)⟩
      dsimp only [n, semantic] at call
      simp only [call, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
  · dsimp only [n, semantic] at failed
    exact ⟨.Err (.Expansion error), s, by simp only [failed, bind_ok, uncurry],
      [], k, d.val, rest, [], rfl, .empty, .inr (.inr (.expansion failed))⟩
termination_by keys.length - i.val
decreasing_by omega

end FlowProof
