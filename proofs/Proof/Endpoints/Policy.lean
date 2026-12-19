import Proof.Endpoints.Structural
import Proof.Endpoints.AssemblySpec
import Proof.Endpoints.Key

namespace FlowProof

open Aeneas Aeneas.Std Result RustEndpoints.topos.build RustEndpoints.topos.build.grid
open RustEndpoints.topos.build.endpoints RustEndpoints.scenario.compile.flow_sets
open EndpointProof Aeneas.Std.core.result.Result.Insts

variable {State : Type}

def population (a : HostAttachments) (hosts : Slice Usize) : FlowSpec.Population :=
  ⟨attachments a.entries.val, names hosts.val, a.distinct_source_sampling⟩

/-- A call records its actual input and output slices and the state on both sides. -/
def calls (draws : Draws State) : FlowSpec.Calls State where
  shuffle s ids t order := ∃ input output : Slice Usize,
    names input.val = ids ∧ names output.val = order ∧ draws.shuffle_hosts s input = ok (t, output)
  draw := EndpointProof.draw draws

structure DrawContract (draws : Draws State) : Prop where
  pair : ∀ n : Usize, 2 ≤ n.val → pairContract draws n
  shuffle : ∀ (s : State) (ids : Slice Usize), ∃ t order,
    draws.shuffle_hosts s ids = ok (t, order) ∧ (names order.val).Perm (names ids.val)

/-- The error retains the policy-specific rejection and any counts in its diagnostic. -/
def PolicyError (p : FlowSpec.Population) (k : FlowSpec.SetKey) : FlowError → Prop
  | .Sample err => k.pairing = .random ∧ ∃ (n count : Usize) (why : EndpointSpec.Rejection),
      n.val = p.hosts.length ∧ count.val = k.count ∧
      EndpointSpec.refusal p.hosts.length k.count p.distinct = some why ∧
      err = EndpointProof.reason n count why
  | .Grid err => k.pairing ≠ .random ∧
      GridSpec.Refused p.entries (FlowSpec.policy k.pairing) k.count (gridError err)
  | _ => False

/-- Dispatch returns a full batch and the exact successor state or the specified
rejection with the original state. -/
theorem policy_refines {A : Type} {sort : GridSort A} {order : A} {draws : Draws State}
    (sorting : GridOrder sort order) (vendor : DrawContract draws)
    (a : HostAttachments) (hosts : Slice Usize) (valid : FlowSpec.Configured (population a hosts))
    (policy : PairingPolicy) (count : Usize) (k : FlowSpec.SetKey)
    (kp : KeyProof.pairing policy = k.pairing) (kc : count.val = k.count) (s : State) :
    (∃ out t, endpoints_for sort draws order a hosts policy count s = ok (.Ok out, t) ∧
      out.length = k.count ∧
      FlowSpec.Endpoints (calls draws) (population a hosts) k s (members out) t) ∨
    (∃ e, endpoints_for sort draws order a hosts policy count s = ok (.Err e, s) ∧
      FlowSpec.InvalidRequest (population a hosts) Usize.max k ∧
      PolicyError (population a hosts) k e) := by
  have ids : (names hosts.val).Nodup := valid.ordered.imp fun lt => Nat.ne_of_lt lt
  by_cases random : policy = .Random
  · subst policy
    have key : k.pairing = .random := kp.symm
    have len : (population a hosts).hosts.length = hosts.length := List.length_map _
    have decision := sample_refines draws hosts a.distinct_source_sampling count s ids
      (fun _ _ _ => vendor.shuffle s hosts) (fun _ two => vendor.pair hosts.len two)
    cases h : EndpointSpec.refusal hosts.length count.val a.distinct_source_sampling with
    | some why =>
      rw [h] at decision
      have rejected : EndpointSpec.refusal (population a hosts).hosts.length k.count
          (population a hosts).distinct = some why := by rw [len, ← kc]; exact h
      right
      refine ⟨.Sample (reason hosts.len count why), ?_, ?_,
        key, hosts.len, count, why, len.symm, kc, rejected, rfl⟩
      · simp only [endpoints_for, HostAttachments.distinct_sources, decision, bind_ok, uncurry,
          CoreOpsTry.branch, CoreOpsTry_traitFromResidualResult.from_residual,
          FlowError.Insts.CoreConvertFromSampleError.from]
        simp only [bind_tc_ok, bind_ok]
      · simp [FlowSpec.InvalidRequest, key, rejected]
    | none =>
      rw [h] at decision
      obtain ⟨out, t, run, batch, draws_used⟩ := decision
      left
      refine ⟨out, t, ?_, ?_, ?_⟩
      · simp only [endpoints_for, HostAttachments.distinct_sources, run, bind_ok, uncurry,
          CoreOpsTry.branch]
      · simpa only [members, List.length_map, kc] using batch.count
      · split at draws_used
        · rename_i distinct
          obtain ⟨order', via, good⟩ := draws_used
          rw [kc] at good
          exact .shuffled key distinct ⟨hosts, order', rfl, rfl, via⟩ good
        · rename_i independent
          rw [kc] at batch
          exact .independent key (Bool.eq_false_of_not_eq_true independent) draws_used batch
  · have nonrandom : k.pairing ≠ .random := by
      rw [← kp]
      cases policy with
      | Random => contradiction
      | SwitchOffsetHalf | SameSwitchNext => simp [KeyProof.pairing]
    have mapped : gridPolicy policy = FlowSpec.policy k.pairing := by
      rw [← kp]
      cases policy <;> rfl
    have val : a.entries.deref.val = a.entries.val := by simp [alloc.vec.Vec.deref]
    have unique : ((attachments a.entries.deref.val).map Prod.snd).Nodup := by
      rw [val]
      exact ids.perm valid.same
    obtain ⟨result, run, done⟩ := structural_refines sort order a.entries.deref policy count
      sorting unique
    rw [val, mapped, kc] at done
    cases result with
    | Err e =>
      right
      refine ⟨.Grid e, ?_, ?_, nonrandom, done⟩
      · cases policy with
        | Random => contradiction
        | SwitchOffsetHalf | SameSwitchNext =>
          simp only [endpoints_for, HostAttachments.impl.entries, bind_ok, run, CoreOpsTry.branch,
            CoreOpsTry_traitFromResidualResult.from_residual,
            FlowError.Insts.CoreConvertFromGridError.from]
          simp only [bind_tc_ok, bind_ok]
      · right
        split
        · contradiction
        · exact ⟨gridError e, done⟩
    | Ok out =>
      left
      have shape : GridSpec.Structural (population a hosts).entries (FlowSpec.policy k.pairing)
          k.count (members out) := done
      refine ⟨out, s, ?_, ?_, .structural nonrandom shape⟩
      · cases policy with
        | Random => contradiction
        | SwitchOffsetHalf | SameSwitchNext =>
          simp only [endpoints_for, HostAttachments.impl.entries, bind_ok, run, CoreOpsTry.branch]
      · simpa only [members, List.length_map] using shape.count

end FlowProof
