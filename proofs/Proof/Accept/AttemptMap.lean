import Proof.Dispatch.Library
import Proof.Dispatch.OnSpec.AttemptClaims

/-! # TCP attempt ownership across deadlines

The same map receives all calls, including a separate claim when the
last attempt differs from the active timer. The validator rejects a
collision even if the two deadlines are different. -/

namespace DispatchProof.Accept.TcpClaims

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.SwitchArm
open OnSpec.Attempts
open HostArm (kindOf flowOf)

variable {im : Image} {s : image.HostState} {g : image.FlowGeneratorState}
  {t : image.TcpGenerator} {e : image.TcpTimerState} {i : Nat}
  {f f' : event.FlowId} {p : event.PayloadId} {q : image.PacketDescriptor}


abbrev Map := alloc.collections.btree.map.BTreeMap event.PayloadId (event.FlowId × Option U64) alloc.alloc.Global

/-- Successful calls to `tcp::claim_attempt` in the generator loop, most recent first. -/
inductive Calls : Map → List (event.PayloadId × event.FlowId) → Prop
  | empty : Calls ⟨[]⟩ []
  | claim {m m' log p f d} : Calls m log →
      validate.tcp.claim_attempt m p f d = ok (.Ok (), m') → Calls m' ((p, f) :: log)

variable {m m' : Map} {log : List (event.PayloadId × event.FlowId)}

theorem inserted {d : Option U64} (run : validate.tcp.claim_attempt m p f d = ok (.Ok (), m')) :
    (∀ x ∈ m.entries, x.1.val ≠ p.val) ∧
      ∀ j, m'.entries.find? (·.1.val = j) =
        if j = p.val then some (p, f, d) else m.entries.find? (·.1.val = j) := by
  rcases Library.split p m.entries with ⟨absent, free⟩ | ⟨before, key, v, after, found, _⟩
  · obtain ⟨out, place, read⟩ := Library.place p (f, d) m.entries free
    have eq : (⟨out⟩ : Map) = m' := by
      simpa [validate.tcp.claim_attempt, alloc.collections.btree.map.BTreeMap.insert,
        Entries.insert, absent, place] using run
    exact ⟨free, eq ▸ read⟩
  · simp [validate.tcp.claim_attempt, alloc.collections.btree.map.BTreeMap.insert,
      Entries.insert, found] at run

theorem Calls.lookup (calls : Calls m log) (mem : (p, f) ∈ log) :
    ∃ d, m.entries.find? (·.1.val = p.val) = some (p, f, d) := by
  induction calls with
  | empty => cases mem
  | @claim prev next xs k a time earlier run ih =>
    obtain ⟨free, read⟩ := inserted run
    rcases List.mem_cons.mp mem with same | prior
    · cases same
      exact ⟨time, by simp [read]⟩
    · obtain ⟨d, found⟩ := ih prior
      have other : p.val ≠ k.val := free _ (List.mem_of_find?_eq_some found)
      exact ⟨d, by rw [read, ite_eq_right other, found]⟩

theorem Calls.unique (calls : Calls m log) (a : (p, f) ∈ log) (b : (p, f') ∈ log) : f = f' := by
  obtain ⟨_, x⟩ := calls.lookup a
  obtain ⟨_, y⟩ := calls.lookup b
  cases Option.some.inj (x.symm.trans y)
  rfl

/-- The branch that reaches both calls to `claim` and looks up both
packet IDs. An unreleased stage goes through `tcp::unreleased` instead. -/
structure Waiting (s : image.HostState) (i : Nat) (g : image.FlowGeneratorState)
    (t : image.TcpGenerator) (e : image.TcpTimerState) : Prop where
  at' : s.generators.val[i]? = some g
  kind : g.kind = .Tcp t
  status : g.next_emission.status = .Blocked
  on : ∀ stage, s.stages.val[i]? = some (some stage) → stage.activated = true
  active : t.active_timer = some e

def Checked (im : Image) : Prop :=
  ∃ m log, Calls m log ∧ ∀ s ∈ im.host_states.val, ∀ i g t e, Waiting s i g t e →
    ∀ p, e.attempt = p ∨ t.last_attempt = p →
      (p, g.flow) ∈ log ∧ ∀ q ∈ im.initial_packets.val, q.id = p → validate.tcp.attempt_of q g.flow = ok true

end DispatchProof.Accept.TcpClaims
