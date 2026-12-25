import Proof.Dispatch.OnSpec.HostControl
import Proof.Pfc.HostControls

/-! # The events that control frames cause at a host

A pause or resume frame at a host sends at most one event, a token, and only if the card would take somebody. The validator reserves
one event for each control frame that can still reach the host (`reserve::controls`, `reserve::host`), so the reserve is enough for
them. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open PfcControl.Validated PfcControl.Validated.Forecast

variable {input : RoleState Rows .host} {a : Raw} {mark asks : Bool} {seq : U64} {res : TransitionResult Rows .host}
  {link : image.HostPfcState} {content : Nat → Nat → Option Content}

/-- **A host that asks its card sends at most one event**, and none if it did not ask or if the card takes nobody. -/
theorem Rouses.sends (row : Rouses a mark seq input link asks res) :
    res.children.length ≤ 1 ∧ (res.children ≠ [] → asks = true ∧ ∃ p,
      tokenAt input { input.privateState.rest with state := { input.privateState.rest.state with pfc := some link } } = some p) := by
  obtain ⟨token, named, follows⟩ := row
  rw [follows.sends]
  cases token with
  | none => simp [emits]
  | some p =>
    refine ⟨by simp [emits], fun _ => ?_⟩
    cases asks with
    | false => simp at named
    | true => exact ⟨rfl, p.val, by simpa using named.symm⟩

/-- **A pause or resume frame at a host sends at most one event.** -/
theorem HostCommanded.one (row : HostCommanded content a mark seq input res) : res.children.length ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rouses⟩ := row
  exact rouses.sends.1

section
open RustTime.validate RustTime.validate.control RustTime.validate.pfc.reserve

/-- **The events that the validator reserves for a host are enough for its control frames.** `xs` are the frames that reach the host
in a run, each with the number of events that its step sends. `left`: if the card would take somebody after such a frame, then the host has
a transmission left by the count of the validator. -/
theorem host_reserved {xs : List (Reaching × Nat)}
    (steps : ∀ x ∈ xs, ∃ mark seq input res, HostCommanded content x.1.command.1 mark seq input res ∧ x.2 = res.children.length)
    -- the frames of the run
    {target : Nat} {channels : Slice image.RemoteChannel} {signals : Signals} {installed : List PfcControl.Validated.Ingress} {table : Address → Option image.PfcIngressState} {raw : List Command}
    (reached : Reached target channels.val signals installed table raw (xs.map (·.1)))
    -- the validator counts what the switches can send, and groups the frames of the image
    {o o' : Origins} {w w' : Charges} (pass : Pass signals o w installed o' w') (healthy : Healthy installed)
    {I S : Type} {ops : Actions S} {log : Log ops} {index : Index I} {ctx : I} {first last : S} (journal : Journal log index ctx table first last raw)
    {H : Type} {history : History H} {cur : Option H}
    (reads : match cur with
      | none => ∀ k, log.atKey last k = none
      | some h => ∀ k row, history.call h k = ok row → row.val = bits (log.atKey last k))
    {nodes : Slice image.NodeDescriptor} {work : Slice ControlWork} {node : image.NodeDescriptor}
    (valid : ∀ c ∈ channels.val, c.target.val < nodes.val.length) (aligned : work.val.length = channels.val.length)
    (slots : ∀ i, i < channels.val.length → work.val[i]? = some (w' i))
    (atNode : nodes.val[target]? = some node) (isHost : node.kind = .Host)
    -- the budget of the host
    {R C : Type} {next : Receivers R} {it : R} {pending : core.ops.function.FnOnce C Unit U128} {ctx' : C} {roce : Roce}
    {queued tx events remaining used : U128} {sending : List SenderCounts} {receiving : List ReceiverCounts} {zeros : Slice U128}
    (zero : zeros.val[target]? = some 0#u128)
    (counts : ∀ frames, pending.call_once ctx' () = ok frames →
      ∃ out, controls history nodes channels work cur zeros = ok out ∧ out.val[target]? = some frames)
    (sent : senders sending ⟨0#u128⟩ = ok roce) (enum : Enumerates next it receiving)
    (run : host next pending roce it queued tx events ctx' = ok (remaining, used))
    (left : ∀ x ∈ xs, x.2 ≠ 0 → 0 < tx.val - (residentData sending + residentReplies receiving - queued.val)) :
    (remaining.val = 0 → (xs.map (·.2)).sum = 0) ∧
      events.val + (if remaining.val = 0 then 0 else tx.val) + (xs.map (·.2)).sum ≤ used.val := by
  obtain ⟨rest, all⟩ := host_counts (journal.commands reads) valid aligned atNode isHost zero counts sent enum run
  have few := reached.counted pass healthy journal aligned slots
  rw [List.length_map] at few
  have total : (xs.map (·.2)).sum ≤ xs.length := by
    clear reached left few
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨_, _, _, _, row, is⟩ := steps x (.head _)
      have := row.one
      have := ih fun y mem => steps y (.tail _ mem)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have none : remaining.val = 0 → (xs.map (·.2)).sum = 0 := fun empty => by
    refine List.sum_eq_zero fun n mem => ?_
    obtain ⟨x, in', rfl⟩ := List.mem_map.mp mem
    by_contra some'
    have := left x in' some'
    omega
  refine ⟨none, ?_⟩
  rw [all]
  split
  · rename_i empty
    rw [none empty]
  · omega

end

end DispatchProof.OnSpec
