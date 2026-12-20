import Proof.Wfq.Switch

/-! Service completion uses the descriptor of the busy packet. Its
retirement precedes the possible next reservation, under the current
pause mask. A mismatched completion never runs the discipline. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics PfcControl PfcControl.HostRole PfcControl.SwitchRole
open PfcControl.Switch

variable {A T : Type} {a : wfq.Arithmetic A Q Nat} {table : wfq.Tags T Q} {get : Lookup T}
  {s : State T} {ids : List PayloadId} {p : PacketDescriptor}

def finish (a : wfq.Arithmetic A Q Nat) (table : wfq.Tags T Q) (s : State T)
    (p : PacketDescriptor) (e : Event) (rate : U64) (_ : Unit) : Result Switch.Status := do
  let (answer, _) ← wfq.complete a table s p e.key.time_ns rate e.target
  ok answer

def Retired (a : wfq.Arithmetic A Q Nat) (table : wfq.Tags T Q) (get : Lookup T)
    (s out : State T) (ids : List PayloadId) (p : PacketDescriptor) (e : Event) (rate : U64) : Prop :=
  wfq.complete a table s p e.key.time_ns rate e.target = ok (.Ok (), out) ∧
  WfqSpec.complete (WfqProof.port get s ids (some p.id)) rate.val e.key.time_ns.val (packet p) =
    .ok (WfqProof.port get out ids none) ∧
  Live get out ids none ∧ get out.packet_finish_times p.id.val = none ∧
    ∀ id ∈ ids, get out.packet_finish_times id.val = get s.packet_finish_times id.val

theorem retire (ex : Exact a) (map : Table table get) (live : Live get s ids (some p.id))
    (e : Event) (rate : U64) (time : s.last_updated_ns.val ≤ e.key.time_ns.val)
    (counted : 0 < count s p) :
    ∃ out, Retired a table get s out ids p e rate ∧ finish a table s p e rate () = ok (.Ok ()) := by
  obtain ⟨out, run, valid, step, change⟩ := WfqProof.complete_refines ex map live.valid
    e.key.time_ns rate e.target ids time counted (live.present p.id (by simp))
  exact ⟨out, ⟨run, step, live.retire valid step change⟩, by simp [finish, run]⟩

theorem wrong_completion (a : wfq.Arithmetic A Q Nat) (table : wfq.Tags T Q) (s : State T)
    (p : PacketDescriptor) (e : Event) (rate departed : U64)
    (busy next : Option PayloadId) (pending : Bool) (wrong : busy ≠ some e.payload) :
    pfc.egress.complete (BuiltinFnOnce _ _) e next busy pending departed
      (finish a table s p e rate) =
        ok (.Err (.UnexpectedTxComplete e.target busy e.payload), busy, pending, departed) := by
  cases busy with
  | none => rfl
  | some id =>
    have ne : id ≠ e.payload := fun eq => wrong (congrArg some eq)
    simp [pfc.egress.complete, ne]

/-- For plain service the next candidate is the queue head, for a credit
queue it is the current grant's choice. Both may be absent. -/
theorem release (ex : Exact a) (map : Table table get) (live : Live get s ids (some p.id))
    (e : Event) (rate departed : U64) (next : Option PayloadId) (pending : Bool)
    (same : e.payload = p.id) (time : s.last_updated_ns.val ≤ e.key.time_ns.val)
    (counted : 0 < count s p) :
    ∃ out result, Retired a table get s out ids p e rate ∧
      pfc.egress.complete (BuiltinFnOnce _ _) e next (some p.id) pending departed
        (finish a table s p e rate) = ok result ∧
      result.2.1 = none ∧ result.2.2.1 = (pending || next.isSome) ∧
      if departed.val = maxWord then
        result.1 = .Err (.CounterOverflow e.target) ∧ result.2.2.2 = departed
      else result.1 = .Ok (if pending then none else next) ∧
        result.2.2.2.val = departed.val + 1 := by
  obtain ⟨out, retired, call⟩ := retire ex map live e rate time counted
  have add := HostRole.increment departed
  refine ⟨out, ?_⟩
  simp only [pfc.egress.complete, same, ite_true, BuiltinFnOnce, call, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, lift, retired, true_and]
  split at add <;> rename_i full
  · cases next <;> cases pending <;>
      simp [core.option.Option.is_some, add, bind_ok, uncurry, core.option.Option.ok_or,
        core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, full]
  · obtain ⟨after, step, eq⟩ := add
    cases next <;> cases pending <;>
      simp [core.option.Option.is_some, step, bind_ok, uncurry, core.option.Option.ok_or,
        full, eq]

variable {D K C P F I : Type} {ops : pfc.host.Queue D} {values : D → List PayloadId} {q : D}
  {ctrl : pfc.reception.Controllers C} {sets : Reception.Sets C}
  {read : Reception.PacketRead P} {flows : Reception.FlowRead F} {packets : P} {image : F}
  {lanes : pfc.order.Lane K} {contents : K → List U64} {lookup : OrderRead I K} {slot : I}
  {b : pfc.egress.Buffer K} {cursor : U64} {m : Pfc.PauseMask} {xs : Packets} {hop : Hop}

/-- On a monitored port the selector of the next reservation is also
extracted. M10's completion postcondition includes counter overflow. -/
theorem monitored_release (ex : Exact a) (map : Table table get)
    (live : Live get s (values q) (some p.id))
    (pre : BufferView contents b (xs.map (traffic hop)) cursor)
    (deque : Deque ops values q) (ds : Descriptors read flows packets image (values q) xs)
    (counts : Reception.Counts ctrl sets m) (rings : Switch.Storage.Rings lanes contents)
    (getOrder : lookup.call_once slot () = ok b.order)
    (e : Event) (rate departed : U64) (pending : Bool)
    (same : e.payload = p.id) (time : s.last_updated_ns.val ≤ e.key.time_ns.val)
    (counted : 0 < count s p) :
    ∃ out hit reads result, Retired a table get s out (values q) p e rate ∧
      pfc.order.first lanes ops ctrl lookup read flows e.target q sets slot packets image =
        ok (.Ok (hit, reads)) ∧
      pfc.egress.complete (BuiltinFnOnce _ _) e (hit.map Prod.snd) (some p.id) pending departed
        (finish a table s p e rate) = ok result ∧
      CompletionView e (Switch.port m (xs.map (traffic hop)) (some p.id) pending cursor)
        (some p.id) departed (.Ok ()) result ∧ (some p.id : Option PayloadId) = some e.payload := by
  obtain ⟨out, retired, call⟩ := retire ex map live e rate time counted
  obtain ⟨hit, reads, result, first, run, view⟩ :=
    Switch.release_refines (finish := BuiltinFnOnce _ _) (ctx := finish a table s p e rate)
      pre deque ds counts rings getOrder e (some p.id) pending departed (.Ok ()) (fun _ => call)
  exact ⟨out, hit, reads, result, retired, first, run, view, congrArg some same.symm⟩

end WfqProof
