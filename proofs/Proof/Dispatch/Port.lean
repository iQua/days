import Proof.Dispatch.Admission

/-! # The plain port adapter used by the TCP cut

This instantiates the extracted driver with the host library calls for
the two branches in the projection. The selected packet's byte count,
link, target and successful recording are fixed by the capture. Other
branches are outside this adapter. Each state field and both batches
come from the returned values of the port and publication functions.
-/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof ServiceProof
open DispatchSpec FelProof FelProof.Live Lists FelProof.Witness
open PfcControl PhysicalQueue Reception

structure Port where
  fifo : Slice event.PayloadId
  busy : Option event.PayloadId
  pending : Bool
  departed : U64
  cursor : U64

def active : Port where
  fifo := waiting
  busy := some parent.payload
  pending := false
  departed := 0#u64
  cursor := 5#u64

def awake : Port :=
  { active with busy := none, pending := true, departed := 1#u64, cursor := 6#u64 }

def serving : Port :=
  { awake with
    fifo := Plain.emptyQueue
    busy := some send.payload
    pending := false
    cursor := 8#u64 }

def portOps : scalar.ScalarDispatch Port where
  dispatch_into x _ h a _ := do
    match h with
    | .HostTxComplete =>
      let (result, busy, pending, departed) ←
        scalar.pfc.host.complete ops OrderedSet.ops read kinds a x.fifo x.busy
          x.pending x.departed none [] []
      match result with
      | .Ok reserved =>
        let (r, cursor, children) ←
          scalar.pfc.host.Completion.issue reserved a (.Ok ()) x.cursor blank
        ok (r, {x with busy, pending, departed, cursor}, children)
      | .Err _ => fail .panic
    | .HostTxReady =>
      let (choice, fifo, busy, pending, _) ←
        scalar.pfc.host.ready ops OrderedSet.ops read kinds a.target line.id x.fifo
          x.busy x.pending none none [] []
      match choice with
      | .Ok (some (_, payload)) =>
        let result ← line.arrival_time_ns a.key.time_ns send.bytes
        match result with
        | .Ok arrival =>
          match U64.checked_sub arrival line.propagation_ns with
          | some due =>
            let (r, cursor, children) ← scalar.pfc.egress.Suffix.emit
              (.Service payload due arrival (.Ok send.target)) a x.cursor blank
            ok (r, {x with fifo, busy, pending, cursor}, children)
          | none => fail .panic
        | .Err _ => fail .panic
      | _ => fail .panic
    | _ => fail .panic
  take_timers_into x _ := ok (x, alloc.vec.Vec.new scalar.SupersededTimer)

def hostNode : Descriptor := {id := 0#u64, kind := .Host, state_slot := 0#u32}
def receiver : Descriptor := {id := 19#u64, kind := .Switch, state_slot := 0#u32}
def endpoint : Descriptor := {id := 16#u64, kind := .Switch, state_slot := 1#u32}

abbrev Audit := List (ObservationArgs Port)

def driver (hot : Bool) : Driver Unit Port Audit where
  hot := hot
  copy := {cloneInst := {clone := fun _ => ok ()}}
  ops := portOps
  callback :=
    { FnOnceInst := {call_once := fun _ _ => ok ()},
      call_mut := fun log row => ok ((), row :: log) }
  nodes := Slice.from [hostNode, receiver, endpoint] (by scalar_tac)
  stop := 3000000000#u64
  horizon := some 118#u64

/-- A finite reachability invariant. The queue relation, canonical
    prefix, trace and inventory are all derived separately. -/
def view : View Plain.Ports Port where
  arena x := fun
    | .host => [Plain.port (Plain.contentsOf x.fifo)
        (x.busy.toList.map UScalar.val) x.pending x.departed.val]
    | .switch => network.stateArena .switch
  cursor x i := if i = source.id then x.cursor.val else 0
  valid x s :=
    (x = active ∧ s.pending = firstState.pending) ∨
    (x = awake ∧ s.pending = secondState.pending) ∨
    (x = serving ∧ s.pending = finalState.pending)

theorem finish_call :
    ∃ out, (∀ n old, portOps.dispatch_into active n .HostTxComplete parent old =
      ok (.Ok (), awake, out)) ∧ out.val = [ready] := by
  obtain ⟨_, _, _, _, reserve, out, issue, wrote, _⟩ := completion
  refine ⟨out, ?_, wrote⟩
  intro n old
  simp only [portOps, active, reserve, bind_ok, issue, uncurry]
  rfl

theorem start_call :
    ∃ out, (∀ n old, portOps.dispatch_into awake n .HostTxReady ready old =
      ok (.Ok (), serving, out)) ∧
        out.val = (send.pair 234#u64 1234#u64 7#u64).map Recorded.event := by
  obtain ⟨_, ⟨rest, readyCall, empty⟩, out, sent, emit, _⟩ := service_pair
  have done : rest = Plain.emptyQueue := by rw [Slice.eq_iff]; exact empty
  subst rest
  obtain ⟨_, _, _, _, rows⟩ := sent_result sent
  obtain ⟨clock, subtract, _⟩ := sent
  have arrival : line.arrival_time_ns ready.key.time_ns send.bytes = ok (.Ok 1234#u64) := clock
  have departure : U64.checked_sub 1234#u64 line.propagation_ns = some 234#u64 := subtract
  refine ⟨out, ?_, rows⟩
  intro n old
  simp only [portOps, awake, active, readyCall, bind_ok, arrival, departure, emit, uncurry]
  rfl

private theorem kind_inj {a b : event.EventKind} (eq : kind a = kind b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

private theorem key_inj {a b : event.EventKey} (eq : key a = key b) : a = b := by
  have t := UScalar.eq_of_val_eq (i := a.time_ns) (j := b.time_ns)
    (congrArg EventKey.timeNs eq)
  have p := UScalar.eq_of_val_eq (i := a.phase) (j := b.phase) (congrArg EventKey.phase eq)
  have o := UScalar.eq_of_val_eq (i := a.origin_node) (j := b.origin_node)
    (congrArg EventKey.originNode eq)
  have s := UScalar.eq_of_val_eq (i := a.origin_seq) (j := b.origin_seq)
    (congrArg EventKey.originSeq eq)
  cases a
  cases b
  congr

theorem wire_injective {a b : Raw} (eq : wire a false = wire b false) : a = b := by
  have k := key_inj (a := a.key) (b := b.key) (congrArg Event.key eq)
  have t := UScalar.eq_of_val_eq (i := a.target) (j := b.target) (congrArg Event.target eq)
  have h := kind_inj (a := a.kind) (b := b.kind) (congrArg Event.kind eq)
  have p := UScalar.eq_of_val_eq (i := a.payload) (j := b.payload) (congrArg Event.payload eq)
  cases a
  cases b
  congr

end DispatchProof.Tcp
