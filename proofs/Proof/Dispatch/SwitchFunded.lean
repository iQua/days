import Proof.Dispatch.SwitchLent
import Proof.Dispatch.SwitchMetered

/-! # An arrival at a port with credits

`creditedArrival` is the protocol: the policy of the queue decides, the monitor of the
incoming link counts the units of a packet that stays, and an idle port wakes if its credits
pay for the packet that goes next. `credited_touched` proves that the shipped call does this
at all five disciplines. -/

namespace DispatchProof.SwitchArrive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm ServiceProof SwitchReady
open HostArm (Calm kindOf linkOf flowOf)

/-! ## The protocol -/

/-- The packet for which a port wakes. -/
def rings (wake : scalar.credit.Wake) (a : Raw) (c : image.CreditQueueState)
    (kind : model.SchedulerKind (model.WfqSchedulerState Library.Finish WfqProof.Q)) (seen : List Seen) :
    Option event.PayloadId :=
  match wake with
  | .None => none
  | .Direct => some a.payload
  | .Select => (afforded c kind seen).map tokenOf

/-- **What an arrival does at a port with credits.** The arriving packet spends no credits of
    the port, and no credit frame leaves. -/
def creditedArrival (via : HostArm.Paths) (kept : Kept) (wake idle : Bool) (waiting : List Seen) (content : Option Content) (a : Raw)
    (seq : U64) : Option (Landing Kept) :=
  match kept.queues, kept.bytes, content with
  | [q], some v, some (time, packet) =>
    match creditOf q.pfc, v.val[0]?, U64.checked_add kept.arrived 1#u64, flowOf kept.net packet.flow with
    | some c, some bytes, some arrived, some f =>
      match decides kept q bytes waiting.length packet a with
      | none => none
      | some act =>
        if QueueSpec.kept act = true then
          match joined kept.net q waiting packet a.key.time_ns a.target, U64.checked_add bytes packet.size_bytes,
              billed c.ingresses (enteredOver kept.net (via packet.id) a.target q.egress_link f packet.kind) packet.size_bytes with
          | some (place, q'), some charged, some ingresses =>
            let seen : Seen := some (time, { packet with ecn_marked := false })
            let c' := { c with ingresses := ingresses }
            let next := rings (if (q.egress_link.isSome && idle && !wake) = true
              then called c.egress packet.size_bytes (decide (waiting.length = 0)) else .None) a c' q'.scheduler
              (waiting.insertIdx place seen)
            some { rest := { kept with queues := [{ q' with pfc := withCredit q.pfc c' }], arrived := arrived
                                       bytes := some (v.set 0#usize charged) }
                   wake := wake || next.isSome, place := some place, seen := seen, mark := decide (act = .mark)
                   rows := next.toList.map fun id => Host.wake { a with payload := id } seq }
          | _, _, _ => none
        else (U64.checked_add kept.dropped 1#u64).map fun dropped =>
          { rest := { kept with arrived := arrived, dropped := dropped }, wake := wake, place := none, seen := none
            mark := false, rows := [] }
    | _, _, _, _ => none
  | _, _, _ => none

/-! ## Facts about the port -/

variable {image : SimulationImage (family (Role H))} {net : RustTime.image.SimulationImage}

/-- **A port with credits**, whose ECN policy the validator accepted. -/
def Funded (HPCC : Bool) (image : SimulationImage (family (Role H))) (net : RustTime.image.SimulationImage) (kept : Kept) : Prop :=
  Credited HPCC image net kept ∧ ∀ q, kept.queues = [q] → QueueRole.Admitted q.drop_mark

theorem Funded.after {HPCC : Bool} {kept kept' : Kept} {q q' : RustTime.image.SwitchQueueState} {c c' : RustTime.image.CreditQueueState}
    (good : Funded HPCC image net kept) (one : kept.queues = [erase q]) (one' : kept'.queues = [erase q'])
    (which : creditOf q.pfc = some c) (which' : q'.pfc = withCredit q.pfc c') (policy : q'.drop_mark = q.drop_mark)
    (egress : q'.egress_link = q.egress_link)
    (alike : ∀ m' ∈ c'.ingresses.val, ∃ m ∈ c.ingresses.val, Kin m m') : Funded HPCC image net kept' := by
  obtain ⟨port, adm⟩ := good
  constructor
  · intro r eq
    obtain rfl := List.singleton_inj.mp (one'.symm.trans eq)
    obtain ⟨c0, is, told, claims⟩ := port _ one
    have is : creditOf q.pfc = some c0 := (creditOf_unrecorded _).symm.trans is
    obtain rfl : c = c0 := Option.some.inj (which.symm.trans is)
    refine ⟨c', ?_, ?_, fun e l link look m' mem => ?_⟩
    · rw [show (erase q').pfc = unrecorded q'.pfc from rfl, creditOf_unrecorded, which', creditOf_with]
    · rw [show (erase q').pfc = unrecorded q'.pfc from rfl, telemetric_unrecorded, which']
      exact fun off => (withCredit_int which c').1.trans (telemetric_unrecorded.mp told off)
    obtain ⟨m, mem, same, index⟩ := alike m' mem
    rw [same, index]
    exact claims e l (egress ▸ link) look m mem
  · intro r eq
    obtain rfl := List.singleton_inj.mp (one'.symm.trans eq)
    have := adm _ one
    simpa only [erase, policy] using this

/-! ## The wake-up -/

/-- **The wake-up after the decision.** `q` is the queue with the packet in it. -/
theorem credit_wakes {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : event.Event} {slot zero : Usize}
    {before out : alloc.vec.Vec event.Event} {s : RustTime.image.SwitchState} {q : RustTime.image.SwitchQueueState}
    {c : RustTime.image.CreditQueueState} {wake : scalar.credit.Wake} {mark mark' : Bool}
    (read : x.switch_states.val[slot.val]? = some s) (lone : s.queues.val = [q])
    (first : zero.val = 0) (which : creditOf q.pfc = some c)
    (idle : wake = .Select → q.in_service = none ∧ q.tx_ready_pending = false)
    (asks : wake = .Direct → q.tx_ready_pending = true) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (named : (seenOf x q.queue.contents).map (fun x => x.map fun y => y.2.id.val) =
      (q.queue.contents.map (·.val)).map some)
    (run : (match wake with
      | scalar.credit.Wake.None => ok (core.result.Result.Ok mark, x, before)
      | scalar.credit.Wake.Direct => do
        let (ss, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice RustTime.image.SwitchState) x.switch_states slot
        let (r2, i, children1) ← scalar.pfc.egress.Suffix.emit (scalar.pfc.egress.Suffix.Wake (some a.payload)) a
          ss.next_origin_seq before
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v8 := index_mut_back { ss with next_origin_seq := i }
          ok (core.result.Result.Ok mark, { x with switch_states := v8 }, children1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame scalar.ExecutionError) residual
          let v8 := index_mut_back { ss with next_origin_seq := i }
          ok (r3, { x with switch_states := v8 }, children1)
      | scalar.credit.Wake.Select => do
        let (r2, self3, children1) ←
          scalar.switch.TransitionState.switch_credit_claim_and_emit x node a slot zero before
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok mark, self3, children1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame scalar.ExecutionError) residual
          ok (r3, self3, children1)) = ok (.Ok mark', y, out)) :
    ∃ last states s', let next := rings wake a c q.scheduler (seenOf x q.queue.contents)
      scalar.pfc.egress.Suffix.emit (.Wake next) a s.next_origin_seq before = ok (.Ok (), last, out) ∧
      y = { x with switch_states := states } ∧ states.val = x.switch_states.val.set slot.val s' ∧
      s' = { s with queues := s'.queues, next_origin_seq := last } ∧
      s'.queues.val = [{ q with tx_ready_pending := q.tx_ready_pending || next.isSome }] ∧
      ∀ id, next = some id → id = a.payload ∨ id ∈ q.queue.contents := by
  cases wake with
  | None =>
    cases same run
    obtain ⟨long, eq⟩ := List.getElem?_eq_some_iff.mp read
    exact ⟨s.next_origin_seq, x.switch_states, s, rfl, rfl, by rw [← eq, List.set_getElem_self], rfl, by simp [rings, lone], nofun⟩
  | Direct =>
    dsimp only at run
    obtain ⟨⟨s1, put⟩, readState, run⟩ := bound run
    obtain ⟨atState, write⟩ := taken readState
    obtain rfl : s = s1 := Option.some.inj (read.symm.trans atState)
    obtain ⟨⟨r, last, sent⟩, emit, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    cases same run
    exact ⟨last, _, _, emit, rfl, write _, rfl, by
      have t := asks rfl
      rw [lone, show { q with tx_ready_pending := q.tx_ready_pending || _ } = q from by
        rw [show (q.tx_ready_pending || (rings .Direct a c q.scheduler (seenOf x q.queue.contents)).isSome) =
          q.tx_ready_pending from by rw [t]; rfl]], fun _ is => .inl (Option.some.inj is).symm⟩
  | Select =>
    dsimp only at run
    obtain ⟨⟨r, z, sent⟩, claim, run⟩ := bound run
    replace run := passed run
    rcases run with ⟨_, rfl, run⟩ | ⟨_, rfl, run⟩
    swap
    · failed run
    cases same run
    obtain ⟨free, open'⟩ := idle rfl
    obtain ⟨next, last, states, s', chosen, emit, yEq, wrote, shape, queues, waits⟩ :=
      claimed read lone first which free open' store named claim
    have token : rings .Select a c q.scheduler (seenOf x q.queue.contents) = next := by
      have := congrArg (Option.map tokenOf) chosen
      rw [Option.map_map, show tokenOf ∘ UScalar.val = id from funext token_val, Option.map_id, id_eq] at this
      exact this.symm
    refine ⟨last, states, s', ?_, yEq, wrote, shape, ?_, fun id is => .inr (waits id (by rwa [token] at is))⟩
    · rw [token]; exact emit
    · rw [token, queues, open', Bool.false_or]

end DispatchProof.SwitchArrive
