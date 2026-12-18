import Proof.RoceTick.Model

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof

/-- The inputs outside of the queue pair and its generator. -/
structure Input where
  now : U64
  stop : U64
  node : event.NodeId
  count : U64
  seq : U64
  sourced : U64

/-- Keep the actual raw words and the extra outputs needed by the host. -/
structure Charge where
  g : FlowGeneratorState
  r : RoceGenerator
  seq : U64
  sourced : U64
  sent : Option RoceEmission
  timer : Option U64

def idle (i : Input) (g : FlowGeneratorState) (r : RoceGenerator) : Charge :=
  ⟨g, r, i.seq, i.sourced, none, none⟩

def balance (r : RoceGenerator) (n : U128) : RoceGenerator :=
  {r with pacer := {r.pacer with credit_quanta := n}}

abbrev Step (α : Type) := Result (core.result.Result α scalar.ExecutionError)

/-- Both a successful execution and the first checked error are observable.
    An error specifies no post-state. -/
inductive Agrees {α : Type} (check : Option scalar.ExecutionError) (run : Step α)
    (post : α → Prop) : Prop
  | success (v : α) (h : check = none) (he : run = ok (.Ok v)) (hp : post v)
  | error (err : scalar.ExecutionError) (h : check = some err) (he : run = ok (.Err err))

theorem Agrees.passes {α : Type} {c : Option scalar.ExecutionError} {run : Step α}
    {post : α → Prop} (h : Agrees c run post) (hc : c = none) :
    ∃ x, run = ok (.Ok x) ∧ post x := by
  cases h with
  | success v _ he hp => exact ⟨v, he, hp⟩
  | error e h => simp [hc] at h

theorem Agrees.rejects {α : Type} {c : Option scalar.ExecutionError} {run : Step α}
    {post : α → Prop} (h : Agrees c run post) (e : scalar.ExecutionError) (hc : c = some e) :
    run = ok (.Err e) := by
  cases h with
  | success v h => simp [hc] at h
  | error err h he =>
    rw [hc] at h
    exact (Option.some.inj h).symm ▸ he

def grow (g : FlowGeneratorState) (retransmit : Bool) (next : U64) : Option FlowGeneratorState :=
  if retransmit then some g else
    (U64.checked_add g.packets_emitted 1#u64).map fun n =>
      {g with bytes_emitted := next, packets_emitted := n}

def arm (now : U64) (r : RoceGenerator) (outstanding : Bool) : Option (U64 × Option U64) :=
  if r.rto_ns != 0#u64 && !outstanding then
    (U64.checked_add now r.rto_ns).map fun d => (d, some d)
  else some (r.rto_deadline_ns, none)

/-- Hand composition of the successful-send arm of scalar.rs:5415–5446.
    The host's mutable fields are explicit return values here. -/
def issue (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (earned cost : U128) (size : U64) : Step Charge := do
  let left ← earned - cost
  let retransmit := decide (r.next_psn < g.bytes_emitted)
  let outstanding := decide (r.snd_una < g.bytes_emitted)
  let p ← RustRoceTick.scalar.allocate_payload_id i.node i.count i.seq
  match p with
  | none => ok (.Err (.PayloadSequenceOverflow i.node))
  | some payload =>
    match U64.checked_add i.seq 1#u64 with
    | none => ok (.Err (.PayloadSequenceOverflow i.node))
    | some seq =>
      match U64.checked_add i.sourced 1#u64 with
      | none => ok (.Err (.CounterOverflow i.node))
      | some sourced =>
        let next ← r.next_psn + size
        match grow g retransmit next with
        | none => ok (.Err (.CounterOverflow i.node))
        | some updated =>
          match arm i.now r outstanding with
          | none => ok (.Err (.GeneratorTimeOverflow g.flow))
          | some (deadline, timer) =>
            let after := {balance r left with next_psn := next, rto_deadline_ns := deadline}
            ok (.Ok ⟨updated, after, seq, sourced,
              some ⟨r.next_psn, size, retransmit, payload⟩, timer⟩)

def newTimer (c : SenderConfig) (s : SenderState) : Bool :=
  c.rtoNs != 0 && !(s.sndUna < s.bytesEmitted)

/-- The host's checked additions on the send arm, in program order. -/
def issueCheck (i : Input) (flow : event.FlowId) (c : SenderConfig) (s : SenderState) :
    Option scalar.ExecutionError :=
  if i.seq.val < maxU64 ∧ i.node.val + i.count.val * i.seq.val ≤ maxU64 then
    if i.sourced.val < maxU64 ∧ (s.nextPsn < s.bytesEmitted ∨ s.packetsEmitted < maxU64) then
      if newTimer c s ∧ maxU64 < i.now.val + c.rtoNs then some (.GeneratorTimeOverflow flow)
      else none
    else some (.CounterOverflow i.node)
  else some (.PayloadSequenceOverflow i.node)

/-- Actual host outputs, including values absent from the LeanGuard sender view. -/
structure Paid (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (d : SenderState × Option Emission) (a : Charge) : Prop where
  config : senderConfig a.r = senderConfig r
  controller : a.r.controller = r.controller
  flow : a.g.flow = g.flow
  armed : a.r.pacer_armed = r.pacer_armed
  parked : a.r.window_parked = r.window_parked
  departure : a.g.next_emission.departure_time_ns = g.next_emission.departure_time_ns
  view : senderState a.g a.r = d.1
  packet : a.sent.map emission = d.2
  payload : a.sent.map (·.payload.val) = d.2.map fun _ => i.node.val + i.count.val * i.seq.val
  seq : a.seq.val = i.seq.val + d.2.isSome.toNat
  sourced : a.sourced.val = i.sourced.val + d.2.isSome.toNat
  timer : a.timer.map UScalar.val =
    if d.2.isSome && newTimer (senderConfig r) (senderState g r)
      then some (i.now.val + r.rto_ns.val) else none

theorem grow_exact (g : FlowGeneratorState) (b : Bool) (next : U64) :
    if b = true ∨ g.packets_emitted.val < maxU64 then
      ∃ n, grow g b next = some n ∧ n.flow = g.flow ∧ n.next_emission = g.next_emission ∧
        n.bytes_emitted.val = (if b then g.bytes_emitted.val else next.val) ∧
        n.packets_emitted.val = (if b then g.packets_emitted.val else g.packets_emitted.val + 1)
    else grow g b next = none := by
  cases b
  · have h := add64 g.packets_emitted 1#u64
    rw [show (1#u64).val = 1 from rfl] at h
    by_cases hp : g.packets_emitted.val < maxU64
    · rw [ite_eq_left (show g.packets_emitted.val + 1 ≤ maxU64 from hp)] at h
      obtain ⟨n, hn, vn⟩ := h
      simp [grow, hp, hn, vn]
    · rw [ite_eq_right (show ¬g.packets_emitted.val + 1 ≤ maxU64 from hp)] at h
      simp [grow, hp, h]
  · simp [grow]

theorem arm_exact (g : FlowGeneratorState) (r : RoceGenerator) (now : U64) :
    let timer := newTimer (senderConfig r) (senderState g r)
    let a := arm now r (decide (r.snd_una < g.bytes_emitted))
    if timer ∧ maxU64 < now.val + r.rto_ns.val then a = none
    else ∃ d t, a = some (d, t) ∧
      d.val = (if timer then now.val + r.rto_ns.val else r.rto_deadline_ns.val) ∧
      t.map UScalar.val = (if timer then some (now.val + r.rto_ns.val) else none) := by
  have hp : (r.rto_ns != 0#u64 && !decide (r.snd_una < g.bytes_emitted)) =
      newTimer (senderConfig r) (senderState g r) := by
    rw [Bool.eq_iff_iff]
    simp [newTimer, senderConfig, senderState]
    intro _
    exact Nat.not_lt.symm.trans (decide_eq_false_iff_not).symm
  simp only [arm, hp]
  cases newTimer (senderConfig r) (senderState g r) with
  | false => simp
  | true =>
    have h := add64 now r.rto_ns
    by_cases fit : now.val + r.rto_ns.val ≤ maxU64
    · rw [ite_eq_left fit] at h
      obtain ⟨d, hd, vd⟩ := h
      simp [Nat.not_lt.mpr fit, hd, vd]
    · rw [ite_eq_right fit] at h
      simp [Nat.lt_of_not_ge fit, h]

end RoceTickProof
