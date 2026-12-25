import Proof.Pfc.ValidatedControls

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.image RustTime.validate RustTime.validate.pfc.reserve

/-- Data packets that a sender has not seen acknowledged, and the frames
that it can still send. -/
abbrev SenderCounts := U64 × U64
abbrev ReceiverCounts := U64 × U64
abbrev Receivers (R : Type) := core.ops.function.FnMut R Unit (Option ReceiverCounts)

def senders (rows : List SenderCounts) (initial : Roce) : Result Roce :=
  rows.foldlM (fun a r => a.sender r.1 r.2) initial

def residentData (rows : List SenderCounts) : Nat :=
  (rows.map fun r => r.1.val - r.2.val).sum

def residentReplies (rows : List ReceiverCounts) : Nat :=
  (rows.map fun r => r.2.val - r.1.val).sum

private theorem wide_difference {x y z : U128} (run : x - y = ok z) :
    z.val = x.val - y.val := by
  have result := UScalar.sub_equiv x y
  simp [run] at result
  omega

private theorem saturating (a b : U128) :
    (core.num.U128.saturating_sub a b).val = a.val - b.val := by
  have := U128.le_max a
  simp only [core.num.U128.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U128_numBits_eq, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

private theorem sender_exact {rows : List SenderCounts} {initial out : Roce}
    (run : senders rows initial = ok out) :
    out.resident.val = initial.resident.val + residentData rows := by
  induction rows generalizing initial with
  | nil =>
    change ok initial = ok out at run
    rw [← ok.injEq.mp run]
    simp [residentData]
  | cons e tail ih =>
    obtain ⟨n, frames⟩ := e
    rw [senders, List.foldlM_cons] at run
    obtain ⟨mid, adjust, advance⟩ := bound run
    simp only [Roce.sender, lift, bind_ok] at adjust
    obtain ⟨pending, diff, adjust⟩ := bound adjust
    have left := UScalar.sub_equiv n frames
    simp [diff] at left
    obtain ⟨resident, add, adjust⟩ := bound adjust
    have amount := plus_wide add
    rw [core.convert.num.FromU128U64.from_val_eq] at amount
    rw [ih advance, ← ok.injEq.mp adjust]
    simp only [residentData, List.map_cons, List.sum_cons]
    omega

private theorem replies_exact {R : Type} {next : Receivers R} {it : R}
    {rows : List ReceiverCounts} {initial out : U128}
    (enum : Enumerates next it rows) (run : host_loop next it initial = ok out) :
    out.val = initial.val + residentReplies rows := by
  induction rows generalizing initial it with
  | nil =>
    obtain ⟨_, empty⟩ := enum
    rw [host_loop] at run
    simp only [empty, bind_ok, uncurry, ok.injEq] at run
    simp [residentReplies, run]
  | cons e tail ih =>
    obtain ⟨data, replies⟩ := e
    obtain ⟨rest, head, more⟩ := enum
    rw [host_loop] at run
    simp only [head, uncurry, bind_ok, lift] at run
    obtain ⟨issued, subtract, run⟩ := bound run
    obtain ⟨sum, add, run⟩ := bound run
    have issuedCount := UScalar.sub_equiv replies data
    simp [subtract] at issuedCount
    rw [ih more run, plus_wide add, core.convert.num.FromU128U64.from_val_eq]
    simp only [residentReplies, List.map_cons, List.sum_cons]
    omega

/-- The transmissions and events that the validator reserves at a host with
PFC. Each packet that is still to be sent asks for service when it joins the
queue, and each control frame may ask. A PAUSE at the same instant can make
any of these ready events come to nothing, so each has an event of its own. -/
theorem host_valid {R C : Type} {next : Receivers R} {it : R}
    {controls : core.ops.function.FnOnce C Unit U128} {ctx : C}
    {roce : Roce} {queued tx events remaining used : U128}
    {sending : List SenderCounts} {receiving : List ReceiverCounts}
    (sent : senders sending ⟨0#u128⟩ = ok roce)
    (enum : Enumerates next it receiving)
    (run : host next controls roce it queued tx events ctx = ok (remaining, used)) :
    ∃ frames, controls.call_once ctx () = ok frames ∧
      remaining.val = tx.val - (residentData sending + residentReplies receiving - queued.val) ∧
      used.val = events.val + if remaining.val = 0 then 0 else tx.val + frames.val := by
  have resident := sender_exact sent
  simp only [show (0#u128).val = 0 from rfl, Nat.zero_add] at resident
  simp only [host, lift, bind_ok, bne_iff_ne, ne_eq, UScalar.eq_equiv] at run
  obtain ⟨replies, count, run⟩ := bound run
  have arrived := replies_exact enum count
  simp at arrived
  obtain ⟨frames, controlled, run⟩ := bound run
  obtain ⟨asks, ask, run⟩ := bound run
  obtain ⟨prior, combine, run⟩ := bound run
  obtain ⟨still, reduce, run⟩ := bound run
  have rest := wide_difference reduce
  rw [saturating, plus_wide combine, resident, arrived] at rest
  refine ⟨frames, controlled, ?_⟩
  split at run
  case isFalse none =>
    simp only [ok.injEq, Prod.mk.injEq] at run
    have stop : still.val = 0 := by simpa using none
    rw [← run.1, ← run.2, rest, ← rest, stop]
    simp
  case isTrue busy =>
    obtain ⟨cost, plus, run⟩ := bound run
    simp only [ok.injEq, Prod.mk.injEq] at run
    change still.val ≠ 0 at busy
    rw [← run.1, ← run.2, ite_eq_right busy, plus_wide plus, plus_wide ask]
    exact ⟨rest, rfl⟩

variable {H : Type} {ops : History H} {cur : Option H} {v : Commands}
  {nodes : Slice NodeDescriptor} {channels : Slice RemoteChannel} {work : Slice ControlWork}
  {node : NodeDescriptor} {target : Nat}

/-- **What a host can still send and cause**, with the count of `reserve::controls`: the closure of the caller reads the slot
of the host in the table that this function fills from zero (`counts`). A host without a transmission left causes nothing. -/
theorem host_counts {R C : Type} {next : Receivers R} {it : R}
    {pending : core.ops.function.FnOnce C Unit U128} {ctx : C}
    {roce : Roce} {queued tx events remaining used : U128}
    {sending : List SenderCounts} {receiving : List ReceiverCounts} {zeros : Slice U128}
    (reads : ReadsCommands ops cur v)
    (valid : ∀ c ∈ channels.val, c.target.val < nodes.val.length)
    (aligned : work.val.length = channels.val.length)
    (atNode : nodes.val[target]? = some node) (isHost : node.kind = .Host)
    (zero : zeros.val[target]? = some 0#u128)
    (counts : ∀ frames, pending.call_once ctx () = ok frames →
      ∃ out, controls ops nodes channels work cur zeros = ok out ∧ out.val[target]? = some frames)
    (sent : senders sending ⟨0#u128⟩ = ok roce) (enum : Enumerates next it receiving)
    (run : host next pending roce it queued tx events ctx = ok (remaining, used)) :
    remaining.val = tx.val - (residentData sending + residentReplies receiving - queued.val) ∧
      used.val = events.val +
        if remaining.val = 0 then 0 else tx.val + stillArriving v target 0 channels.val work.val := by
  obtain ⟨frames, called, rest, all⟩ := host_valid sent enum run
  obtain ⟨out, filled, at_⟩ := counts frames called
  obtain ⟨row, slot, total⟩ := controls_exact reads valid aligned atNode isHost zero filled
  rw [at_, Option.some.injEq] at slot
  refine ⟨rest, ?_⟩
  rw [all, slot, total]
  simp

end PfcControl.Validated
