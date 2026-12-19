import Proof.Pfc.ValidatedWakes

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.image RustTime.validate RustTime.validate.pfc.reserve

/-- Data opportunities, remaining pacing ticks and configured RTO. -/
abbrev SenderCounts := U64 × U64 × U64
abbrev ReceiverCounts := U64 × U64
abbrev Receivers (R : Type) := core.ops.function.FnMut R Unit (Option ReceiverCounts)
abbrev Cached (T : Type) := core.ops.function.FnMut T Unit (U128 × U128)

def senders (rows : List SenderCounts) (initial : Roce) : Result Roce :=
  rows.foldlM (fun a r => a.sender r.1 r.2.1 r.2.2) initial

def residentData (rows : List SenderCounts) : Nat :=
  (rows.map fun r => r.1.val - r.2.1.val).sum

def pacedData (rows : List SenderCounts) : Nat := (rows.map fun r => r.1.val).sum

def timerSlots (rows : List SenderCounts) : Nat :=
  (rows.map fun r => if r.2.2.val = 0 then 0 else r.2.1.val).sum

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
    out.resident.val = initial.resident.val + residentData rows ∧
    out.data.val = initial.data.val + pacedData rows ∧
    out.timers.val = initial.timers.val + timerSlots rows := by
  induction rows generalizing initial with
  | nil =>
    change ok initial = ok out at run
    rw [← ok.injEq.mp run]
    simp [residentData, pacedData, timerSlots]
  | cons e tail ih =>
    obtain ⟨n, pacing, timeout⟩ := e
    rw [senders, List.foldlM_cons] at run
    obtain ⟨mid, adjust, advance⟩ := bound run
    obtain ⟨residents, data, timers⟩ := ih advance
    simp only [Roce.sender, lift, bind_ok, bne_iff_ne] at adjust
    obtain ⟨pending, diff, adjust⟩ := bound adjust
    have left := UScalar.sub_equiv n pacing
    simp [diff] at left
    obtain ⟨resident, add, adjust⟩ := bound adjust
    obtain ⟨total, more, adjust⟩ := bound adjust
    have amount := plus_wide add
    have number := plus_wide more
    rw [core.convert.num.FromU128U64.from_val_eq] at amount number
    simp only [residents, data, timers, residentData, pacedData, timerSlots,
      List.map_cons, List.sum_cons]
    split at adjust
    case isFalse off =>
      rw [← ok.injEq.mp adjust, not_ne_iff.mp off]
      simp
      omega
    case isTrue on =>
      obtain ⟨slots, count, adjust⟩ := bound adjust
      have armed := plus_wide count
      rw [core.convert.num.FromU128U64.from_val_eq] at armed
      rw [← ok.injEq.mp adjust, ite_eq_right (show timeout.val ≠ 0 by
        simpa [UScalar.eq_equiv] using on)]
      dsimp only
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

/-- A cache hit must read the returned slot of the actual global wake
pass. With no transmissions the lazy pass need never be evaluated. -/
def CachedWakes {T H : Type} (load : Cached T) (cache : T) (target : Nat)
    (ops : History H) (cur : Option H) (nodes : Slice NodeDescriptor)
    (channels : Slice RemoteChannel) (work : Slice ControlWork) (initial : Slice (U128 × U128)) :
    Prop :=
  ∀ value after, load.call_mut cache () = ok (value, after) →
    ∃ out, wakes ops nodes channels work cur initial = ok out ∧ out.val[target]? = some value

/-- Exact host-side changes to the transmission and event budgets. The
count inputs are ordinary unfiltered RoCE senders and receiver totals.
No wake count, selected lane, race total or timer credit is an input. -/
theorem host_valid {R T H : Type} {next : Receivers R} {it : R}
    {load : Cached T} {cache : T} {ops : History H} {cur : Option H} {v : Commands}
    {nodes : Slice NodeDescriptor} {channels : Slice RemoteChannel} {work : Slice ControlWork}
    {node : NodeDescriptor} {target : Nat} {initial : Slice (U128 × U128)}
    {roce : Roce} {queued tx events remaining used : U128}
    {sending : List SenderCounts} {receiving : List ReceiverCounts}
    (commandsRead : ReadsCommands ops cur v)
    (valid : ∀ c ∈ channels.val, c.target.val < nodes.val.length)
    (aligned : work.val.length = channels.val.length)
    (atNode : nodes.val[target]? = some node) (isHost : node.kind = .Host)
    (zero : initial.val[target]? = some (0#u128, 0#u128))
    (lazyRead : CachedWakes load cache target ops cur nodes channels work initial)
    (sent : senders sending ⟨0#u128, 0#u128, 0#u128⟩ = ok roce)
    (enum : Enumerates next it receiving)
    (run : host next load roce it queued tx events cache = ok (remaining, used)) :
    let lanes := hostLanes v target 0 channels.val work.val
    let replies := residentReplies receiving
    let started := residentData sending + replies - queued.val
    let other := tx.val - pacedData sending - replies
    remaining.val = tx.val - started ∧ used.val = events.val +
      (if remaining.val = 0 then 0 else other + wakeups lanes - timerSlots sending) := by
  obtain ⟨resident, data, timers⟩ := sender_exact sent
  simp only [show (0#u128).val = 0 from rfl, Nat.zero_add] at resident data timers
  simp only [host, lift, bind_ok, bne_iff_ne, ne_eq, UScalar.eq_equiv] at run
  obtain ⟨replies, count, run⟩ := bound run
  have arrived := replies_exact enum count
  simp at arrived
  obtain ⟨part, left, run⟩ := bound run
  obtain ⟨other, subtract, run⟩ := bound run
  obtain ⟨prior, combine, run⟩ := bound run
  obtain ⟨still, reduce, run⟩ := bound run
  have rest := wide_difference reduce
  rw [saturating, plus_wide combine, resident, arrived] at rest
  dsimp only
  split at run
  case isFalse none =>
    simp only [ok.injEq, Prod.mk.injEq] at run
    rw [← run.1, ← run.2, rest]
    have stop : still.val = 0 := by simpa using none
    rw [← rest, stop]
    simp
  case isTrue busy =>
    obtain ⟨⟨⟨total, largest⟩, after⟩, get, run⟩ := bound run
    obtain ⟨out, scan, hit⟩ := lazyRead _ _ get
    obtain ⟨row, slot, _, _, fits, exactCount⟩ :=
      wakes_exact commandsRead valid aligned atNode isHost zero scan
    rw [hit, Option.some.injEq] at slot
    rw [← slot] at fits exactCount
    dsimp only at fits exactCount
    simp only [uncurry] at run
    obtain ⟨all, add, run⟩ := bound run
    obtain ⟨races, deduct, run⟩ := bound run
    obtain ⟨cost, plus, run⟩ := bound run
    simp only [ok.injEq, Prod.mk.injEq] at run
    change still.val ≠ 0 at busy
    rw [← run.1, ← run.2, ite_eq_right busy, plus_wide plus, saturating, timers,
      wide_difference deduct, plus_wide add, wide_difference subtract, wide_difference left,
      data, arrived, ← exactCount]
    exact ⟨rest, by omega⟩

end PfcControl.Validated
