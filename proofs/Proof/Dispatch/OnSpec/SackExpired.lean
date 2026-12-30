import Proof.Sack.Witness
import Proof.Tcp.Timeout
import Proof.PacketStore.Basic

/-! A TCP expiry belongs to SACK only when the matching flow has a
scoreboard. The generator order decides ties even on a non-unique input. -/

namespace DispatchProof.OnSpec.Sack

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event

def expiryMatch (e : Event) (rows : List (FlowId × sack.SackSender))
    (g : FlowGeneratorState) : Bool :=
  TcpProof.Host.fires e g && rows.any fun row => row.1 == g.flow

def firstExpiry (e : Event) (rows : List (FlowId × sack.SackSender))
    (gs : List FlowGeneratorState) : Option FlowId :=
  (gs.find? (expiryMatch e rows)).map (·.flow)

def expiryOf (host : HostState) (e : Event) : Option FlowId :=
  match host.tcp_receivers with
  | .Plain _ => none
  | .WithSack table => firstExpiry e table.senders.entries host.generators.val

section
open SackProof.Witness

/-- The flow-2 expiry names attempt 386. A different deadline, a different
payload, or the absence of its scoreboard must skip the row. -/
theorem expired_witness (g : FlowGeneratorState) :
    let e : Event :=
      ⟨⟨1000234880#u64, 0#u16, 2#u64, 0#u64⟩, 2#u64, .RetransmissionTimeout, 386#u64⟩
    let gs := [{ g with flow := 2#u64, kind := .Tcp captured.live.gen }]
    let rows := [(2#u64, captured.live.board)]
    firstExpiry e rows gs = some 2#u64 ∧
    firstExpiry e [] gs = none ∧
    firstExpiry { e with payload := 385#u64 } rows gs = none ∧
    firstExpiry { e with key.time_ns := 1000234881#u64 } rows gs = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end

/-- The timer key is the attempt and its deadline. Matching only the
payload would also select a superseded event. -/
theorem expiryMatch_iff (e : Event) (rows : List (FlowId × sack.SackSender))
    (g : FlowGeneratorState) :
    expiryMatch e rows g = true ↔
      (∃ s t, g.kind = .Tcp s ∧ s.active_timer = some t ∧ t.attempt = e.payload ∧
        t.deadline_ns = e.key.time_ns) ∧ ∃ b, (g.flow, b) ∈ rows := by
  have member : (rows.any fun row => row.1 == g.flow) = true ↔ ∃ b, (g.flow, b) ∈ rows := by
    simp [List.any_eq_true, Prod.exists]
  simp only [expiryMatch, Bool.and_eq_true, member]
  cases k : g.kind <;> simp [TcpProof.Host.fires, k]
  rename_i s
  cases h : s.active_timer <;> simp [Option.any, TcpProof.Host.match_eq]

private theorem hasBoard (table : SackHost) (id : FlowId) :
    ∃ found, alloc.collections.btree.map.BTreeMap.get
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone (core.borrow.Borrow.Blanket FlowId)
      FlowId.Insts.CoreCmpOrd FlowId.Insts.CoreCmpOrd table.senders id = ok found ∧
      found.isSome = table.senders.entries.any (fun row => row.1 == id) := by
  suffices ∀ rows : List (FlowId × sack.SackSender),
      ∃ found, Entries.find ok FlowId.Insts.CoreCmpOrd.cmp id rows = ok found ∧
        found.isSome = rows.any (fun row => row.1 == id) from this _
  intro rows
  induction rows with
  | nil => exact ⟨none, rfl, rfl⟩
  | cons item tail ih =>
    obtain ⟨k, v⟩ := item
    obtain ⟨found, lookup, some_iff⟩ := ih
    by_cases h : k = id
    · subst k
      exact ⟨some v, by simp [Entries.find, FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp],
        by simp⟩
    · refine ⟨found, ?_, by simp [some_iff, h]⟩
      have ne : core.cmp.impls.OrdU64.cmp id k ≠ .eq := by
        simpa [core.cmp.impls.OrdU64.cmp, UScalar.eq_equiv] using Ne.symm h
      simp only [Entries.find, bind_ok, FlowId.Insts.CoreCmpOrd.cmp]
      cases cmp : core.cmp.impls.OrdU64.cmp id k <;> exact lookup

private theorem timerTest (t : image.TcpGenerator) (e : Event) :
    core.option.Option.is_some_and
      scalar.sack.expired.closure.Insts.CoreOpsFunctionFnOnceTupleTcpTimerStateBool
      t.active_timer (e.key.time_ns, e.payload) =
    ok (t.active_timer.any fun c =>
      TcpHost.matchesExpiry e.payload.val e.key.time_ns.val (TcpProof.Host.clock c)) := by
  cases ht : t.active_timer with
  | none => rfl
  | some a =>
    by_cases ha : a.attempt = e.payload <;>
      simp [core.option.Option.is_some_and, Option.any, TcpHost.matchesExpiry, TcpProof.Host.clock,
        scalar.sack.expired.closure.Insts.CoreOpsFunctionFnOnceTupleTcpTimerStateBool.call_once,
        event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, ha, ← UScalar.eq_equiv]
    apply Bool.eq_iff_iff.mpr
    simp [UScalar.eq_equiv]

private theorem scanExpiry (gs : alloc.vec.Vec FlowGeneratorState) (e : Event)
    (table : SackHost) (i : Usize) :
    scalar.sack.expired_loop gs e table i =
      ok (firstExpiry e table.senders.entries (gs.val.drop i.val)) := by
  rw [scalar.sack.expired_loop]
  simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq, UScalar.lt_equiv]
  split
  case isFalse =>
    rename_i done
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt done)]
    rfl
  case isTrue =>
    rename_i lt
    obtain ⟨j, add, step⟩ := StoreProof.succ_usize i (by scalar_tac)
    have tail := scanExpiry gs e table j
    rw [step] at tail
    rw [List.drop_eq_getElem_cons lt, StoreProof.vindex gs i lt, bind_ok]
    generalize gs.val[i.val] = g
    cases k : g.kind <;>
      simp only [firstExpiry, List.find?_cons, expiryMatch, TcpProof.Host.fires, k,
        Bool.false_and, add, bind_ok]
    all_goals try exact tail
    rename_i t
    obtain ⟨o, lookup, found⟩ := hasBoard table g.flow
    simp only [timerTest, bind_ok, lookup, core.option.Option.is_some, found]
    cases hit : t.active_timer.any (fun c =>
      TcpHost.matchesExpiry e.payload.val e.key.time_ns.val (TcpProof.Host.clock c)) <;>
      cases present : table.senders.entries.any (fun row => row.1 == g.flow) <;>
      simp [tail, firstExpiry]
termination_by gs.val.length - i.val
decreasing_by omega

/-- Successful lookup needs no validity or uniqueness hypotheses. -/
theorem expired_spec {host : HostState} {e : Event} {result : Option FlowId}
    (run : scalar.sack.expired host e = ok result) :
    result = expiryOf host e := by
  cases mode : host.tcp_receivers <;>
    simp only [scalar.sack.expired, mode, TcpReceivers.sack, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      scanExpiry, ok.injEq] at run <;>
    simpa only [expiryOf, mode, show (0#usize).val = 0 from rfl, List.drop_zero] using run.symm

/-- The search always gives an answer. -/
theorem expired_total (host : HostState) (e : Event) : scalar.sack.expired host e = ok (expiryOf host e) := by
  cases mode : host.tcp_receivers <;>
    simp only [scalar.sack.expired, mode, TcpReceivers.sack, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      scanExpiry, expiryOf, show (0#usize).val = 0 from rfl, List.drop_zero]

end DispatchProof.OnSpec.Sack
