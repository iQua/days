import Proof.Dispatch.HostPort
import Proof.Dispatch.SwitchArm
import Proof.Dispatch.HostAsk
import Proof.Dispatch.Facts

/-! # The arm `host_tx_complete` at D1g's interface

After a packet the host asks its card (`Proof.Card.Spec`). The port wakes with the completed packet's payload, which
names no choice: `host_tx_ready` chooses again. `finishing` states when it wakes, for host ports with PFC, credits or
neither. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- **A host port after a completion.** It wakes if the card takes somebody, and
    keeps everything else. The switch part is not used. -/
def finishing : Discipline (Role Kept) where
  token k := match k with
    | .host => fun kept parent _ seen =>
      if (takes kept.net kept.state seen).isSome then some parent.payload.val else none
    | .switch => fun _ _ queue _ => queue.head?
  finish _ := fun kept _ _ => kept

variable {sentBits : SentBits} {x y : Rust}

/-- The completed packet is the one in service. -/
private theorem in_service {busy : Option event.PayloadId} {id : event.PayloadId}
    (run : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      event.PayloadId.Insts.CoreCmpPartialEqPayloadId) busy (some id) = ok false) : busy = some id := by
  cases busy with
  | none => simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq] at run
  | some a =>
    simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, event.PayloadId.Insts.CoreCmpPartialEqPayloadId,
      event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] using run

/-- **What one host completion does to the real state.** -/
theorem effect {SPRAY : Bool} {node : image.NodeDescriptor} {parent : event.Event} {before out : Children}
    (real : Real (hostStorage sentBits) x) (empty : before.val = []) (owner : node.id = parent.target)
    (seats : ∀ {slot : Nat} {s : image.HostState}, (states x.hosts)[slot]? = some s →
      ∀ link, s.pfc = some link → Orderly link s.generators.val.length)
    (run : scalar.host.TransitionState.host_tx_complete SPRAY x node parent before = ok (.Ok (), y, out)) :
    ∃ (slot : Usize) (R N : Row Kept) (seq : U64) (e : StoreSpec.Entry image.PacketDescriptor),
      slot.val = node.state_slot.val ∧ N.rest = R.rest ∧
      (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch ∧
      Released (k := .host) (hostStorage sentBits) x y slot.val parent R N
        (if (takes R.rest.net R.rest.state (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen)).isSome
          then some parent.payload else none) e seq out := by
  unfold scalar.host.TransitionState.host_tx_complete at run
  obtain ⟨r, place, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok slot =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  have at' : slot.val = node.state_slot.val := by
    simp only [scalar.TransitionState.local_state_slot, real.whole, scalar.state_slot, lift, bind_ok] at place
    have eq := core.result.Result.Ok.inj (same place)
    subst eq; simp
  obtain ⟨⟨r, x1⟩, step, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok token =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  -- The port's own step.
  unfold scalar.host.TransitionState.host_completion at step
  obtain ⟨⟨o, back⟩, enter, step⟩ := bound step
  cases o with
  | none => obtain ⟨_, _, step⟩ := bound step; simp at step
  | some p =>
  obtain ⟨s, i⟩ := p
  dsimp only at step
  obtain ⟨other, test, step⟩ := bound step
  cases other with
  | true => cases same step
  | false =>
  have busy := in_service test
  simp only [Bool.false_eq_true, ite_false] at step
  simp only [lift, bind_ok] at step
  have add := U64.checked_add_bv_spec s.departed_packets 1#u64
  cases sum : U64.checked_add s.departed_packets 1#u64 with
  | none => simp [sum, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
  | some count =>
  rw [sum] at add
  have counted : count.val = s.departed_packets.val + 1 := by simpa using add.2.1
  simp only [sum, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
  obtain ⟨⟨r, after⟩, ask, step⟩ := bound step
  dsimp only [uncurry] at step
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
  | Ok o =>
  simp only [bind_ok] at step
  have both := same step
  injection both with res state
  subst state
  obtain rfl := core.result.Result.Ok.inj res
  have E := entered enter
  let R : Row Kept := row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot.val s
  obtain ⟨given, named, _⟩ := ask_spec (s := { s with in_service := none, departed_packets := count }) real.store
    (by funext id; rfl) (fun f k => rfl) (fun link is => seats E.state link is) ask
  let may := (takes x.image s (seenOf x s.queue.contents)).isSome
  have due : tokenDue x.image { s with in_service := none, departed_packets := count } (seenOf x s.queue.contents) =
      (!s.tx_ready_pending && may) := by
    rw [asks_takes, takes_erase]; rfl
  rw [show ({ s with in_service := none, departed_packets := count } : image.HostState).queue = s.queue from rfl, due] at given named
  have flag : (s.tx_ready_pending || (!s.tx_ready_pending && may)) = (s.tx_ready_pending || may) := by
    cases s.tx_ready_pending <;> rfl
  have given : after = { s with in_service := none, departed_packets := count,
                                tx_ready_pending := s.tx_ready_pending || (!s.tx_ready_pending && may) } := given
  rw [flag] at given
  subst given
  let wake : Option event.PayloadId := if o.isSome then some parent.payload else none
  -- The departure.
  obtain ⟨⟨departure, x2⟩, record, run⟩ := bound run
  unfold scalar.host.TransitionState.host_departure at record
  cases departure with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  obtain ⟨⟨r, x3⟩, finish, record⟩ := bound record
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at record
  | Ok packet =>
  obtain ⟨cf, again, record⟩ := bound record
  cases same again
  obtain ⟨x4, ended, chosenKept, choices, rfl⟩ := finish_mode finish
  have raw := finish_transmission_raw (by exact real.whole) (by exact real.store) ended
  obtain ⟨e, stored, rfl, sending, ⟨ps, rfl⟩, inv, view⟩ :=
    finished (by exact real.whole) (by exact real.store) ended
  have wrote := departure_wrote record
  obtain ⟨a, b, d, m, rfl⟩ := departure record
  -- The token, if the card takes somebody.
  let after : image.HostState := { s with in_service := none, departed_packets := count, tx_ready_pending := s.tx_ready_pending || may }
  have fits := (List.getElem?_eq_some_iff.mp E.state).1
  have fitsI := (List.getElem?_eq_some_iff.mp E.index).1
  obtain ⟨last, hs, send, finalStates, finalIndices, rfl⟩ : ∃ last hs,
      scalar.pfc.egress.Suffix.emit (.Wake wake) parent s.next_origin_seq before = ok (.Ok (), last, out) ∧
      states hs = (states x.hosts).set slot.val { after with next_origin_seq := last } ∧ layout hs = layout x.hosts ∧
      y = { x with packets := ps, spray := choices, summary := a, observed_packets := b, departures := d, mechanism_transitions := m, hosts := hs } := by
    dsimp only [uncurry] at run
    cases token : o.isSome with
    | false =>
      simp only [core.option.Option.is_some, token, Bool.false_eq_true, ite_false] at run
      cases same run
      exact ⟨s.next_origin_seq, _, by simp [wake, token, scalar.pfc.egress.Suffix.emit], E.stored _ _, E.kept _, rfl⟩
    | true =>
      simp only [core.option.Option.is_some, token, ite_true] at run
      obtain ⟨⟨o2, put⟩, reenter, run⟩ := bound run
      cases o2 with
      | none => obtain ⟨_, _, run⟩ := bound run; simp at run
      | some p =>
      obtain ⟨s2, i2⟩ := p
      dsimp only [uncurry] at run
      rw [ready_emit owner] at run
      obtain ⟨⟨r, last, sentOut⟩, send, run⟩ := bound run
      cases same run
      have E2 := entered reenter
      have old := E2.state
      simp only [E.stored, List.getElem?_set_self fits, Option.some.injEq] at old
      subst old
      have oldI := E2.index
      simp only [E.indexed, List.getElem?_set_self fitsI, Option.some.injEq] at oldI
      subst oldI
      refine ⟨last, _, by simpa [wake, token] using send, by rw [E2.stored, E.stored, List.set_set], ?_, rfl⟩
      refine Prod.ext ?_ ((E2.formed _ _).trans (E.formed _ _))
      change indices _ = indices _
      rw [E2.indexed, E.indexed, List.set_set]
      obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp E.index
      rw [← same]; exact List.set_getElem_self inside
  obtain ⟨room, advanced, grown⟩ := emitted send
  let next := if may then some parent.payload else none
  have wakes : wake.isSome = reserved R next parent.payload.val := by
    change _ = (!s.tx_ready_pending && next.isSome)
    simp only [wake, named, next]; cases s.tx_ready_pending <;> cases may <;> rfl
  have seen : (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen) =
      seenOf x s.queue.contents := by
    change ((s.queue.contents.map (·.val)).map _) = _
    rw [List.map_map]; rfl
  have wants : (if (takes R.rest.net R.rest.state (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen)).isSome
      then some parent.payload else none) = next := by
    rw [seen]; change (if (takes x.image (erase s) _).isSome then _ else _) = _; rw [takes_erase]
  rw [wakes] at room advanced grown
  refine ⟨slot, R, row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot.val { after with next_origin_seq := last }, s.next_origin_seq, e,
    at', rfl, rfl, ?_⟩
  rw [wants]
  exact {
    old := row_at (sentBits := sentBits) E.state
    own := hosts_set finalStates finalIndices rfl rfl
    kinds := by intro k ne; cases k with
      | host => exact absurd rfl ne
      | switch => rfl
    host := fun _ => rfl
    release := by
      refine ⟨0, _, rfl, congrArg (Option.map UScalar.val) busy, ?_⟩
      have is : next.isSome = may := by cases h : may <;> simp [next, h]
      rw [is]
      rfl
    departed := counted, before := rfl, after := advanced, room := room
    sent := by
      rw [grown, empty]
      simp only [wake, named, next]; cases s.tx_ready_pending <;> cases may <;> rfl
    raw := raw, stored := stored, table := view, store := inv, whole := rfl, single := real.single, timers := rfl
    net := rfl, quiet := senders_kept (row_at (sentBits := sentBits) E.state)
      (hosts_set finalStates finalIndices rfl rfl) ⟨rfl, rfl⟩ rfl ⟨rfl, rfl, congrArg Prod.snd finalIndices⟩
    paths := (chosenKept inv).around rfl rfl rfl rfl rfl
    records := funext fun m => funext fun p => held_host E.state finalStates rfl (fun _ _ => rfl) (fun _ _ => rfl)
    wrote := wrote }

variable {image : SimulationImage (family (Role Kept))}

/-- **The arm `host_tx_complete`**, for every host port. The premises are the
    switch arm's, with the shipped host rows. -/
theorem finishing_arm {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts SideRecords (Option spray.DecodedPath)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (_packet : ∀ {p t}, fix.identity p = some t → image.packetIdentity p = ⟨p, t.flow.val, t.size.val, t.kind⟩)
    (routes : Routes d .HostTxComplete (scalar.host.TransitionState.host_tx_complete SPRAY))
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostTxComplete
      (Completes image (ports finishing)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image
      (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image
      (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Completes image (ports finishing)) fix.marks .HostTxComplete := by
  refine ⟨Completes.protocol ids oracle, ?_⟩
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  have here := sync.valid.2.2.2.2.2.2.2.2.2
  have call' : Call d image fix.marks (hostStorage sentBits).timers x shown before n .HostTxComplete a old children :=
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have cut := run.cuts here call'
  have told := run.marked here call'
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here call'
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨_, _, real, fine, _⟩ := sync.valid
  obtain ⟨at', R, N, seq, e, place, keeps, switches, E⟩ := effect real empty (UScalar.eq_of_val_eq owner) (run.still here).orderly ran
  have shape : handler .HostTxComplete = (.host, .txComplete) := rfl
  rw [shape] at role
  have kindN : (descriptor n).kind = .host := (Prod.mk.inj role).1.symm
  have kindA : a.kind = .TxComplete := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have slotted : slot.val = n.state_slot.val := by
    simp only [scalar.state_slot, lift, bind_ok] at call
    have eq := core.result.Result.Ok.inj (same call)
    subst eq; simp
  have there : (descriptor n).stateSlot = n.state_slot.val := rfl
  generalize descriptor n = m at *
  obtain ⟨id, k, slot'⟩ := m
  simp only at kindN there owner
  subst kindN there
  rw [slotted] at read
  rw [place] at E
  have input := input read E.old
  have one : R.layout = none := host_layout E.old
  have single := (ports finishing).at_one .host
    (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R).privateState a R.queue (by exact one)
  refine E.shown (disc := ports finishing) owned ids oracle distinct buf held rest' sync wf live
    mem owner rfl kindA input ?_ (keeps.trans single.2.symm) ?_ ?_ trivial trivial trivial (run.still here) told
    cut ?_ stays
  · refine Eq.trans ?_ single.1.symm
    change _ = if (takes R.rest.net R.rest.state
      (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen)).isSome then some a.payload.val else none
    split <;> rfl
  · intro r inside
    rw [switches] at inside
    exact fine r inside
  · change N.rest.payloads ≥ R.rest.payloads
    rw [keeps]
  · intro _
    exact .inr ⟨rfl, by split <;> rfl⟩

end DispatchProof.HostArm
