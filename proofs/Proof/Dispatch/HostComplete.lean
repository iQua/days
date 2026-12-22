import Proof.Dispatch.SwitchArm
import Proof.Dispatch.HostChoice

/-! # The arm `host_tx_complete` at D1g's interface

The port wakes with the completed packet's payload, which names no choice:
`host_tx_ready` chooses again. `finishing` states when it wakes, for host ports
with PFC, credits or neither, with and without HPCC. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- **A host port after a completion.** It wakes if a packet may follow, and
    keeps everything else. The switch part is not used. -/
def finishing (HPCC : Bool) : Discipline (Role Kept) where
  token k := match k with
    | .host => fun kept parent queue seen =>
      if follows HPCC kept queue seen then some parent.payload.val else none
    | .switch => fun _ _ queue _ => queue.head?
  finish _ := fun kept _ _ => kept

variable {sentBits : SentBits} {x y : Rust}

/-- The wake of a host is the shared suffix with the completed payload. -/
theorem issued {token : scalar.pfc.host.Completion} {parent : event.Event}
    {departure : core.result.Result Unit scalar.ExecutionError} {cursor last : U64} {before out : Children}
    (run : scalar.pfc.host.Completion.issue token parent departure cursor before = ok (.Ok (), last, out)) :
    departure = .Ok () ∧ scalar.pfc.egress.Suffix.emit
      (.Wake (if token = true then some parent.payload else none)) parent cursor before =
        ok (.Ok (), last, out) := by
  unfold scalar.pfc.host.Completion.issue at run
  obtain ⟨cf, again, run⟩ := bound run
  cases departure with
  | Err e => cases same again; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  cases same again
  refine ⟨rfl, ?_⟩
  cases token with
  | false => simpa [scalar.pfc.egress.Suffix.emit] using run
  | true =>
    obtain ⟨⟨r, c, o⟩, send, run⟩ := bound run
    obtain ⟨cf, again, run⟩ := bound run
    cases r with
    | Err e =>
      cases same again
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      cases same again
      cases same run
      simpa [scalar.pfc.egress.Suffix.emit] using send

/-- **What one host completion does to the real state.** -/
theorem effect {HPCC SPRAY : Bool} {node : image.NodeDescriptor} {parent : event.Event} {before out : Children}
    (real : Real (hostStorage sentBits) x) (empty : before.val = [])
    (run : scalar.host.TransitionState.host_tx_complete HPCC SPRAY x node parent before = ok (.Ok (), y, out)) :
    ∃ (slot : Usize) (R N : Row Kept) (seq : U64) (e : StoreSpec.Entry image.PacketDescriptor),
      slot.val = node.state_slot.val ∧ N.rest = R.rest ∧
      (hostStorage sentBits).rows y .switch = (hostStorage sentBits).rows x .switch ∧
      Released (k := .host) (hostStorage sentBits) x y slot.val parent R N
        (if follows HPCC R.rest R.queue
            (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen)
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
  obtain ⟨_, got, step⟩ := bound step
  cases same ((gate_read _).symm.trans got)
  rw [← gate_unrecorded] at step
  obtain ⟨⟨r, left, held, count⟩, serve, step⟩ := bound step
  have both := same step
  injection both with res state
  subst res state
  have E := entered enter
  let R : Row Kept := row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot.val s
  obtain ⟨busy, rfl, named, holds, counted⟩ := completed (kept := R.rest) real.store rfl serve
  -- The departure.
  obtain ⟨⟨departure, x2⟩, record, run⟩ := bound run
  obtain ⟨⟨o, put⟩, reenter, run⟩ := bound run
  cases o with
  | none => obtain ⟨_, _, run⟩ := bound run; simp at run
  | some p =>
  obtain ⟨s2, i2⟩ := p
  obtain ⟨⟨r, last, sentOut⟩, send, run⟩ := bound run
  cases same run
  obtain ⟨rfl, wake⟩ := issued send
  unfold scalar.host.TransitionState.host_departure at record
  obtain ⟨⟨r, x3⟩, finish, record⟩ := bound record
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at record
  | Ok packet =>
  obtain ⟨cf, again, record⟩ := bound record
  cases same again
  obtain ⟨x4, ended, chosenKept, choices, rfl⟩ := finish_mode finish
  obtain ⟨e, stored, rfl, sending, ⟨ps, rfl⟩, inv, view⟩ :=
    finished (by exact real.whole) (by exact real.store) ended
  have wrote := departure_wrote record
  obtain ⟨a, b, d, m, rfl⟩ := departure record
  have E2 := entered reenter
  have old := E2.state
  have fits := (List.getElem?_eq_some_iff.mp E.state).1
  have fitsI := (List.getElem?_eq_some_iff.mp E.index).1
  simp only [E.stored, List.getElem?_set_self fits, Option.some.injEq] at old
  subst old
  have oldI := E2.index
  simp only [E.indexed, List.getElem?_set_self fitsI, Option.some.injEq] at oldI
  subst oldI
  obtain ⟨room, advanced, grown⟩ := emitted wake
  let may := follows HPCC R.rest (s.queue.contents.map (·.val)) (seenOf x s.queue.contents)
  have named : token = (!s.tx_ready_pending && may) := named
  have holds : held = (s.tx_ready_pending || may) := holds
  let s' : image.HostState := { s with
    in_service := none, tx_ready_pending := held, departed_packets := count, next_origin_seq := last }
  let next := if may then some parent.payload else none
  have wakes : (if token = true then some parent.payload else none).isSome = reserved R next := by
    rw [named]
    change _ = (!s.tx_ready_pending && next.isSome)
    simp only [next]; cases s.tx_ready_pending <;> cases may <;> rfl
  have seen : (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen) =
      seenOf x s.queue.contents := by
    change ((s.queue.contents.map (·.val)).map _) = _
    rw [List.map_map]; rfl
  have asks : (if follows HPCC R.rest R.queue
      (R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen)
      then some parent.payload else none) = next := by rw [seen]; rfl
  rw [wakes] at room advanced grown
  have finalStates : states (put (some (s', i))) = (states x.hosts).set slot.val s' := by
    rw [E2.stored, E.stored, List.set_set]
  have finalIndices : layout (put (some (s', i))) = layout x.hosts := by
    refine Prod.ext ?_ ((E2.formed _ _).trans (E.formed _ _))
    change indices _ = indices _
    rw [E2.indexed, E.indexed, List.set_set]
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp E.index
    rw [← same]; exact List.set_getElem_self inside
  refine ⟨slot, R, row sentBits (indices x.hosts) x.tcp_sent_segments x.image slot.val s', s.next_origin_seq, e,
    at', rfl, rfl, ?_⟩
  rw [asks]
  exact {
    old := row_at (sentBits := sentBits) E.state
    own := hosts_set finalStates finalIndices rfl rfl
    kinds := by intro k ne; cases k with
      | host => exact absurd rfl ne
      | switch => rfl
    busy := congrArg (Option.map UScalar.val) busy
    free := rfl, queue := rfl
    wake := by
      change held = (s.tx_ready_pending || next.isSome)
      rw [holds]; simp only [next]; cases may <;> rfl
    departed := counted, before := rfl, after := advanced, room := room
    sent := by
      rw [grown, empty]
      simp only [next]; cases token <;> cases may <;> rfl
    stored := stored, table := view, store := inv, whole := rfl, single := real.single, timers := rfl
    net := rfl, quiet := senders_kept (row_at (sentBits := sentBits) E.state)
      (hosts_set finalStates finalIndices rfl rfl) ⟨rfl, rfl⟩ rfl ⟨rfl, rfl, congrArg Prod.snd finalIndices⟩
    paths := (chosenKept inv).around rfl rfl rfl rfl rfl
    records := funext fun m => funext fun p => held_host E.state finalStates rfl fun _ _ => rfl
    wrote := wrote }

variable {image : SimulationImage (family (Role Kept))}

/-- **The arm `host_tx_complete`**, for every host port. The premises are the
    switch arm's, with the shipped host rows. -/
theorem finishing_arm {HPCC SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {fix : Fixed Facts (Option Hops) (Option spray.DecodedPath)}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image)
    (distinct : ∀ p, (course p).Nodup)
    (packet : ∀ {p t}, fix.identity p = some t → image.packetIdentity p = ⟨p, t.flow.val, t.size.val, t.kind⟩)
    (routes : Routes d .HostTxComplete (scalar.host.TransitionState.host_tx_complete HPCC SPRAY))
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostTxComplete
      (Completes image (ports (finishing HPCC))) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image
      (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image
      (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Completes image (ports (finishing HPCC))) fix.marks .HostTxComplete := by
  refine ⟨Completes.protocol ids oracle, ?_⟩
  intro x shown before n h a old children slot this sync wf live mem owner role call read ran
  subst this
  have here := sync.valid.2.2.2.2.2.2.2.2.2
  have call' : Call d image fix.marks (hostStorage sentBits).timers x shown before n .HostTxComplete a old children :=
    ⟨wf, sync.valid.1, live, mem, owner, role, ran⟩
  have told := run.marked here call'
  have stays := fun {seq rows req r} => run.next (seq := seq) (rows := rows) (req := req) (r := r) here call'
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨_, _, real, fine, _⟩ := sync.valid
  obtain ⟨at', R, N, seq, e, place, keeps, switches, E⟩ := effect real empty ran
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
  refine E.shown (disc := ports (finishing HPCC)) owned ids oracle distinct buf held rest' sync wf live
    mem owner rfl kindA input ?_ keeps ?_ ?_ trivial trivial trivial (run.still here) told
    (packet (run.known here _ _ (by change (packets x _).map _ = _; rw [E.stored]; rfl))) stays
  · change _ = if _ then _ else _
    split <;> rfl
  · intro r inside
    rw [switches] at inside
    exact fine r inside
  · change N.rest.payloads ≥ R.rest.payloads
    rw [keeps]

end DispatchProof.HostArm
