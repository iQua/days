import Proof.Local.Handover
import Proof.Local.SwitchStart
import Proof.Dispatch.Target

/-! # Which SACK blocks a start moves

`HandedOver` says that a start moves the blocks of some packet to some LP. A worker takes the blocks that belong to the arrival
that it sends. So the two engines agree only if the serial engine moves the blocks of just this packet, to the target of this
arrival. `Handing` says so, about the events that the call scheduled. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)
open StoreProof (specOf storeView shippedStore)
open DispatchProof.SwitchArm (packets)
open DispatchProof.HostArm.SackTable (carries bitmap Pass)

variable {n : Node} {x y z : State} {parent : event.Event} {before mid c : alloc.vec.Vec event.Event}

/-- An event that the handler schedules carries the packet of its proposal to the target of the proposal. -/
theorem emitted {op : scalar.ChildEmission} {origin cursor last} {c c' : alloc.vec.Vec event.Event}
    (run : scalar.switch.ChildEmission.emit op origin cursor parent c = ok (.Ok (), last, c')) : ∃ e, c'.val = c.val ++ [e] ∧ e.payload = op.payload ∧ e.target = op.target ∧ e.kind = op.kind := by
  unfold scalar.switch.ChildEmission.emit at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  swap
  · simp at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨_, _⟩, push, run⟩ := bound run
  cases same run
  unfold scalar.TransitionState.insert_child at push
  obtain ⟨b, _, push⟩ := bound push
  cases b
  · obtain ⟨_, push, more⟩ := bound push
    cases same more
    unfold alloc.vec.Vec.push at push
    dsimp only at push
    split at push
    · cases same push; exact ⟨_, by simp; rfl, rfl, rfl, rfl⟩
    · simp at push
  · cases same push

/-- The table is in order, and it has the packet under its number. -/
def Stored (ps : Packets) (packet : Packet) : Prop := StoreProof.StoreInv StoreProof.payloadOf ps ∧ ∃ e, specOf storeView ps packet.id.val = some e ∧ e.descriptor.kind = packet.kind

theorem start_stores {ps ps' : Packets} {at' : event.NodeId} {p : event.PayloadId} {packet : Packet} (store : StoreProof.StoreInv StoreProof.payloadOf ps)
    (run : scalar.residency.start shippedStore ps at' p = ok (.Ok packet, ps')) : Stored ps' packet ∧ packet.id = p := by
  obtain ⟨inv, _, rfl, one⟩ := stepped (StoreProof.shipped_start _ store at' p) run
  obtain ⟨e, here, rfl, all⟩ := started one
  have id : e.descriptor.id = p := by
    unfold StoreProof.specOf at here
    obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp here
    exact UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ store _ r i)
  exact ⟨⟨inv, _, (all _).trans (if_pos (congrArg _ id)), rfl⟩, id⟩

/-- The packet with this number brings SACK blocks. -/
def Bears (x : State) (p : event.PayloadId) : Prop := ∃ e, packets x p.val = some e ∧ carries e.descriptor.kind = true

/-- An event other than an arrival is for the LP that schedules it. -/
def Homely (n : Node) (parent : event.Event) (e : event.Event) : Prop := e.kind ≠ .RemoteArrival → e.target = n.id ∨ e.target = parent.target

/-- The call scheduled more events, and none of them is the arrival of a packet with SACK blocks. -/
def Adds (n : Node) (parent : event.Event) (y : State) (before mid : alloc.vec.Vec event.Event) : Prop :=
  ∃ more, mid.val = before.val ++ more ∧ ∀ e ∈ more, Homely n parent e ∧ (e.kind = .RemoteArrival → ¬Bears y e.payload)

theorem Adds.refl : Adds n parent y c c := ⟨[], by simp, nofun⟩
theorem Adds.trans (one : Adds n parent y before mid) (two : Adds n parent y mid c) : Adds n parent y before c := by
  obtain ⟨a, one, none₁⟩ := one
  obtain ⟨b, two, none₂⟩ := two
  exact ⟨a ++ b, by rw [two, one, List.append_assoc], fun e mem => (List.mem_append.mp mem).elim (none₁ e) (none₂ e)⟩
theorem Adds.one {op : scalar.ChildEmission} {origin cursor last} (run : scalar.switch.ChildEmission.emit op origin cursor parent before = ok (.Ok (), last, c))
    (home : op.target = n.id ∨ op.target = parent.target) (free : op.kind = .RemoteArrival → ¬Bears y op.payload) : Adds n parent y before c := by
  obtain ⟨e, is, payload, target, kind⟩ := emitted run
  exact ⟨[e], is, fun _ mem => by cases List.mem_singleton.mp mem; exact ⟨fun _ => target ▸ home, fun k => by rw [payload]; exact free (kind ▸ k)⟩⟩

/-- The timers of a sender are no arrivals. -/
theorem timers_adds {token : event.PayloadId} {tick deadline : Option U64} {seq last : U64}
    (run : scalar.qp.timers n.id parent token tick deadline seq before = ok (.Ok (), last, c)) : Adds n parent y before c := by
  unfold scalar.qp.timers at run
  have over : ∀ {op : scalar.ChildEmission} {seq b w}, op.target = n.id → op.kind ≠ .RemoteArrival → (do
      let (r, cursor1, children1) ← scalar.switch.ChildEmission.emit op n.id seq parent b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), cursor1, children1)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame scalar.ExecutionError) residual
        ok (r1, cursor1, children1)) = ok (.Ok (), last, w) → Adds n parent y b w := fun home other run => by
    obtain ⟨⟨r, _, _⟩, one, run⟩ := bound run
    cases r with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok => dsimp only [uncurry] at run; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run; cases same run; exact .one one (.inl home) fun k => (other k).elim
  cases tick with
  | none =>
    cases deadline with
    | none => cases same run; exact .refl
    | some => exact over rfl (by nofun) run
  | some =>
    obtain ⟨⟨r, _, _⟩, one, run⟩ := bound run
    cases r with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok =>
    dsimp only [uncurry] at run; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    refine .trans (.one one (.inl rfl) nofun) ?_
    cases deadline with
    | none => cases same run; exact .refl
    | some => exact over rfl (by nofun) run

/-- The row of the packet of the arrival `e` leaves the table of `n`, and enters that of the LP `t` where the packet arrives. -/
structure Moves (n : Node) (e : event.Event) (z y : State) (row : image.SackReply) (z₁ : State) (t : Node) : Prop where
  listed : t ∈ y.image.nodes.val
  target : t.id = e.target
  found : scalar.TransitionState.node z₁ e.target = ok (.Ok t)
  take : ∀ x, packets y e.payload.val = some x →
    scalar.sack.TransitionState.take_sack z n e.payload (bitmap x.descriptor.kind) = ok (.Ok row, z₁)
  put : scalar.sack.TransitionState.put_sack z₁ t e.payload row = ok (.Ok (), y)

/-- **What a start at `n` did with SACK blocks**, where `c` are the events after it and `before` those before it. `z` is the serial state without
    the handover, and `y` the state with it. Either the call moved nothing, and no packet that it sent brings blocks. Or just one packet
    that it sent brings blocks, and these went from `n` to the LP where the packet arrives. -/
def Handing (n : Node) (parent : event.Event) (before c : alloc.vec.Vec event.Event) (z y : State) : Prop :=
  ∃ new, c.val = before.val ++ new ∧ (∀ e ∈ new, Homely n parent e) ∧ (y = z ∧ (∀ e ∈ new, e.kind = .RemoteArrival → ¬Bears y e.payload) ∨
    ∃ e ∈ new, e.kind = .RemoteArrival ∧ Bears y e.payload ∧ (∀ e' ∈ new, e'.kind = .RemoteArrival → Bears y e'.payload → e' = e) ∧
      ∃ row z₁ t, Moves n e z y row z₁ t)

theorem Handing.nothing (a : Adds n parent y before c) : Handing n parent before c y y := by
  obtain ⟨new, is, no⟩ := a
  exact ⟨new, is, fun e mem => (no e mem).1, .inl ⟨rfl, fun e mem => (no e mem).2⟩⟩

theorem Handing.after (a : Adds n parent y before mid) (H : Handing n parent mid c z y) : Handing n parent before c z y := by
  obtain ⟨more, is, no⟩ := a
  obtain ⟨new, is', homes, all⟩ := H
  refine ⟨more ++ new, by rw [is', is, List.append_assoc], fun e mem => (List.mem_append.mp mem).elim (fun h => (no e h).1) (homes e),
    all.imp (fun ⟨eq, all⟩ => ⟨eq, fun e mem => (List.mem_append.mp mem).elim (fun h => (no e h).2) (all e)⟩) ?_⟩
  rintro ⟨e, mem, kind, bears, sole, moves⟩
  exact ⟨e, List.mem_append_right _ mem, kind, bears, fun e' mem k b => (List.mem_append.mp mem).elim (fun h => ((no e' h).2 k b).elim) fun h => sole e' h k b, moves⟩

/-- The three steps of a handover in the serial engine. -/
theorem forwarded {next : event.NodeId} {packet : Packet} (whole : z.local_node = none)
    (run : scalar.sack.TransitionState.forward_sack z n (.Ok next) packet = ok (.Ok (), y)) :
    ∃ row z₁ t, scalar.sack.TransitionState.take_sack z n packet.id (bitmap packet.kind) = ok (.Ok row, z₁) ∧ scalar.TransitionState.node z₁ next = ok (.Ok t) ∧
      scalar.sack.TransitionState.put_sack z₁ t packet.id row = ok (.Ok (), y) := by
  unfold scalar.sack.TransitionState.forward_sack at run
  rw [whole] at run
  simp only [core.option.Option.is_none, Option.isNone_none, if_true] at run
  obtain ⟨bit, read, run⟩ := bound run
  have is : bit = bitmap packet.kind := by
    cases k : packet.kind <;> rw [k] at read <;> exact (same read).symm
  subst bit
  obtain ⟨⟨r, x₁⟩, take, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok row =>
  dsimp only [uncurry] at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨r, look, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok t =>
  simp only [bind_ok] at run
  obtain ⟨⟨r, x₂⟩, place, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  dsimp only [uncurry] at run
  simp only [bind_ok] at run
  cases same run
  exact ⟨row, x₁, t, take, look, place⟩

theorem Handing.handed (whole : z.local_node = .none) (H : Handing n parent before c z y) : HandedOver n z y := by
  obtain ⟨_, _, _, ⟨eq, _⟩ | ⟨e, _, _, ⟨x, here, has⟩, _, row, z₁, t, M⟩⟩ := H
  · exact eq ▸ .none n z
  refine ⟨.Ok e.target, { x.descriptor with id := e.payload }, ?_⟩
  have take := M.take x here
  simp only [Pass, has, ite_true]
  unfold scalar.sack.TransitionState.forward_sack
  rw [whole]
  cases k : x.descriptor.kind <;> rw [k] at has take <;> try cases has
  all_goals
    simp only [core.option.Option.is_none, Option.isNone_none, ite_true, bitmap, bind_ok, uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at take ⊢
    simp only [take, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch, M.found, M.put]

/-- **A packet leaves, and its blocks go with it.** `there`: the stored packet is the one that leaves. -/
theorem Handing.sent {payload : event.PayloadId} {d a seq last : U64} {target : core.result.Result event.NodeId scalar.ExecutionError} {packet : Packet}
    (emit : scalar.pfc.egress.Suffix.emit (.Service payload d a target) parent seq before = ok (.Ok (), last, c)) (whole : z.local_node = .none)
    (there : ∃ e, specOf storeView y.packets packet.id.val = some e ∧ e.descriptor.kind = packet.kind) (id : packet.id = payload) (pass : Pass z y n target packet) :
    Handing n parent before c z y := by
  obtain ⟨e, there, kind⟩ := there
  replace there : packets y payload.val = some e := id ▸ there
  unfold scalar.pfc.egress.Suffix.emit at emit
  obtain ⟨⟨r, _, mid⟩, first, emit⟩ := bound emit
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at emit
  | Ok =>
  dsimp only [uncurry] at emit
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at emit
  cases target with
  | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at emit
  | Ok next =>
  simp only [bind_ok] at emit
  refine .after (.one first (.inr rfl) nofun) ?_
  obtain ⟨f, is, named, at', is'⟩ := emitted emit
  dsimp only at named at' is'
  refine ⟨[f], is, fun _ mem no => by cases List.mem_singleton.mp mem; exact (no is').elim, ?_⟩
  unfold Pass at pass
  split at pass
  · rename_i yes
    right
    obtain ⟨row, z₁, t, take, look, put⟩ := forwarded whole pass
    have ⟨listed, eq⟩ := DispatchProof.node_lookup look
    have net : y.image = z₁.image := by
      have R : ∀ {x z : State} {m r i}, scalar.sack.TransitionState.put_sack x m i r = ok (.Ok (), z) → z.image = x.image := fun run => by
        unfold scalar.sack.TransitionState.put_sack at run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨⟨r, b⟩, live, run⟩ := bound run
        cases r with
        | Err e => cases same run
        | Ok t =>
        dsimp only [uncurry] at run
        obtain ⟨⟨o, t'⟩, remove, run⟩ := bound run
        cases o <;> cases same run; rw [(Rowed.live live _).rest]
      exact R put
    refine ⟨f, List.mem_singleton_self _, is', ⟨e, named ▸ there, kind ▸ yes⟩, fun _ mem _ _ => List.mem_singleton.mp mem, row, z₁, t,
      net ▸ by simpa using listed, at' ▸ eq, at' ▸ look, ?_, by rw [named, ← id]; exact put⟩
    intro x atX
    rw [named, there] at atX
    cases atX
    rw [named, ← id, kind]
    exact take
  · rename_i no
    left
    refine ⟨pass, fun _ mem _ ⟨e', here, yes⟩ => ?_⟩
    cases List.mem_singleton.mp mem
    rw [named, there] at here
    cases here
    exact no (kind ▸ yes)

/-- **The same in the form of Round**, for a call that starts with no events: about all events for another LP, and about the packets of `z`. `home`: the
    event of the call is for `n`. `away`: a packet with SACK blocks does not come back to its LP. -/
theorem Handing.passed (H : Handing n parent before c z y) (none : before.val = []) (whole : z.local_node = .none) (home : parent.target = n.id)
    (away : ∀ e ∈ c.val, e.kind = .RemoteArrival → Bears z e.payload → e.target ≠ n.id) :
    (y = z ∧ ∀ e ∈ c.val, e.target ≠ n.id → ∀ x, packets z e.payload.val = some x → carries x.descriptor.kind = false) ∨
    ∃ e ∈ c.val, ∃ t ∈ z.image.nodes.val, ∃ row z₁ x, e.target ≠ n.id ∧ t.id = e.target ∧ packets z e.payload.val = some x ∧ carries x.descriptor.kind = true ∧
      scalar.sack.TransitionState.take_sack z n e.payload (bitmap x.descriptor.kind) = ok (.Ok row, z₁) ∧ scalar.sack.TransitionState.put_sack z₁ t e.payload row = ok (.Ok (), y) ∧
      ∀ e' ∈ c.val, e'.target ≠ n.id → e' ≠ e → ∀ x, packets z e'.payload.val = some x → carries x.descriptor.kind = false := by
  have R := (H.handed whole).rowed
  have table : packets y = packets z := by rw [R.rest]
  obtain ⟨new, is, homes, all⟩ := H
  rw [none, List.nil_append] at is
  subst is
  have arrives : ∀ e ∈ c.val, e.target ≠ n.id → e.kind = .RemoteArrival := fun e mem far => by
    by_contra no
    exact far ((homes e mem no).elim id fun h => h.trans home)
  have bare : ∀ e : event.Event, ¬Bears y e.payload → ∀ x, packets z e.payload.val = some x → carries x.descriptor.kind = false := fun e no x here =>
    Bool.eq_false_iff.mpr fun yes => no ⟨x, table ▸ here, yes⟩
  rcases all with ⟨eq, all⟩ | ⟨e, mem, kind, ⟨x, here, yes⟩, sole, row, z₁, t, M⟩
  · exact .inl ⟨eq, fun e mem far => bare e (all e mem (arrives e mem far))⟩
  · refine .inr ⟨e, mem, t, by have := M.listed; rwa [R.rest] at this, row, z₁, x, away e mem kind ⟨x, table ▸ here, yes⟩, M.target, table ▸ here, yes, M.take x here, M.put, fun e' mem' far ne => bare e' fun b => ?_⟩
    exact ne (sole e' mem' (arrives e' mem' far) b)

/-- Both dispatchers bypass the host reply tables on the plain path. -/
def HostHanding (ports : Bool) (n : Node) (parent : event.Event) (before c : alloc.vec.Vec event.Event) (z y : State) : Prop :=
  if ports then Handing n parent before c z y else y = z

theorem HostHanding.handed {ports : Bool} (whole : z.local_node = none) (H : HostHanding ports n parent before c z y) :
    HandedOver n z y := by
  cases ports with
  | true => exact Handing.handed whole H
  | false => exact (show y = z from H).symm ▸ HandedOver.none n z

theorem HostHanding.after {ports : Bool} (a : Adds n parent y before mid) (H : HostHanding ports n parent mid c z y) :
    HostHanding ports n parent before c z y := by
  cases ports with
  | true => exact Handing.after a H
  | false => exact H

theorem HostHanding.nothing {ports : Bool} (a : Adds n parent y before c) : HostHanding ports n parent before c y y := by
  cases ports with
  | true => exact Handing.nothing a
  | false => rfl

end LocalProof
