import Proof.Round.Swifts
import Proof.Round.Undue
import Proof.Local.RowsDispatch

/-! # Each handler does the same at the worker in a run with HPCC

Within a round the workers have the serial state without the SACK rows and telemetry records in messages (`During`). `dispatch_rows` first compares the
serial call with one without those rows. `call_hpcc` compares this call with that of the worker. Here its premises come from the serial run, and the records that the call sends are those of its messages. `Shipped.agree`: the calls do the same in each
run of an accepted image, with and without HPCC and Swift. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets saved Compatible trimOf tuningOf)
open DispatchProof.Start hiding State Packet packets
open Model

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows} {n : Node}
  {g k l l' : State} {x y z a : State} {pin : Node → Nat → Prop} {horizon : Nat}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The nodes and the sprayer -/

/-- The nodes of the image have their own ids and their own places. -/
theorem Shipped.apart (E : Shipped r t SWIFT) (sync : Synced r.image r.shape a before) : ∀ n ∈ a.image.nodes.val, ∀ k ∈ a.image.nodes.val, k ≠ n → Apart n k := by
  intro n member k member' other
  have one := E.declared sync member
  have two := E.declared sync member'
  have distinct : descriptor k ≠ descriptor n := fun eq => other (descriptor_injective eq)
  refine ⟨fun eq => distinct (List.inj_on_of_nodup_map E.machine.ids two one (congrArg UScalar.val eq.symm)), fun kind' eq => distinct ?_⟩
  refine HostArm.sole E.machine.owned two one ⟨congrArg role kind'.symm, ?_⟩
  have home' : ∀ n : Node, (home n).val = n.state_slot.val := fun n => StoreProof.cast_u32 n.state_slot
  rw [home', home'] at eq
  exact eq.symm

theorem Shipped.unsprayed (E : Shipped r t SWIFT) (sync : Synced r.image r.shape a before) (off : r.SPRAY = false) : a.spray = none := by
  refine Option.not_isSome_iff_eq_none.mp fun on => ?_
  rw [(still_of sync).sprays] at on
  have := E.machine.mode on
  rw [off] at this; cases this

theorem Shipped.unplanned (E : Shipped r t SWIFT) (sync : Synced r.image r.shape a before) (off : r.SPRAY = false) : a.image.spray = none := by
  have still := still_of sync
  have none' := still.sprays
  rw [E.unsprayed sync off, ← still.image] at none'
  exact Option.not_isSome_iff_eq_none.mp (by rw [← none']; exact Bool.false_ne_true)

/-! ## The ports without the records on their way -/

variable {V : Way}

/-- A port with fewer records still has the same kind of control. -/
theorem _root_.LocalProof.Ahead.port (X : Ahead V g k) {j : Nat} {s : image.SwitchState} {u : image.SwitchQueueState}
    (at' : k.switch_states.val[j]? = some s) (inside : u ∈ s.queues.val) :
    ∃ s₀ u₀ F, g.switch_states.val[j]? = some s₀ ∧ u₀ ∈ s₀.queues.val ∧ u = thinQueue F u₀ := by
  obtain ⟨s₀, there⟩ : ∃ s₀, g.switch_states.val[j]? = some s₀ :=
    ⟨_, List.getElem?_eq_getElem (X.switches.size ▸ (List.getElem?_eq_some_iff.mp at').1)⟩
  obtain ⟨v, rfl, Q⟩ := X.switches.rows _ _ _ there at'
  obtain ⟨q, here⟩ := List.mem_iff_getElem?.mp inside
  change v.val[q]? = some u at here
  rw [Q.rows, List.getElem?_mapIdx] at here
  obtain ⟨u₀, mem, rfl⟩ := Option.map_eq_some_iff.mp here
  exact ⟨s₀, u₀, V.port j q, there, List.mem_of_getElem? mem, rfl⟩

theorem thin_compatible {c : Option image.SwitchLinkControl} (F : Moving) (ok' : Compatible c) : Compatible (thinControl F c) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | p) <;> try trivial
  exact fun trim => ⟨(ok' trim).1, by simp [(ok' trim).2]⟩

theorem thin_trims (F : Moving) (c : Option image.SwitchLinkControl) : trimOf (thinControl F c) = trimOf c := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

/-- Neither the SACK rows nor the telemetry in messages change which controls can act at a worker. -/
theorem Shipped.hpcc_ports (E : Shipped r t false) (T : Taken r false s before b f) (member : n ∈ s.before.image.nodes.val)
    (R : Rowed s.before g) (X : Ahead V g k) (P : Part n k l) :
    (n.kind = .Switch → Sole l) ∧ (r.TRIM = false → Untuned l) := by
  have port : ∀ a, l.switch_states.val[0]? = some a → ∀ u ∈ a.queues.val, (n.kind = .Switch → Compatible u.pfc) ∧ (r.TRIM = false → Plainly u) := by
    intro a here u inside
    obtain ⟨a₁, u₁, F, here₁, mem, rfl⟩ := X.port (P.switches a here) inside
    obtain ⟨q, at'⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨a₀, u₀, there, at₀, mark, linked⟩ := R.port here₁ at'
    have atPort := List.mem_of_getElem? at₀
    constructor
    · exact fun sw => thin_compatible F (relinked_compatible linked (compatible_at T.sync (E.declared T.sync member) sw there u₀ atPort))
    · intro off
      obtain ⟨ws, listed, own⟩ := wired_at T.sync there atPort
      obtain ⟨departs, trims⟩ := E.shared.switchReady.tuned.plain off ws listed _ own
      simp only [tuningOf, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at departs trims
      exact ⟨mark ▸ departs, (thin_trims F _).trans ((relinked_trims linked).trans (by simp only [trims]))⟩
  exact ⟨fun sw a here u inside => (port a here u inside).1 sw,
    fun off => ⟨by rw [P.mine]; nofun, fun a here u inside => (port a here u inside).2 off⟩⟩

theorem Lacks.ahead (L : Lacks n g) (X : Ahead V g k) : Lacks n k := by
  refine ⟨L.1, fun s here u inside p is => ?_⟩
  obtain ⟨s₀, u₀, F, there, mem, rfl⟩ := X.port here inside
  have no := L.2 s₀ there u₀ mem
  change thinControl F u₀.pfc = some (.Sack p) at is
  rcases h : u₀.pfc with _ | (_ | _ | _ | _ | _ | _ | q) <;> rw [h] at is <;> first | exact no _ h | cases is

theorem _root_.LocalProof.Ahead.credited (X : Ahead V g k) (C : Credited true n k) : Credited true n g := by
  obtain ⟨i, s, u, c, slot, here, inside, credit⟩ := C
  obtain ⟨s₀, u₀, F, there, mem, rfl⟩ := X.port here inside
  refine ⟨i, s₀, u₀, c, ?_, there, mem, ?_⟩
  · rw [X.rest] at slot; exact slot
  · change image.SwitchLinkControl.credit_in true (thinControl F u₀.pfc) = _ at credit
    rcases h : u₀.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rw [h] at credit <;> exact credit

/-! ## The premises of a call -/

/-- **A timeout of an HPCC pair finds the sender at its host**, if it returns without an error. -/
theorem hpcc_timeout_sends {parent : Raw} {children c : alloc.vec.Vec event.Event} {e : StoreSpec.Entry image.PacketDescriptor} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (here : packets x parent.payload.val = some e) (run : scalar.host.timeout.TransitionState.host_hpcc_timeout x n parent children = ok (.Ok (), y, c)) : Sends x n e.descriptor.flow := by
  unfold scalar.host.timeout.TransitionState.host_hpcc_timeout at run
  obtain ⟨⟨done, _, _, _⟩, expire, run⟩ := Completion.bound run
  cases done with
  | Err => simp at run
  | Ok _ =>
  clear run
  unfold scalar.host.timeout.TransitionState.hpcc_expire at expire
  obtain ⟨d, read, expire⟩ := Completion.bound expire
  cases d with
  | Err => simp at expire
  | Ok d =>
  obtain ⟨e', at', rfl⟩ := HostArm.packet_read inv read
  cases here.symm.trans at'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at expire
  obtain ⟨class', _, expire⟩ := Completion.bound expire
  cases class' with
  | Err => simp at expire
  | Ok _ =>
  simp only [bind_ok] at expire
  obtain ⟨⟨found, back⟩, lend, expire⟩ := Completion.bound expire
  rcases found with (_ | ⟨p, v⟩) | _
  · cases same expire
  · exact ⟨p, v, back, lend⟩
  · cases same expire

/-- A timeout that finds the timer packet of a RoCE or HPCC pair finds the sender at its host. -/
theorem paced_sends {S : Bool} {parent : Raw} {children c : alloc.vec.Vec event.Event} {e : StoreSpec.Entry image.PacketDescriptor} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (alone : x.has_selective_roce = false) (here : packets x parent.payload.val = some e) (token : e.descriptor.kind = .RocePacingTimer ∨ e.descriptor.kind = .HpccPacingTimer)
    (run : scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout true S x n parent children = ok (.Ok (), y, c)) : Sends x n e.descriptor.flow := by
  unfold scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout at run
  rw [alone] at run
  simp only [Bool.false_eq_true, ite_false] at run
  rw [timeout_hpcc] at run
  obtain ⟨o, got, run⟩ := Completion.bound run
  cases same ((StoreProof.store_get _ _ StoreProof.payloadOf StoreProof.reads _ inv _).symm.trans got)
  have there := here
  simp only [packets, StoreProof.specOf, StoreProof.storeView_eq] at there
  obtain ⟨a, at', eq⟩ := Option.map_eq_some_iff.mp there
  have eq : a.descriptor = e.descriptor := by rw [← eq]; rfl
  rw [at'] at run
  simp only [Option.any_some, eq] at run
  rcases token with token | token <;> simp only [token, paces, LocalProof.token, Bool.false_eq_true, ite_false, ite_true] at run
  · exact expire_sends inv here run
  · exact hpcc_timeout_sends inv here run

/-- The packet of a pacing timer is a token, of RoCE or of HPCC, or the timer brings it. -/
theorem Shipped.timed_hpcc (E : Shipped r t false) (T : Taken r false s before b f) (kind' : s.parent.kind = .PacingTimer) (q : Nat) :
    (q = s.parent.payload.val ∧ ∃ x, packets s.before q = some x ∧ held x.descriptor.kind = false) ↔
      Brings (Left r) (project r.c.marks s.parent) ∧ q = (project r.c.marks s.parent).payload := by
  have during := during_of T.sync
  have due : project r.c.marks s.parent ∈ before.pending := T.least.1
  have timer : (project r.c.marks s.parent).kind = .pacingTimer := congrArg kind kind'
  rcases (during.begins _ due).timer timer with is | later
  · obtain ⟨left, away, u, there, token⟩ := E.tokens _ is
    simp only [Bool.false_eq_true, ite_false] at token
    have now : SwitchArm.content s.before s.parent.payload.val = some u := during.tokens _ u there away fun no => by
      change Deferred (r.image.packetIdentity s.parent.payload.val).kind at no
      rw [show (r.image.packetIdentity s.parent.payload.val).kind = .rocePacingTimer from is] at no
      rcases no with no | no <;> cases no
    refine ⟨fun ⟨eq', x, here, plain⟩ => ?_, fun ⟨brings, _⟩ => ?_⟩
    · subst eq'
      obtain ⟨x', here', eq⟩ := Option.bind_eq_some_iff.mp now
      split at eq
      · cases eq
      · cases eq; cases here.symm.trans here'
        rcases token with (token | ⟨_, token⟩) | token
        · rw [show x.descriptor.kind = _ from token] at plain; cases plain
        · rw [show x.descriptor.kind = _ from token] at plain; cases plain
        · rw [show x.descriptor.kind = _ from token] at plain; cases plain
    · rcases brings with no | no | ⟨_, no⟩
      · cases timer.symm.trans no
      · cases timer.symm.trans no
      · exact absurd left no
  · have books : Books r.image (project r.c.marks s.parent) := ⟨timer, later⟩
    obtain ⟨u, there, _, _, data⟩ := during.carries _ due books
    obtain ⟨x, here, eq⟩ := Option.bind_eq_some_iff.mp there
    have brings := (E.brings T.sync due).mpr (.inr books)
    refine ⟨fun ⟨eq, _⟩ => ⟨brings, eq⟩, fun ⟨_, eq'⟩ => ⟨eq', x, eq' ▸ here, ?_⟩⟩
    split at eq
    · cases eq
    · cases eq
      rcases data with data | data <;> rw [show x.descriptor.kind = _ from data] <;> rfl

/-- The packets that a call owns are those that its event brings. -/
structure Owns (r : Setting HeapT M A Y) (s : Step) (n : Node) (l : State) (A : Owned) : Prop where
  busy : ∀ q, ¬A.busy q
  has : ∀ q, A q ↔ Brings (Left r) (project r.c.marks s.parent) ∧ q = (project r.c.marks s.parent).payload
  first : ∀ q, A.first q → A q ∧ (project r.c.marks s.parent).kind ≠ .remoteArrival
  ends : ∀ q, A.ends q → (project r.c.marks s.parent).kind = .txComplete ∧ q = (project r.c.marks s.parent).payload
  stamped : ∀ q, A.stamped q → (project r.c.marks s.parent).kind = .txReady ∧ n.kind = .Switch ∧ q ∈ queued l ∧ ¬A q

/-- A switch may mark a waiting packet at departure. Both copies started at rest, so their new descriptors agree. -/
theorem Owns.handled {B : Owned} (owns : Owns r s n l B) (P : Part n k l) (twin : Twin n B (k, l) z l') :
    Handled false (Left r) n (project r.c.marks s.parent) k l z l' := by
  refine ⟨B, twin, owns.busy, owns.has, owns.first, owns.ends, fun q mark => ?_⟩
  obtain ⟨ready, sw, waits, other⟩ := owns.stamped q mark
  obtain ⟨y₀, here, idle⟩ := P.rests q waits
  exact ⟨ready, .inl (.inr waits), fun host => (by cases sw.symm.trans host), (twin.moved q).both other y₀ here idle⟩

/-- **The premises of `call_hpcc` hold in each step of the run.** -/
theorem Shipped.fits (E : Shipped r t false) (alone : s.before.has_selective_roce = false) (T : Taken r false s before b f) (pinned : Pinned r pin) (A : Alike s.before k) (P : Part n k l)
    (member : n ∈ s.before.image.nodes.val)
    (idle : s.parent.kind = .RemoteArrival ∨ s.parent.kind = .PacketArrival ∨ s.parent.kind = .PacingTimer → ∀ y, packets l s.parent.payload.val = some y → y.resident.transmitters = 0)
    (keeps : ∀ q, pin n q → packets l q ≠ none) {h : model.TransitionHandler} (branch : handler h = (EventProof.role n.kind, EventProof.kind s.parent.kind))
    (sole : n.kind = .Switch → Sole l) (which : n.kind = .Host → LocalProof.Chosen n k) (roots : n.kind = .Host → Roots k.image n l.hosts) {S : Bool} {c : alloc.vec.Vec event.Event} {o : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    (run : scalar.TransitionState.dispatch_selected true S r.TRIM s.before n h s.parent (alloc.vec.Vec.new _) none = ok (.Ok (), s.called, c, o)) :
    ∃ O, Fits n k l s.parent h O ∧ Owns r s n l O := by
  have once : (lines k n).Nodup := by rw [A.lines]; exact E.once T member
  have out : ∀ {q}, Brings (Left r) (project r.c.marks s.parent) → q = s.parent.payload.val → q ∉ lines k n := fun brings eq => by rw [A.lines, eq]; exact E.out T member brings
  have dry (ready : s.parent.kind = .TxReady) (q : Nat) : saved k.packets q = 0#u32 := (A.saves q).trans (Backed.dry T ready q)
  have single := (A.settled (E.settled' T)).single s.parent.payload.val
  have role := host_kind branch rfl
  have event : (project r.c.marks s.parent).kind = (handler h).2 := by rw [branch]; rfl
  have nobody : (h = .HostTxReady ∨ h = .SwitchTxReady ∨ h = .HostRetransmissionTimeout) → Owns r s n l nothing := fun is =>
    ⟨fun _ h => h, fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => by rcases is with rfl | rfl | rfl <;> rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.trans h⟩, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  have done : (h = .HostTxComplete ∨ h = .SwitchTxComplete) → Owns r s n l (.finishes s.parent.payload) := fun is =>
    ⟨fun _ h => h, fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => by rcases is with rfl | rfl <;> rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.trans h⟩, fun _ h => h.elim,
      fun q h => ⟨by rcases is with rfl | rfl <;> exact event, h⟩, fun _ h => h.elim⟩
  have lands : (h = .HostRemoteArrival ∨ h = .SwitchRemoteArrival) → Owns r s n l (arrival s.parent.payload) := fun is =>
    ⟨fun _ h => h, fun q => ⟨fun h => ⟨.inl (by rcases is with rfl | rfl <;> exact event), h⟩, fun h => h.2⟩, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  cases h <;> simp only [handler] at role event
  case HostTxReady =>
    have off : l.has_selective_roce = false := by
      rw [P.selective, A.image, (still_of T.sync).image]
      apply Bool.eq_false_iff.mpr
      intro enabled
      have none := (still_of T.sync).flag.symm.trans alone
      simp only [selects, Bool.and_eq_true, Option.any_eq_true] at enabled
      obtain ⟨_, s, at', is⟩ := enabled
      exact Bool.false_ne_true (none.symm.trans (List.any_eq_true.mpr ⟨s, List.mem_of_getElem? at', is⟩))
    refine ⟨_, .hostReady (role.1 trivial) ?_ (roots (role.1 trivial)) (dry (kind_injective event)) off, nobody (by simp)⟩
    rcases Part.lines_host P (role.1 trivial) with eq | eq <;> rw [eq]
    · exact .nil
    · exact once
  case SwitchTxReady =>
    have empty := nobody (.inr (.inl rfl))
    refine ⟨_, .switchReady (role.2 trivial) ?_ (dry (kind_injective event)), empty.busy, empty.has, empty.first, empty.ends,
      fun _ waits => ⟨event, role.2 trivial, waits, fun h => h⟩⟩
    rcases Part.lines_switch P (role.2 trivial) with eq | eq <;> rw [eq]
    · exact .nil
    · exact once
  case HostTxComplete => exact ⟨_, .hostComplete single, done (by simp)⟩
  case SwitchTxComplete => exact ⟨_, .switchComplete (role.2 trivial) single, done (by simp)⟩
  case HostPacketArrival =>
    refine ⟨_, .source (role.1 trivial) (idle (.inr (.inl (kind_injective event)))), fun _ h => h, fun q => ⟨fun h => ⟨.inr (.inl event), h⟩, fun h => h.2⟩, fun q h => ⟨h, fun no => ?_⟩, fun _ h => h.elim, fun _ h => h.elim⟩
    cases event.symm.trans no
  case HostRemoteArrival =>
    exact ⟨_, .hostArrival (role.1 trivial) (which (role.1 trivial)) (idle (.inl (kind_injective event))) (fun inside => out (.inl event) rfl (Part.lined P (.inl inside))), lands (by simp)⟩
  case SwitchRemoteArrival =>
    have zero := idle (.inl (kind_injective event))
    refine ⟨_, .switchArrival (role.2 trivial) (sole (role.2 trivial)) (fun y here => ?_) zero (fun inside => out (.inl event) rfl (Part.lined P (.inr inside))), lands (by simp)⟩
    obtain ⟨x, there, copy⟩ := (P.held _).copy y here
    rw [← (copy.exact (zero y here)).1, A.image]
    exact E.small T.sync (A.packets ▸ there)
  case HostPacingTimer =>
    have kind' : s.parent.kind = .PacingTimer := kind_injective event
    refine ⟨_, .pacing (role.1 trivial) (idle (.inr (.inr kind'))) ?_, fun _ h => h, fun q => ?_, fun q h => ⟨h, fun no => ?_⟩, fun _ h => h.elim, fun _ h => h.elim⟩
    · intro inside
      have inside := Part.lined P (.inl inside)
      by_cases left : Left r s.parent.payload.val
      · rw [A.lines] at inside
        cases (E.settled' T).one _ _ _ (show At (Left r) s.before s.pending _ (.line n.id.val) from ⟨n, member, rfl, inside⟩) (show At (Left r) s.before s.pending _ .left from left)
      · exact out (.inr (.inr ⟨event, left⟩)) rfl inside
    · rw [← E.timed_hpcc T kind' q, ← A.packets]; rfl
    · cases event.symm.trans no
  case HostRetransmissionTimeout =>
    refine ⟨_, .timeout (role.1 trivial) (which (role.1 trivial)) fun x here token => ?_, nobody (by simp)⟩
    rw [A.packets] at here
    simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at run
    obtain ⟨⟨_, _, _⟩, one, eq⟩ := Completion.bound run
    cases same eq
    have token : x.descriptor.kind = .RocePacingTimer ∨ x.descriptor.kind = .HpccPacingTimer := by
      unfold LocalProof.token at token
      cases kind : x.descriptor.kind <;> simp [kind] at token ⊢
    exact E.keeps_token T member pinned (role.1 trivial) keeps here (token.imp_right fun h => .inr (.inl h)) (paced_sends T.sync.valid.2.2.1.store alone here token one)

/-! ## The call -/

/-- A start hands over the same SACK blocks with HPCC. A credit port has no table, and the messages on their way never create one. -/
theorem Shipped.passed_hpcc {g₁ y₁ : State} {V' : Way} {R : Owed} (E : Shipped r t false) (T : Taken r false s before b f)
    (member : n ∈ s.before.image.nodes.val) (owner : n.id = s.parent.target)
    (O : Owing R s.before g₁) (X : Ahead V g₁ k) (O' : Owing R s.called y₁) (X' : Ahead V' y₁ y)
    {h : model.TransitionHandler} (branch : handler h = (EventProof.role n.kind, EventProof.kind s.parent.kind))
    {c : alloc.vec.Vec event.Event} (kids : s.children = c.val) (whole : z.local_node = none)
    (W : LocalProof.Hands r.TRIM h n s.parent k (alloc.vec.Vec.new _) c z y) : Passed n c.val z y := by
  have table : packets z = packets s.called := (W.rowed whole).table.symm.trans (X'.alike.packets.trans O'.rowed.table)
  have event : (project r.c.marks s.parent).kind = (handler h).2 := by rw [branch]; rfl
  have quiet (other : (handler h).2 ≠ .txReady) (eq : y = z) : Passed n c.val z y := by
    have notReady : s.parent.kind ≠ .TxReady := fun is => other (event.symm.trans (congrArg kind is))
    refine .inl ⟨eq, .inl fun e mem away x here => ?_⟩
    exact E.quietly T member owner (.refl _) notReady e (kids ▸ mem) away x (table ▸ here)
  have start (ready : s.parent.kind = .TxReady) (H : Handing n s.parent (alloc.vec.Vec.new _) c z y) : Passed n c.val z y := by
    refine (H.passed rfl whole owner.symm fun e mem is bears => E.away T member owner ready (kids ▸ mem) is ?_).imp_left (And.imp_right .inl)
    obtain ⟨x, here, carries⟩ := bears
    exact ⟨x, table ▸ here, carries⟩
  cases h <;> simp only [handler] at event
  case HostTxReady => exact start (kind_injective event) W
  case SwitchTxReady =>
    have sw := (host_kind branch rfl).2 rfl
    have lacks (L : Lacks n s.called) : Lacks n y := by
      obtain ⟨_, A, B⟩ := O'.last X'
      exact (L.ahead A).back B.rowed
    rcases W with H | ⟨eq, off | credit⟩
    · exact start (kind_injective event) H
    · exact .inl ⟨eq, .inr (eq ▸ lacks (E.lacks (g := s.after) T.after sw off))⟩
    · have was := (lacks_credited E T.sync O.rowed sw (X.credited credit)).moved O.rowed
      exact .inl ⟨eq, .inr (eq ▸ lacks (lacks_along (g' := s.after) T.sync T.after was))⟩
  all_goals exact quiet (by nofun) W

/-- The records that a worker puts into its outbox are those that the serial engine writes into the table of the next LP. -/
theorem posted_added {ms rs : List scalar.hpcc.OutboundHpccInt} {out o' : alloc.vec.Vec scalar.hpcc.OutboundHpccInt} (posted : Posted ms out (some o')) (added : o'.val = out.val ++ rs) :
    List.Forall₂ (fun a b => b.target = a.target ∧ b.record = a.record ∧ Near a.packet b.packet) ms rs := by
  obtain ⟨v, ms', eq, is, all⟩ := posted
  cases eq
  rwa [List.append_cancel_left (added.symm.trans is)]

/-- **Each handler does the same at the worker**, in a run with HPCC. First remove the rows of SACK messages, then the telemetry.
    Move the new rows at the handover and account for the new telemetry in the outbox. -/
theorem Shipped.agree_hpcc (E : Shipped r t false) (on : r.HPCC = true) (pinned : Pinned r pin) :
    Agree r.c.marks true r.SPRAY false r.TRIM (Left r) pin horizon (Stands r false) := by
  intro n s k l l' cs flight fs D flying near P _ stands owner idle count clear keeps sends call works
  obtain ⟨before, b, f, T⟩ := stands
  obtain ⟨_, calm, bare⟩ := E.single on
  have A := D.alike
  obtain ⟨V, R, ⟨g₁, O, C, X, M, named⟩, F⟩ := D
  obtain ⟨early, later⟩ := near
  obtain ⟨off, plain⟩ := E.sprayless T calm
  have alone : s.before.has_selective_roce = false := (still_of T.sync).flag.trans bare
  have settled := E.settled' T
  obtain ⟨h, c, look, ⟨o, run⟩, kids⟩ := call
  obtain ⟨rs, ⟨h', c', out, o', look', run', added, rfl⟩, perm, named'⟩ := works
  rw [P.net, A.image, look] at look'
  obtain rfl : h = h' := congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective look'))
  obtain ⟨member, _, _, branch⟩ := dispatch_target look
  have member : n ∈ s.before.image.nodes.val := by simpa using member
  rw [calm] at run run'
  have which : n.kind = .Host → LocalProof.Chosen n k := fun host => by
    have one := Backed.chosen T O.rowed host
    refine ⟨fun is => ?_, fun no x here => ?_⟩
    · rw [show k.has_selective_roce = g₁.has_selective_roce by rw [X.rest]]
      exact one.flag (X.alike.image ▸ is)
    · rw [X.host] at here
      obtain ⟨u, there, rfl⟩ := Option.map_eq_some_iff.mp here
      exact one.bare (X.alike.image ▸ no) u there
  have roots : n.kind = .Host → Roots k.image n l.hosts := fun host => by
    rw [A.image]
    exact E.rooted T member host fun h _ seat => by
      have here := seat_state (P.hosts _ seat)
      rw [X.host] at here
      obtain ⟨u, there, rfl⟩ := Option.map_eq_some_iff.mp here
      obtain ⟨v, _, was, rfl⟩ := O.rowed.rows _ _ there
      exact ⟨v, was, rfl⟩
  obtain ⟨sole, untuned⟩ := E.hpcc_ports T member O.rowed X P
  obtain ⟨B, fits, owns⟩ := E.fits alone T pinned A P member idle keeps branch sole which roots run
  have serves : Serves n (project r.c.marks s.parent) h := serves_of branch
  have rows : Undue R n s.before s.parent.payload h := settled.undue C flying member (Backed.due T) early serves rfl
  obtain ⟨y₁, serial, O'⟩ := dispatch_rows O O.whole T.sync.valid.2.2.1.store rows run
  have own : Unsent V n g₁ s.parent.payload h :=
    (O.rowed.alike.settled settled).unsent (O.image ▸ F) (O.image ▸ member) (Backed.due T) early serves rfl
  have worker : scalar.TransitionState.dispatch_selected true false r.TRIM l n h s.parent (alloc.vec.Vec.new _) (some out) = ok (.Ok (), l', c', some o') := by
    cases trim : r.TRIM with
    | true => exact run'
    | false => exact selected_lower (untuned trim) _ run'
  have alone' : g₁.has_selective_roce = false := by rw [O.rest]; exact alone
  obtain ⟨rfl, V', y, z, ms, X', hands, twin, mails, posted, told⟩ :=
    call_hpcc X P (O.rowed.alike.spray.trans off) (O.image ▸ plain) alone' own fits serial worker
  have pass := E.passed_hpcc T member owner O X O' X' branch kids twin.whole hands
  have image : s.called.image = s.before.image := (still_of T.after).image.trans (still_of T.sync).image.symm
  have all := posted_added posted added
  rw [O.image] at M mails
  refine ⟨kids.symm, z, y, pass, ⟨V', R, ⟨y₁, O', image ▸ C, X', ?_, fun f mem => (List.mem_append.mp mem).elim (named f) (named' f)⟩,
    image ▸ F.mails mails (fun e mem kind' late => ?_) fun m mem => ?_⟩, owns.handled P twin⟩
  · rw [O'.image, image, List.filterMap_append]
    exact ((M.mails mails).near (List.rel_append all (List.forall₂_same.mpr fun m _ => ⟨rfl, rfl, .refl _⟩))).perm (((List.perm_append_comm).trans (perm.append_left _)))
  · refine (mem_insertEvents_iff ..).mpr (.inr (withdraw_keeps ((List.mem_erase_of_ne fun eq => ?_).mpr mem) fun no => by cases kind'.symm.trans no))
    rw [eq] at late; exact absurd early (Nat.not_lt.mpr late)
  · obtain ⟨e, inside, kind', target, payload⟩ := told m mem
    refine ⟨project r.c.marks e, (mem_insertEvents_iff ..).mpr (.inl (List.mem_map_of_mem (kids ▸ inside))), congrArg kind kind', congrArg UScalar.val target, congrArg UScalar.val payload, later e ?_⟩
    obtain ⟨m', mem', same', _, _⟩ : ∃ m' ∈ rs, m'.target = m.target ∧ m'.record = m.record ∧ Near m.packet m'.packet := by
      clear * - all mem
      induction all with
      | nil => cases mem
      | cons one _ ih =>
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, List.mem_cons_self, one⟩
        · obtain ⟨m', mem', two⟩ := ih mem; exact ⟨m', List.mem_cons_of_mem _ mem', two⟩
    obtain ⟨f, mem'', eq⟩ := List.mem_filterMap.mp (perm.mem_iff.mp mem')
    have away := (List.mem_filter.mp (sends ▸ List.mem_map_of_mem (f := Mail.event) mem'')).2
    rw [Step.sent, kids]
    refine List.mem_filter.mpr ⟨inside, ?_⟩
    rwa [target, ← same', named' f mem'' m' eq, ← owner]
/-- **Each handler does the same at the worker.** -/
theorem Shipped.agree (E : Shipped r t SWIFT) (pinned : Pinned r pin) (pairs : SWIFT = true → SwiftPairs r) :
    Agree r.c.marks r.HPCC r.SPRAY SWIFT r.TRIM (Left r) pin horizon (Stands r SWIFT) := by
  cases on : r.HPCC with
  | true =>
    obtain ⟨rfl, _, _⟩ := E.single on
    exact E.agree_hpcc on pinned
  | false =>
    cases SWIFT with
    | false => exact E.agree_off (E.agree_plain on pinned)
    | true => exact E.agree_off (E.agree_swift pinned (pairs rfl))

end RoundProof
