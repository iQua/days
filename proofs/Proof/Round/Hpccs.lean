import Proof.Round.Swifts
import Proof.Round.Round

/-! # Each handler does the same at the worker in a run with HPCC

Within a round the worker has a part of the state without the telemetry records on their way (`During`). `LocalProof.call_hpcc` compares its call with the
serial one. Here its premises come from the serial run, and the records that the call sends are those of its messages. `Shipped.agree`: the calls do the same in each
run of an accepted image, with and without HPCC and Swift. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets)
open DispatchProof.Start hiding State Packet packets
open Model

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows} {n : Node}
  {g k l l' : State} {x y a : State} {pin : Node → Nat → Prop} {horizon : Nat}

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
    (q = s.parent.payload.val ∧ ∃ x, packets s.before q = some x ∧ token x.descriptor.kind = false) ↔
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
        rcases token with token | ⟨_, token⟩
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
structure Owns (r : Setting HeapT M A Y) (s : Step) (A : Owned) : Prop where
  busy : ∀ q, ¬A.busy q
  has : ∀ q, A q ↔ Brings (Left r) (project r.c.marks s.parent) ∧ q = (project r.c.marks s.parent).payload
  first : ∀ q, A.first q → A q ∧ (project r.c.marks s.parent).kind ≠ .remoteArrival
  ends : ∀ q, A.ends q → (project r.c.marks s.parent).kind = .txComplete ∧ q = (project r.c.marks s.parent).payload
  stamped : ∀ q, ¬A.stamped q

/-- **The premises of `call_hpcc` hold in each step of the run.** -/
theorem Shipped.fits (E : Shipped r t false) (alone : s.before.has_selective_roce = false) (T : Taken r false s before b f) (pinned : Pinned r pin) (A : Alike s.before k) (P : Part n k l)
    (member : n ∈ s.before.image.nodes.val)
    (idle : s.parent.kind = .RemoteArrival ∨ s.parent.kind = .PacketArrival ∨ s.parent.kind = .PacingTimer → ∀ y, packets l s.parent.payload.val = some y → y.resident.transmitters = 0)
    (keeps : ∀ q, pin n q → packets l q ≠ none) {h : model.TransitionHandler} (branch : handler h = (EventProof.role n.kind, EventProof.kind s.parent.kind))
    (which : n.kind = .Host → LocalProof.Chosen n k) (roots : n.kind = .Host → Roots k.image n l.hosts) {S : Bool} {c : alloc.vec.Vec event.Event} {o : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)}
    (run : scalar.TransitionState.dispatch_selected true S s.before n h s.parent (alloc.vec.Vec.new _) none = ok (.Ok (), s.called, c, o)) :
    ∃ O, Fits n k l s.parent h O ∧ Owns r s O := by
  have once : (lines k n).Nodup := by rw [A.lines]; exact E.once T member
  have out : ∀ {q}, Brings (Left r) (project r.c.marks s.parent) → q = s.parent.payload.val → q ∉ lines k n := fun brings eq => by rw [A.lines, eq]; exact E.out T member brings
  have role := host_kind branch rfl
  have event : (project r.c.marks s.parent).kind = (handler h).2 := by rw [branch]; rfl
  have nobody : (h = .HostTxReady ∨ h = .SwitchTxReady ∨ h = .HostRetransmissionTimeout) → Owns r s nothing := fun is =>
    ⟨fun _ h => h, fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => by rcases is with rfl | rfl | rfl <;> rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.trans h⟩, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h⟩
  have done : (h = .HostTxComplete ∨ h = .SwitchTxComplete) → Owns r s (.finishes s.parent.payload) := fun is =>
    ⟨fun _ h => h, fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => by rcases is with rfl | rfl <;> rcases h with h | h | ⟨h, _⟩ <;> cases event.symm.trans h⟩, fun _ h => h.elim,
      fun q h => ⟨by rcases is with rfl | rfl <;> exact event, h⟩, fun _ h => h⟩
  have lands : (h = .HostRemoteArrival ∨ h = .SwitchRemoteArrival) → Owns r s (arrival s.parent.payload) := fun is =>
    ⟨fun _ h => h, fun q => ⟨fun h => ⟨.inl (by rcases is with rfl | rfl <;> exact event), h⟩, fun h => h.2⟩, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h⟩
  cases h <;> simp only [handler] at role event
  case HostTxReady =>
    refine ⟨_, .hostReady (role.1 trivial) ?_ (roots (role.1 trivial)), nobody (by simp)⟩
    rcases Part.lines_host P (role.1 trivial) with eq | eq <;> rw [eq]
    · exact .nil
    · exact once
  case SwitchTxReady =>
    refine ⟨_, .switchReady (role.2 trivial) ?_, nobody (by simp)⟩
    rcases Part.lines_switch P (role.2 trivial) with eq | eq <;> rw [eq]
    · exact .nil
    · exact once
  case HostTxComplete => exact ⟨_, .hostComplete, done (by simp)⟩
  case SwitchTxComplete => exact ⟨_, .switchComplete (role.2 trivial), done (by simp)⟩
  case HostPacketArrival =>
    refine ⟨_, .source (role.1 trivial) (idle (.inr (.inl (kind_injective event)))), fun _ h => h, fun q => ⟨fun h => ⟨.inr (.inl event), h⟩, fun h => h.2⟩, fun q h => ⟨h, fun no => ?_⟩, fun _ h => h.elim, fun _ h => h⟩
    cases event.symm.trans no
  case HostRemoteArrival =>
    exact ⟨_, .hostArrival (role.1 trivial) (which (role.1 trivial)) (idle (.inl (kind_injective event))) (fun inside => out (.inl event) rfl (Part.lined P (.inl inside))), lands (by simp)⟩
  case SwitchRemoteArrival =>
    exact ⟨_, .switchArrival (role.2 trivial) (idle (.inl (kind_injective event))) (fun inside => out (.inl event) rfl (Part.lined P (.inr inside))), lands (by simp)⟩
  case HostPacingTimer =>
    have kind' : s.parent.kind = .PacingTimer := kind_injective event
    refine ⟨_, .pacing (role.1 trivial) (idle (.inr (.inr kind'))) ?_, fun _ h => h, fun q => ?_, fun q h => ⟨h, fun no => ?_⟩, fun _ h => h.elim, fun _ h => h⟩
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
    exact E.keeps_token T member pinned (role.1 trivial) keeps here (token.imp_right .inr) (paced_sends T.sync.valid.2.2.1.store alone here token one)

/-! ## The call -/

/-- The records that a worker puts into its outbox are those that the serial engine writes into the table of the next LP. -/
theorem posted_added {ms rs : List scalar.hpcc.OutboundHpccInt} {out o' : alloc.vec.Vec scalar.hpcc.OutboundHpccInt} (posted : Posted ms out (some o')) (added : o'.val = out.val ++ rs) :
    List.Forall₂ (fun a b => b.target = a.target ∧ b.record = a.record ∧ Near a.packet b.packet) ms rs := by
  obtain ⟨v, ms', eq, is, all⟩ := posted
  cases eq
  rwa [List.append_cancel_left (added.symm.trans is)]

/-- **Each handler does the same at the worker**, in a run with HPCC. -/
theorem Shipped.agree_hpcc (E : Shipped r t false) (on : r.HPCC = true) (pinned : Pinned r pin) : Agree r.c.marks true r.SPRAY false (Left r) pin horizon (Stands r false) := by
  intro n s k l l' cs flight fs D near P form stands owner idle keeps sends call works
  obtain ⟨before, b, f, T⟩ := stands
  obtain ⟨_, calm, bare⟩ := E.single on
  obtain ⟨V, ⟨X, M, named⟩, F⟩ := D
  obtain ⟨early, later⟩ := near rfl
  have A := X.alike
  have still := still_of T.sync
  have off := E.unsprayed T.sync calm
  have plain := E.unplanned T.sync calm
  have alone : s.before.has_selective_roce = false := still.flag.trans bare
  have settled := E.settled' T
  obtain ⟨h, c, look, ⟨o, run⟩, kids⟩ := call
  obtain ⟨rs, ⟨h', c', out, o', look', run', added, rfl⟩, perm, named'⟩ := works
  rw [P.net, A.image, look] at look'
  obtain rfl : h = h' := congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective look'))
  obtain ⟨member, _, _, branch⟩ := dispatch_target look
  have member : n ∈ s.before.image.nodes.val := by simpa using member
  rw [calm] at run run'
  have which : n.kind = .Host → LocalProof.Chosen n k := fun host => by
    have one := Backed.chosen T host
    refine ⟨fun is => ?_, fun no x here => ?_⟩
    · rw [show k.has_selective_roce = s.before.has_selective_roce by rw [X.rest]]; exact one.flag (A.image ▸ is)
    · rw [X.host] at here
      obtain ⟨u, there, rfl⟩ := Option.map_eq_some_iff.mp here
      exact one.bare (A.image ▸ no) u there
  have roots : n.kind = .Host → Roots k.image n l.hosts := fun host => A.image ▸ E.rooted T member host fun h _ seat => by
    have here := seat_state (P.hosts _ seat)
    rw [X.host] at here
    obtain ⟨u, there, rfl⟩ := Option.map_eq_some_iff.mp here
    exact ⟨u, there, rfl⟩
  obtain ⟨O, fits, owns⟩ := E.fits alone T pinned A P member idle keeps branch which roots run
  have serves : Serves n (project r.c.marks s.parent) h := by
    have role := host_kind branch rfl
    have event : (project r.c.marks s.parent).kind = (handler h).2 := by rw [branch]; rfl
    cases h <;> simp only [handler] at role event <;> first | trivial | exact role.1 trivial | exact role.2 trivial | exact ⟨role.1 trivial, event⟩ | exact ⟨role.2 trivial, event⟩
  have own : Unsent V n s.before s.parent.payload h := settled.unsent F member (fun u mem same place => by
    by_contra ne; exact (E.apart T.sync n member u mem ne).2 same.symm place.symm) (Backed.due T) early serves rfl
  obtain ⟨rfl, V', k', ms, X', twin, mails, posted, told⟩ := call_hpcc X P off plain alone own fits run run'
  have image : s.called.image = s.before.image := X'.alike.image.symm.trans (twin.still.1.trans A.image)
  have all := posted_added posted added
  refine ⟨kids.symm, k', ⟨V', ⟨X', ?_, fun f mem => (List.mem_append.mp mem).elim (named f) (named' f)⟩, image ▸ F.mails mails (fun e mem kind' late => ?_) fun m mem => ?_⟩, ?_⟩
  · rw [image, List.filterMap_append]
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
  · obtain ⟨one, two⟩ := handled (F := false) (c := c) ⟨rfl, twin⟩ owns.busy owns.has owns.first owns.ends owns.stamped
    exact two

/-- **Each handler does the same at the worker.** -/
theorem Shipped.agree (E : Shipped r t SWIFT) (pinned : Pinned r pin) (pairs : SWIFT = true → SwiftPairs r) :
    Agree r.c.marks r.HPCC r.SPRAY SWIFT (Left r) pin horizon (Stands r SWIFT) := by
  cases on : r.HPCC with
  | true =>
    obtain ⟨rfl, _, _⟩ := E.single on
    exact E.agree_hpcc on pinned
  | false =>
    cases SWIFT with
    | false => exact agree_off.mpr (E.agree_plain on pinned)
    | true => exact agree_off.mpr (E.agree_swift on pinned (pairs rfl))

end RoundProof
