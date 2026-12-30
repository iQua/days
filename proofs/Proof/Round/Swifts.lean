import Proof.Round.Standing

/-! # Each handler does the same at the worker in a run with Swift

The serial engine calls the dispatcher of Swift for each event of such a run. A worker calls it only if the store of its LP has the tables of Swift, and else
the common one. [Local/SwiftCall.lean](../Local/SwiftCall.lean) compares the two calls. Here its premises come from the serial run and from the worker. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.Assembly
open DispatchProof.SwitchArm (packets)
open DispatchProof.Start hiding State Packet packets
open Model

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image} {SWIFT : Bool} {s : Step} {before : MachineState Rows} {b : Reply} {f : Frame Rows} {n : Node}
  {k l l' : State} {x y z : State} {pin : Node → Nat → Prop}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **A timeout of a Swift pair finds the sender at its host**, if it returns without an error. -/
theorem swift_timeout_sends {parent : Raw} {children c : alloc.vec.Vec event.Event} {e : StoreSpec.Entry image.PacketDescriptor} (inv : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (here : packets x parent.payload.val = some e) (run : scalar.host.timeout.TransitionState.host_swift_timeout x n parent children = ok (.Ok (), y, c)) : Sends x n e.descriptor.flow := by
  unfold scalar.host.timeout.TransitionState.host_swift_timeout at run
  obtain ⟨⟨done, _, _, _⟩, expire, run⟩ := Completion.bound run
  cases done with
  | Err => simp at run
  | Ok _ =>
  clear run
  unfold scalar.host.timeout.TransitionState.swift_expire at expire
  obtain ⟨d, read, expire⟩ := Completion.bound expire
  cases d with
  | Err => simp at expire
  | Ok d =>
  obtain ⟨e', at', rfl⟩ := HostArm.packet_read inv read
  cases here.symm.trans at'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at expire
  obtain ⟨_, _, expire⟩ := Completion.bound expire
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

/-- **What a run with Swift needs of its image**, beside what each run needs. -/
structure SwiftPairs (r : Setting HeapT M A Y) : Prop where
  /-- Both ends of a flow of Swift have a state of Swift. -/
  ends : HostArm.SwiftEnds r.net
  /-- The timer packet of a queue pair is one of Swift only if the pair is. -/
  typed : ∀ h ∈ r.net.host_states.val, ∀ g ∈ h.generators.val, ∀ p, tokenOf g = some p → ∀ u, SwitchArm.content r.x₀ p.val = some u →
    u.2.kind = .SwiftPacingTimer → ∃ q, g.kind = .Swift q

section
variable (E : Shipped r t true) (T : Taken r true s before b f) (member : n ∈ s.before.image.nodes.val)
include E T member

omit E member in
/-- **A host whose store has no table of Swift has no state of Swift** in this state of the run either. -/
theorem Backed.without (R : Rowed s.before k) (P : Part n k l) (form : Formed true n l) (host : n.kind = .Host) (off : swifted l = false) : Without n k := by
  have still := still_of T.sync
  have idle := form.idle rfl host off
  rw [P.net, R.alike.image, still.image] at idle
  intro _ here
  obtain ⟨h, _, now, rfl⟩ := R.rows _ _ here
  have gens := congrArg (·[n.state_slot.val]?) still.fixed
  have replies := congrArg (·[n.state_slot.val]?) still.replies
  simp only [HostArm.senders, HostArm.others, List.getElem?_map, List.getElem?_mapIdx, now, Option.map_some] at gens replies
  cases first : r.net.host_states.val[n.state_slot.val]? with
  | none => rw [first] at gens; cases gens
  | some h₀ =>
  rw [first] at gens replies
  obtain ⟨no, none'⟩ := idle h₀ (by simpa [home] using first)
  refine ⟨?_, fun g mem q kind => ?_⟩
  · have same := congrArg Prod.snd (Option.some.inj replies)
    unfold HostArm.Receivers.fixed at same
    dsimp only at same
    rw [show (HostArm.receiversOf h₀).swift = [] by simp [HostArm.receiversOf, no]] at same
    simpa [HostArm.receiversOf] using same
  · obtain ⟨g₀, mem₀, same⟩ := List.mem_map.mp ((Option.some.inj gens) ▸ List.mem_map_of_mem (f := HostArm.fixedOf) mem)
    have same := congrArg Prod.snd same
    unfold HostArm.fixedOf at same
    cases is : g₀.kind <;> simp only [is, kind, reduceCtorEq] at same
    exact none' g₀ mem₀ _ is

omit E T member in
/-- The state with other tables of blocks has the same senders and receivers of Swift. -/
theorem _root_.LocalProof.Without.alike (W : Without n k) (R : Rowed s.before k) : Without n s.before := fun h here => by
  obtain ⟨_, there⟩ := R.host here
  have out := W _ there
  exact ⟨by simpa [HostArm.receiversOf] using out.1, out.2⟩

omit member in
/-- The timer packet of a queue pair is still of the transport of the pair. -/
theorem Shipped.typed (pairs : SwiftPairs r) (R : Rowed s.before k) (p : event.PayloadId) : Typed k p := by
  intro x here is _ host v inside token
  rw [R.table] at here
  obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp host
  obtain ⟨h, _, was, rfl⟩ := R.rows _ _ there
  have host := List.mem_of_getElem? was
  have still := still_of T.sync
  obtain ⟨h₀, mem₀, v₀, inside₀, eq⟩ := HostArm.from_image still host inside
  have same : tokenOf v₀ = tokenOf v ∧ ∀ q, v₀.kind = .Swift q → ∃ q', v.kind = .Swift q' := by
    have eq := congrArg Prod.snd eq
    unfold HostArm.fixedOf at eq
    unfold tokenOf
    cases one : v₀.kind <;> cases two : v.kind <;> simp_all
  have token := same.1.trans token
  have kind' := E.shared.accepted.steady h₀ mem₀ v₀ inside₀ p (by
    unfold tokenOf at token
    unfold HostArm.tokenIn HostArm.fixedOf
    cases k : v₀.kind <;> simp_all)
  obtain ⟨-, away, u, first, -⟩ := E.tokens _ kind'
  have now : SwitchArm.content s.before p.val = some u := (during_of T.sync).tokens _ u first away fun no => by
    rw [kind'] at no; rcases no with no | no <;> cases no
  obtain ⟨x', here', eq⟩ := Option.bind_eq_some_iff.mp now
  cases here.symm.trans here'
  split at eq
  · cases eq
  cases eq
  obtain ⟨q, kind⟩ := pairs.typed h₀ mem₀ v₀ inside₀ p token _ first is
  exact same.2 q kind

omit member in
/-- The packet of a pacing timer is a token, of RoCE or of Swift, or the timer brings it. -/
theorem Shipped.timed_swift (kind' : s.parent.kind = .PacingTimer) (q : Nat) :
    LocalProof.Brings s.before s.parent.payload q ↔ Brings (Left r) (project r.c.marks s.parent) ∧ q = (project r.c.marks s.parent).payload := by
  have during := during_of T.sync
  have due : project r.c.marks s.parent ∈ before.pending := T.least.1
  have timer : (project r.c.marks s.parent).kind = .pacingTimer := congrArg kind kind'
  rcases (during.begins _ due).timer timer with is | later
  · obtain ⟨left, away, u, there, token⟩ := E.tokens _ is
    simp only [ite_true] at token
    have now : SwitchArm.content s.before s.parent.payload.val = some u := during.tokens _ u there away fun no => by
      change Deferred (r.image.packetIdentity s.parent.payload.val).kind at no
      rw [show (r.image.packetIdentity s.parent.payload.val).kind = .rocePacingTimer from is] at no
      rcases no with no | no <;> cases no
    refine ⟨fun ⟨⟨eq', x, here, plain⟩, apart⟩ => ?_, fun ⟨brings, _⟩ => ?_⟩
    · subst eq'
      obtain ⟨x', here', eq⟩ := Option.bind_eq_some_iff.mp now
      have apart := apart x here
      split at eq
      · cases eq
      · cases eq; cases here.symm.trans here'
        rcases token with token | token | token | token
        · rw [show x.descriptor.kind = _ from token] at apart; cases apart
        · rw [show x.descriptor.kind = _ from token] at apart; cases apart
        · rw [show x.descriptor.kind = _ from token] at plain; cases plain
        · cases token.1
    · rcases brings with no | no | ⟨_, no⟩
      · cases timer.symm.trans no
      · cases timer.symm.trans no
      · exact absurd left no
  · have books : Books r.image (project r.c.marks s.parent) := ⟨timer, later⟩
    obtain ⟨u, there, _, _, data⟩ := during.carries _ due books
    obtain ⟨x, here, eq⟩ := Option.bind_eq_some_iff.mp there
    have brings := (E.brings T.sync due).mpr (.inr books)
    refine ⟨fun ⟨⟨eq, _⟩, _⟩ => ⟨brings, eq⟩, fun ⟨_, eq'⟩ => ⟨⟨eq', x, eq' ▸ here, ?_⟩, fun x' here' => ?_⟩⟩
    · split at eq
      · cases eq
      · cases eq
        rcases data with data | data <;> rw [show x.descriptor.kind = _ from data] <;> rfl
    · cases (eq' ▸ here').symm.trans here
      split at eq
      · cases eq
      · cases eq
        rcases data with data | data <;> rw [show x.descriptor.kind = _ from data] <;> rfl

omit member in
/-- The packet that a pacing timer brings was not sent, so it has no path choice. -/
theorem Shipped.unsent_swift (kind' : s.parent.kind = .PacingTimer) (carried : LocalProof.Brings s.before s.parent.payload s.parent.payload.val) :
    picked s.before.spray s.parent.payload.val = none := E.unpicked T kind' ((E.timed_swift T kind' _).mp carried).1

end

/-- The worker has the timer packet of a queue pair whose timeout is due. -/
theorem Shipped.keeps_token (E : Shipped r t SWIFT) (T : Taken r SWIFT s before b f) (member : n ∈ s.before.image.nodes.val) (pinned : Pinned r pin) (host : n.kind = .Host) (keeps : ∀ q, pin n q → packets l q ≠ none)
    {x : StoreSpec.Entry image.PacketDescriptor} (here : packets s.before s.parent.payload.val = some x) (token : Paces x.descriptor.kind) (sends : Sends s.before n x.descriptor.flow) :
    packets l s.parent.payload.val ≠ none := by
  have still := still_of T.sync
  have during := during_of T.sync
  obtain ⟨p, v, back, lend⟩ := sends
  obtain ⟨h, i, g', L, -⟩ := HostArm.lent T.sync.valid.2.2.1.whole lend
  have flow := HostArm.found_flow still L.state L.index L.first L.generator
  obtain ⟨h₀, there, v₀, mem, own⟩ := source_of still L.state (List.mem_of_getElem? L.generator)
  have known := E.shared.listed.packet (during.identified (p := s.parent.payload.val) (t := SwitchArm.factsOf x.descriptor)
    (show (packets s.before s.parent.payload.val).map _ = _ by
      rw [here, Option.map_some, SwitchArm.Facts.intact]
      change HostArm.kindOf x.descriptor.kind ≠ _
      rcases token with token | token | token <;> rw [token] <;> nofun))
  have kind' : (r.image.packetIdentity s.parent.payload.val).kind = .rocePacingTimer := by rw [known]; rcases token with token | token | token <;> simp only [SwitchArm.factsOf, token] <;> rfl
  obtain ⟨-, away, u, first, -⟩ := E.tokens _ kind'
  have now : SwitchArm.content s.before s.parent.payload.val = some u := during.tokens _ u first away fun no => by
    rw [kind'] at no; rcases no with no | no <;> cases no
  obtain ⟨x', here', eq⟩ := Option.bind_eq_some_iff.mp now
  cases here.symm.trans here'
  split at eq
  · cases eq
  cases eq
  exact keeps _ (pinned.tokens n (still.image ▸ member) host h₀ there v₀ mem _ _ first token (flow.symm.trans own.symm))

/-- **Each handler does the same at the worker**, in a run with Swift. -/
theorem Shipped.agree_swift (E : Shipped r t true) (pinned : Pinned r pin) (pairs : SwiftPairs r) :
    AgreeOff r.c.marks r.SPRAY true r.TRIM (Left r) pin (Stands r true) := by
  intro n s k y l l' cs R R' P form stands owner idle keeps call₀ call call'
  obtain ⟨before, b, f, T⟩ := stands
  have first : First r := E.ends rfl
  have on : r.SPRAY = k.spray.isSome := by rw [R.alike.spray]; exact E.sprayer T
  obtain ⟨h, c, look, run, kids⟩ := call
  obtain ⟨h', c', look', run', rfl⟩ := call'
  obtain ⟨h₀, c₀, look₀, run₀, _⟩ := call₀
  rw [P.net, look] at look'
  obtain rfl : h = h' := congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective look'))
  rw [R.alike.image, look₀] at look
  obtain rfl : h₀ = h := congrArg Prod.snd (core.result.Result.Ok.inj (ok_injective look))
  obtain ⟨member, _, _, branch⟩ := dispatch_target look₀
  have member : n ∈ s.before.image.nodes.val := by simpa using member
  have steering := E.steering T member owner R P form idle
  have zero : LocalProof.Handles true r.SPRAY r.TRIM s.before n h₀ s.parent s.called c₀ := run₀
  have serial : LocalProof.Handles true r.SPRAY r.TRIM k n h₀ s.parent y c := run
  have local' : LocalProof.Handles (swifted l) r.SPRAY r.TRIM l n h₀ s.parent l' c' := by
    unfold LocalProof.Handles
    rw [flag, Bool.not_false, Bool.true_and] at run'
    split
    · rwa [ite_eq_left ‹_›] at run'
    · rw [ite_eq_right ‹_›] at run'
      obtain ⟨o, run'⟩ := run'
      obtain rfl := selected_out run'
      exact run'
  rw [kids]
  have store := T.sync.valid.2.2.1.store
  by_cases which : n.kind = .Switch ∨ s.parent.kind = .TxComplete ∨ s.parent.kind = .PacketArrival
  · have role := host_kind branch rfl
    have event : (handler h₀).2 = EventProof.kind s.parent.kind := by rw [branch]
    have other : h₀ ≠ .HostTxReady := by
      rintro rfl
      rcases which with no | no | no
      · cases (role.1 rfl).symm.trans no
      all_goals (rw [no] at event; cases event)
    have common : ∀ {z : State}, Into.Common z n s.parent := by
      intro z
      rcases which with is | is | is
      · exact .switch is
      · exact .done is
      · exact .source is
    exact E.usual T member owner R R' P steering idle branch kids (LocalProof.Handles.common common other serial) (LocalProof.Handles.common common other local') which
  simp only [not_or] at which
  have host : n.kind = .Host := by cases i : n.kind <;> [rfl; exact absurd i which.1]
  have settled := E.settled' T
  have once := (waits_once R P (E.once T member)).1 host
  have ids := E.out T member
  have chosen := Backed.chosen T R host
  have without := fun off => Backed.without T R P form host off
  have bare₀ := fun off => (Backed.without T R P form host off).alike R
  have quiet := fun no => kids ▸ E.quietly T member owner R' no
  cases h₀ <;> simp only [handler, Prod.mk.injEq] at branch
  case SwitchTxReady | SwitchTxComplete | SwitchRemoteArrival => rw [show (descriptor n).kind = .host by simp [descriptor, host, role]] at branch; cases branch.1
  case HostTxComplete => exact absurd (kind_injective branch.2.symm) which.2.1
  case HostPacketArrival => exact absurd (kind_injective branch.2.symm) which.2.2
  case HostTxReady =>
    have kind' : s.parent.kind = .TxReady := kind_injective branch.2.symm
    have dry : ∀ p, SwitchArm.saved k.packets p = 0#u32 := fun p => (R.saves p).trans (Backed.dry T kind' p)
    have steered : r.SPRAY = true → DispatchProof.Completion.Steered k := fun _ plan rt => by
      rw [R.alike.image, R.alike.spray]; exact (still_of T.sync).choosing.steered plan rt
    have serves' : ∀ {z : State} {h : image.HostState} {p : event.PayloadId}, (HostArm.states z.hosts)[(home n).val]? = some h → h.in_service = some p → serves z n p.val ≠ 0 :=
      fun at' is => by unfold serves; rw [host]; dsimp only; rw [at']; simp [is]
    obtain ⟨eq, z, W, twin, leaves⟩ := swift_ready_same P host kind' once (E.roots T member R host P) (steering.wakes kind') dry steered (fun off _ _ at' is x stored => by
      obtain ⟨u, _, was, rfl⟩ := R'.rows _ _ at'
      exact E.plain T member owner first pairs.ends host kind' (bare₀ off) (serves' was is) (R'.table ▸ stored)) serial local'
    refine ⟨by rw [eq], z, eq ▸ E.handing T member owner R' kind' kids twin.whole W, _, twin, fun _ h => h, fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩, fun _ h => h.elim, fun _ h => h.elim, fun q stamped => ?_⟩
    · rcases h with h | h | ⟨h, _⟩ <;> cases branch.2.trans h
    · obtain ⟨from', x, w, here, there, same⟩ := leaves q stamped
      obtain ⟨p, serving, rfl⟩ := stamped
      obtain ⟨h, at', is⟩ := twin.serving serving
      exact ⟨branch.2.symm, from'.imp .inl And.left, fun _ => ⟨rfl, serves' at' is⟩, fun x' w' here' there' => by cases here.symm.trans here'; cases there.symm.trans there'; exact same⟩
  case HostRemoteArrival =>
    have kind' : s.parent.kind = .RemoteArrival := kind_injective branch.2.symm
    exact handled (swift_arrival_same P host kind' on (steering.plain kind') (fun _ => steering.hears kind') without chosen (idle (.inl kind'))
        (fun inside => ids (.inl branch.2.symm) (R.alike.lines n ▸ Part.lined P (.inl inside))) serial local') (quiet (by rw [kind']; nofun)) (fun _ h => h)
      (fun q => ⟨fun h => ⟨.inl branch.2.symm, h⟩, fun h => h.2⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
  case HostRetransmissionTimeout =>
    have kind' : s.parent.kind = .RetransmissionTimeout := kind_injective branch.2.symm
    have known : Tokened s.parent.payload k l := fun x here token => by
      rw [R.table] at here
      have one := LocalProof.Handles.common (h := .HostRetransmissionTimeout) (.timeout kind' store fun x' h is => by cases here.symm.trans h; rw [token] at is; cases is) nofun zero
      simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch, bind_ok] at one
      obtain ⟨⟨_, _, _⟩, one, eq⟩ := Completion.bound one
      cases same eq
      exact E.keeps_token T member pinned host keeps here (.inl token) (timeout_sends store here token one)
    refine handled (swift_timeout_same P host kind' without chosen known (fun x here token => ?_) serial local') (quiet (by rw [kind']; nofun)) (fun _ h => h)
      (fun q => ⟨fun h => h.elim, fun ⟨h, _⟩ => ?_⟩) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h
    · rw [R.table] at here
      exact E.keeps_token T member pinned host keeps here (.inr (.inl token)) (swift_timeout_sends store here (Into.swift_timeout enters host kind' store here token zero.driven))
    · rcases h with h | h | ⟨h, _⟩ <;> cases branch.2.trans h
  case HostPacingTimer =>
    have kind' : s.parent.kind = .PacingTimer := kind_injective branch.2.symm
    have moves : ∀ q, LocalProof.Brings k s.parent.payload q ↔ LocalProof.Brings s.before s.parent.payload q := fun q => by unfold LocalProof.Brings LocalProof.Carried; rw [R.table]
    refine handled (swift_pacing_same P host kind' on without (idle (.inr (.inr kind'))) ?_ (fun h => by rw [R.alike.spray]; exact E.unsent_swift T kind' ((moves _).mp h)) (fun _ => E.typed T pairs R _) serial local')
      (quiet (by rw [kind']; nofun)) (fun _ h => h) (fun q => (moves q).trans (E.timed_swift T kind' q)) (fun q h => ⟨h, fun no => ?_⟩) (fun _ h => h.elim) fun _ h => h
    · intro inside
      have inside := R.alike.lines n ▸ Part.lined P (.inl inside)
      by_cases left : Left r s.parent.payload.val
      · cases settled.one _ _ _ (show At (Left r) s.before s.pending _ (.line n.id.val) from ⟨n, member, rfl, inside⟩) (show At (Left r) s.before s.pending _ .left from left)
      · exact ids (.inr (.inr ⟨branch.2.symm, left⟩)) inside
    · cases branch.2.trans no

end RoundProof
