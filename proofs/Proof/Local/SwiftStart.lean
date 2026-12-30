import Proof.Local.HostReady
import Proof.Local.SwiftHost
import Proof.Dispatch.SwiftStamp

/-! # The start of a transmission in a run with Swift

After a host has started to send a packet, `stamp_swift_tx_ready` writes the time into the header of a Swift packet. Both engines
write the same header into their packet table and into the recorded copy, and nothing else changes. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same retainedIn retained_mut ledger)
open DispatchProof.HostArm (stamped stamp_left stamp_header)
open StoreProof (StoreInv payloadOf specOf storeView)

variable {n : Node} {A : Owned} {o : State × State} {g l x y : State} {p : event.PayloadId} {now : U64}

export DispatchProof.SwitchArm (dated)

/-- The changes of the records when packet `d` with the id `p` leaves at time `now`. -/
def departs (p : event.PayloadId) (now : U64) (d : Packet) : List Change := if dated d.kind then [.stamp p (stamped now d)] else []

theorem stamp_changes {node e} (inv : StoreInv payloadOf x.packets) (here : packets x p.val = some e)
    (run : scalar.host.TransitionState.stamp_swift_tx_ready x node p now = ok (.Ok (), y)) : Changed (departs p now e.descriptor) x y := by
  unfold scalar.host.TransitionState.stamp_swift_tx_ready at run
  obtain ⟨⟨r, back⟩, read, run⟩ := bound run
  obtain ⟨back', read', _, _⟩ := StoreProof.packet_store_ops.get_mut x.packets p inv
  change packet_store.PacketStore.get_mut _ _ x.packets p = _ at read'
  rw [read] at read'
  obtain ⟨found, rfl⟩ := Prod.mk.inj (same read')
  cases r with
  | none => cases same run
  | some r =>
  have is : e.descriptor = r.descriptor := by
    simp only [packets, specOf, show storeView x.packets p.val = some r from found.symm, Option.map_some, Option.some.injEq] at here
    rw [← here]; rfl
  rw [is]
  obtain ⟨⟨kind, b⟩, test, run⟩ := bound run
  have eq : kind = r.descriptor.kind ∧ b = dated r.descriptor.kind := by
    cases k : r.descriptor.kind <;> rw [k] at test <;> cases same test <;> exact ⟨rfl, rfl⟩
  obtain ⟨rfl, plain⟩ := eq
  unfold departs
  rw [← plain]
  dsimp only at run
  cases b with
  | false => cases same run; exact .nil _
  | true =>
    obtain ⟨⟨res, d⟩, stamp, run⟩ := bound run
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
    obtain rfl := stamp_header stamp
    obtain ⟨_, again, run⟩ := bound run
    cases same again
    obtain ⟨full, mode, run⟩ := bound run
    have level : (ledger x).full = full := by
      revert mode
      cases h : x.observation_mode <;> simp [ledger, h, scalar.ObservationMode.Insts.CoreCmpPartialEqObservationMode.eq, scalar.ObservationMode.read_discriminant]
    refine .cons (s := ledger y) ?_ (.nil _)
    suffices ledger y = if (ledger x).full then { ledger x with retained := restamped (ledger x).retained p (stamped now r.descriptor) } else ledger x by
      rw [this]; exact .stamp
    rw [level]
    cases full with
    | false => cases same run; rfl
    | true =>
      simp only [ite_true] at run ⊢
      obtain ⟨⟨o, back1⟩, read1, run⟩ := bound run
      obtain ⟨found', absent, put⟩ := retained_mut read1
      cases o with
      | none =>
        cases same run
        have : restamped (retainedIn x.observed_packets) p (stamped now r.descriptor) = retainedIn (back1 none) := by
          rw [absent rfl]; funext i; unfold restamped; split
          · next h => subst h; rw [← found']; rfl
          · rfl
        simp only [ledger, ← this]
      | some observed =>
        cases same run
        have : restamped (retainedIn x.observed_packets) p (stamped now r.descriptor) =
            retainedIn (back1 (some { stamped now r.descriptor with ecn_marked := (stamped now r.descriptor).ecn_marked || observed.ecn_marked })) := by
          funext i; rw [put _ (by simp) i]; unfold restamped
          by_cases h : i = p
          · subst h; rw [← found']; simp
          · rw [ite_eq_right h, ite_eq_right fun e => h (UScalar.eq_of_val_eq e)]
        simp only [ledger, ← this]

/-- The stamp depends on the packet up to its congestion bit, and keeps this bit. -/
theorem stamped_near {a b : Packet} (h : Near a b) : Near (stamped now a) (stamped now b) := by
  obtain ⟨e, rfl, i⟩ := h; exact ⟨e, rfl, i⟩

theorem stamped_sprays {net : image.SimulationImage} {d : Packet} : HostArm.sprays net (stamped now d) = HostArm.sprays net d := by
  unfold HostArm.sprays
  have h := HostArm.stamped_alike now d
  rw [h.choice, h.flow]

/-- A cut packet has no departure time. -/
theorem stamped_uncut {s : U32} {d : Packet} : uncut s (stamped now d) = stamped now (uncut s d) := by
  obtain ⟨_, _, _, _, kind⟩ := d
  cases kind
  case RoceTrimmed => by_cases zero : s = 0#u32 <;> simp only [uncut, stamped, HostArm.departedAt, zero, ite_true, ite_false]
  all_goals first
    | rfl
    | (rw [uncut_plain, uncut_plain (d := ⟨_, _, _, _, _⟩)]
       all_goals (intro h; dsimp only [stamped, HostArm.departedAt]; first | (intro e; cases e; done) | (split <;> intro e <;> cases e)))

/-- **Both engines write the time into the header of a packet that they start to send.** -/
theorem Twin.stamp {node e f} (T : Twin n A o g l) (st : A.stamped p.val) (own : ¬A p.val) (hereG : packets g p.val = some e) (hereL : packets l p.val = some f)
    (alike : e.descriptor = f.descriptor)
    (one : scalar.host.TransitionState.stamp_swift_tx_ready g node p now = ok (.Ok (), x))
    (two : scalar.host.TransitionState.stamp_swift_tx_ready l node p now = ok (.Ok (), y)) :
    Twin n A o x y ∧ ∃ e f, packets x p.val = some e ∧ packets y p.val = some f ∧ e.descriptor = f.descriptor := by
  have S := stamp_left T.store one
  have S' := stamp_left T.lstore two
  obtain ⟨_, h, x', _⟩ := S.entry; cases hereG.symm.trans h
  obtain ⟨_, h, y', _⟩ := S'.entry; cases hereL.symm.trans h
  have books : Books A o x y := by
    obtain ⟨es, fs, all, a, b, old⟩ := T.books
    refine ⟨_, _, List.rel_append all ?_, a.trans (stamp_changes T.store hereG one), b.trans (alike ▸ stamp_changes T.lstore hereL two), fun c mem => ?_⟩
    · unfold departs; split
      · exact .cons .stamp .nil
      · exact .nil
    · rcases List.mem_append.mp mem with h | h
      · refine (old c h).imp_right (Or.imp_right fun here gone => here ?_)
        rw [y'] at gone; dsimp only at gone; split at gone
        · cases gone
        · exact gone
      · unfold departs at h; split at h
        · cases List.mem_singleton.mp h
          exact .inr (.inr fun gone => nomatch ((congrFun y' p.val).trans (ite_eq_left rfl)).symm.trans gone)
        · cases h
  have inv := S.store; have inv' := S'.store
  obtain ⟨ps, kept, rfl⟩ := S.alone
  obtain ⟨ps', kept', rfl⟩ := S'.alone
  change specOf storeView ps = _ at x'
  change specOf storeView ps' = _ at y'
  have cuts : ∀ q, SwitchArm.saved ps q = SwitchArm.saved g.packets q := congrFun S.lengths
  have R := T.restore' inv inv' (fun q H M => ?_) (fun q => (congrFun S'.lengths q).trans (T.bare q)) (fun q z h => ?_) (fun q mem idle => ?_) (fun q h => ?_) fun q h => ?_
  · exact ⟨{ R with books }, _, _, (congrFun x' _).trans (ite_eq_left rfl), (congrFun y' _).trans (ite_eq_left rfl), congrArg (stamped now) alike⟩
  · rw [x', y', cuts]
    by_cases h : q = p.val
    · subst h
      simp only [ite_true]
      rw [hereG, hereL] at H M
      refine ⟨⟨fun _ h => ?_, fun w => ?_⟩, ⟨M.count, fun a x₀ was => ?_, fun a => absurd a own, fun a => absurd a own, fun a y₀ was idle => ?_, fun a gone x h => ?_, fun a x₀ was live y h => ?_, fun a => absurd a own, fun a => M.length a, fun a y₀ was idle x y h h' => ?_⟩⟩
      · cases h
        obtain ⟨_, h, C⟩ := H.copy _ rfl; cases h
        exact ⟨_, rfl, fun busy => stamped_uncut ▸ stamped_near (C.sends busy), C.fewer, fun zero => ⟨congrArg (stamped now) alike, (C.exact zero).2⟩⟩
      · obtain ⟨_, _, h, i, idle, time⟩ := H.waits w; cases h; cases i
        exact ⟨_, _, rfl, rfl, idle, time⟩
      · rcases M.other a x₀ was with no | ⟨_, h, _, t, r⟩
        · exact .inl no
        · cases h; exact .inr ⟨_, rfl, fun no => absurd st no, t, r⟩
      · obtain ⟨_, h, _⟩ := M.stays a y₀ was idle; exact ⟨_, rfl, fun no => absurd st no⟩
      · cases h; exact ⟨_, rfl, congrArg (stamped now) alike.symm⟩
      · obtain ⟨y₀, was', _, zero⟩ := M.was a x₀ was live _ rfl
        cases h; exact ⟨y₀, was', fun no => absurd st no, zero⟩
      · cases h; cases h'; exact congrArg (stamped now) alike.symm
    · simp only [h, ite_false]; exact ⟨H, M⟩
  · rw [y'] at h; dsimp only at h; split at h
    · subst q; cases h; exact .inl ⟨f, hereL, stamped_sprays⟩
    · exact .inl ⟨z, h, rfl⟩
  · obtain ⟨y, h, zero⟩ := idle
    rw [y']; refine .inr ?_
    by_cases e : q = p.val
    · subst e; cases hereL.symm.trans h; exact ⟨_, ite_eq_left rfl, zero⟩
    · exact ⟨y, (ite_eq_right e).trans h, zero⟩
  · rw [x'] at h; dsimp only at h; split at h <;> first | exact h | cases h
  · rw [y'] at h; dsimp only at h; split at h <;> first | exact h | cases h

/-- A packet without a departure time stays as it is. The worker of a host without Swift does not call the stamp. -/
theorem Twin.unstamped {node e} (T : Twin n A o g l) (here : packets g p.val = some e) (off : dated e.descriptor.kind = false)
    (one : scalar.host.TransitionState.stamp_swift_tx_ready g node p now = ok (.Ok (), x)) : Twin n A o x l ∧ packets x = packets g := by
  have S := stamp_left T.store one
  obtain ⟨_, h, x', _⟩ := S.entry; cases here.symm.trans h
  have books : Books A o x l := by
    obtain ⟨es, fs, all, a, b, known⟩ := T.books
    have more := stamp_changes T.store here one
    rw [show departs p now e.descriptor = [] by simp [departs, off]] at more
    exact ⟨_, _, all, by simpa using a.trans more, b, known⟩
  have still : stamped now e.descriptor = e.descriptor := by
    obtain ⟨⟨_, _, _, _, kind⟩, _, _⟩ := e
    cases kind <;> first | rfl | cases off
  rw [still] at x'
  have eq : packets x = packets g := by
    rw [x']; funext q; split
    · next h => subst h; exact here.symm
    · rfl
  have inv := S.store
  obtain ⟨ps, kept, rfl⟩ := S.alone
  change specOf storeView ps = packets g at eq
  have R := T.restore' (ps := ps) (ps' := l.packets) inv T.lstore (fun q H M => by rw [show SwitchArm.saved ps q = _ from congrFun S.lengths q]; exact ⟨eq ▸ H, eq ▸ M⟩) T.bare (fun q z h => .inl ⟨z, h, rfl⟩) (fun q _ idle => .inr idle)
    (fun q h => eq ▸ h) fun q h => h
  exact ⟨{ R with books }, eq⟩

/-- The call may write the header of a packet of `s`. -/
theorem Twin.may_stamp (T : Twin n A o g l) (s : Nat → Prop) (sub : ∀ p, A.stamped p → s p) : Twin n { A with stamped := s } o g l :=
  { T with
    steered := { T.steered with }
    moved := fun p =>
      have M := T.moved p
      { M with
        other := fun a x₀ was => (M.other a x₀ was).imp_right fun ⟨x, h, d, r⟩ => ⟨x, h, fun no => d (no ∘ sub p), r⟩
        stays := fun a y₀ was idle => have ⟨y, h, d⟩ := M.stays a y₀ was idle; ⟨y, h, fun no => d (no ∘ sub p)⟩
        was := fun a x₀ was live y h => have ⟨y₀, w, d, zero⟩ := M.was a x₀ was live y h; ⟨y₀, w, fun no => d (no ∘ sub p), zero⟩ } }

/-! ## The handler -/

variable {S : Bool} {parent : event.Event} {c c' : alloc.vec.Vec event.Event} {g' l' : State}

/-- The host of the worker's state has packet `q` in service. -/
def Serving (y : State) (q : Nat) : Prop := ∃ p, Serves y.hosts (some p) ∧ q = p.val

/-- The call owns no packet, and it may write the departure time into the packet that the host has in service after it. -/
def Owned.sends (y : State) : Owned := { has := fun _ => False, stamped := Serving y }

/-- What the dispatcher of a run with Swift does when the transmitter of a host is due. -/
def Started (S : Bool) (x : State) (n : Node) (parent : event.Event) (y : State) (c : alloc.vec.Vec event.Event) : Prop :=
  ∃ x₁, HostArm.step false S x n parent (alloc.vec.Vec.new _) = ok (.Ok (), x₁, c) ∧ scalar.host.TransitionState.stamp_swift_service x₁ n parent.key.time_ns = ok (.Ok (), y)

theorem whole_slot (whole : x.local_node = none) : scalar.TransitionState.local_state_slot x n = ok (.Ok (home n)) := by
  simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok]
theorem worker_slot (mine : x.local_node = some n) : scalar.TransitionState.local_state_slot x n = ok (.Ok 0#usize) := by
  unfold scalar.TransitionState.local_state_slot; rw [mine, local_slot_self]

theorem Serves.one {h : scalar.HostStore} {r r'} (S : Serves h r) (S' : Serves h r') : r = r' := by
  obtain ⟨_, _, a, x⟩ := S; obtain ⟨_, _, b, y⟩ := S'; cases a.symm.trans b; exact x.symm.trans y

theorem dated_stamped {d : Packet} : dated (stamped now d).kind = dated d.kind := by
  obtain ⟨_, _, _, _, kind⟩ := d; cases kind <;> first | rfl | (simp only [stamped, HostArm.departedAt]; first | rfl | (split <;> rfl))

/-- The dispatcher stamps the packet that its host has in service. -/
theorem service_stamps {k : Usize} {r : Option event.PayloadId} (slot : scalar.TransitionState.local_state_slot x n = ok (.Ok k)) (serves : ∀ s, scalar.HostStore.state x.hosts k = ok (some s) → s.in_service = r)
    (run : scalar.host.TransitionState.stamp_swift_service x n now = ok (.Ok (), y)) :
    match r with | none => y = x | some p => scalar.host.TransitionState.stamp_swift_tx_ready x n.id p now = ok (.Ok (), y) := by
  unfold scalar.host.TransitionState.stamp_swift_service scalar.TransitionState.host_state at run
  simp only [slot, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨s | _, state, run⟩ := bound run
  swap
  · cases same run
  obtain ⟨_ | s, state, found⟩ := bound state
  · simp [core.option.Option.ok_or] at found
  simp only [core.option.Option.ok_or] at found
  cases same found
  have is := serves _ state
  dsimp only at run
  rw [is] at run
  cases r with
  | none => cases same run; rfl
  | some p => exact run

/-- The serial state of the host has the same packet in service. -/
theorem Twin.serving {r} (T : Twin n A o g l) (S : Serves l.hosts r) : ∃ s, (HostArm.states g.hosts)[(home n).val]? = some s ∧ s.in_service = r := by
  obtain ⟨t, i, seat, is⟩ := S
  have there := T.hosts.mine _ seat
  simp only [seats, Option.bind_eq_some_iff] at there
  obtain ⟨s, at', there⟩ := there
  obtain ⟨_, _, there⟩ := Option.map_eq_some_iff.mp there
  exact ⟨s, at', (congrArg (fun x : Host => x.1.in_service) there).trans is⟩

/-- Both states of the host have the same packet in service, also after the serial engine has handed over blocks of SACK (`x`). -/
theorem Twin.service {r} (T : Twin n A o g l) (S : Serves l.hosts r) (R : Rowed g x) :
    (∀ s, scalar.HostStore.state x.hosts (home n) = ok (some s) → s.in_service = r) ∧ ∀ s, scalar.HostStore.state l.hosts 0#usize = ok (some s) → s.in_service = r := by
  constructor
  · intro s at'
    obtain ⟨s₀, t, before, rfl⟩ := R.rows _ s (state_found at')
    obtain ⟨_, there, is⟩ := T.serving S
    cases there.symm.trans before; exact is
  · obtain ⟨t, i, seat, is⟩ := S
    intro s y
    have here := T.level.symm.trans (state_found y)
    rw [seat] at here
    cases here; exact is

/-- **The stamp of a packet that leaves goes the same way before the handover.** It does not change which packet brings blocks. -/
theorem Handing.stamp {before : alloc.vec.Vec event.Event} {z y y' : State} {node p now} (whole : z.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf z.packets)
    (H : Handing n parent before c z y) (run : scalar.host.TransitionState.stamp_swift_tx_ready y node p now = ok (.Ok (), y')) :
    ∃ z', scalar.host.TransitionState.stamp_swift_tx_ready z node p now = ok (.Ok (), z') ∧ Handing n parent before c z' y' := by
  have R := (H.handed whole).rowed
  have table : y.packets = z.packets := by rw [R.rest]
  have left := stamp_left (table ▸ store) run
  have bears : ∀ q, Bears y' q ↔ Bears y q := fun q => by
    obtain ⟨x, here, all, _⟩ := left.entry
    unfold Bears
    rw [all]
    dsimp only
    by_cases h : q.val = p.val
    · rw [if_pos h, h, here]
      simp only [Option.some.injEq, exists_eq_left']
      rcases x with ⟨⟨_, _, _, _, kind⟩, _, _⟩
      cases kind <;> first | exact Iff.rfl | (dsimp only [stamped, HostArm.departedAt]; split <;> exact Iff.rfl)
    · rw [if_neg h]
  obtain ⟨new, is, homes, all⟩ := H
  obtain ⟨ps, os, eq, before'⟩ := stamp_apart (R.rest ▸ run)
  have L : ∀ x : State, Later (fun _ s => s) (fun _ s => s) ps os x { x with packets := ps, observed_packets := os } := fun x =>
    ⟨rfl, (List.mapIdx_eq_iff.mpr fun i => by simp).symm, rfl, (List.mapIdx_eq_iff.mpr fun i => by simp).symm⟩
  have hq : HostQuiet fun _ s => s := fun _ _ => ⟨rfl, fun _ => rfl⟩
  have wq : PortQuiet fun _ s => s := fun _ s q b p at' is => ⟨q, b, p, at', is, rfl, fun _ => rfl⟩
  have eq : y' = { y with packets := ps, observed_packets := os } := eq.trans (congrArg (fun y : State => { y with packets := ps, observed_packets := os }) R.rest.symm)
  refine ⟨_, before', new, is, homes, ?_⟩
  rcases all with ⟨same', all⟩ | ⟨e, mem, kind, b, sole, row, z₁, t, M⟩
  · exact .inl ⟨eq.trans (by rw [same']), fun e mem k b => all e mem k ((bears _).mp b)⟩
  obtain ⟨z₁', take, L₁⟩ := (L z).take hq wq M.take
  obtain ⟨y'', put, L₂⟩ := L₁.put hq wq M.put
  refine .inr ⟨e, mem, kind, (bears _).mpr b, fun e' m k b => sole e' m k ((bears _).mp b), row, z₁', t, ?_, M.target, ?_, take, ?_⟩
  · rw [eq]; exact M.listed
  · have found := M.found
    unfold scalar.TransitionState.node at found ⊢
    rw [L₁.rest]; exact found
  · rw [put, eq, L₂.unique (L y)]

/-- Both engines start the same packet. It waited at the host, or the host has built it, and both tables have it with the same header. -/
theorem start_agree (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l))
    (dry : ∀ p, SwitchArm.saved g.packets p = 0#u32) (steered : S = true → DispatchProof.Completion.Steered g) {x₁ y₁ : State}
    (one : HostArm.step false S g n parent (alloc.vec.Vec.new _) = ok (.Ok (), x₁, c)) (two : HostArm.step false S l n parent (alloc.vec.Vec.new _) = ok (.Ok (), y₁, c')) :
    c = c' ∧ ∃ z, Handing n parent (alloc.vec.Vec.new _) c z x₁ ∧ Twin n nothing (g, l) z y₁ ∧ ∃ r, Serves y₁.hosts r ∧ ∀ p, r = some p → (p.val ∈ waiting l ∨ packets g p.val = none ∧ packets l p.val = none) ∧
      ∃ x y, packets z p.val = some x ∧ packets y₁ p.val = some y ∧ x.descriptor = y.descriptor := by
  unfold HostArm.step at one two
  obtain ⟨⟨r, _, _, _⟩, one, eq⟩ := bound one; cases same eq
  obtain ⟨⟨r, _, _, _⟩, two, eq⟩ := bound two; cases same eq
  obtain ⟨z, over, T, eq, -, r, serves, way⟩ := host_start_same (P.twin nothing fun _ h => h.elim) host (fun _ => id) dry once roots ⟨rfl, rfl⟩ ready steered .off one two
  refine ⟨eq, z, over, T, r, serves, fun p is => ?_⟩
  obtain ⟨here, from'⟩ := way p is
  obtain ⟨y, h'⟩ := Option.ne_none_iff_exists'.mp here
  obtain ⟨x, h, _⟩ := (T.held p.val).copy y h'
  have M := T.moved p.val
  refine ⟨from', x, y, h, h', ?_⟩
  rcases from' with wait | ⟨new, _⟩
  · obtain ⟨x₀, y₀, was', was, idle, _⟩ := (P.held p.val).waits wait
    obtain ⟨_, e, C⟩ := (P.held p.val).copy y₀ was
    cases was'.symm.trans e
    obtain ⟨_, e, d, _⟩ := (M.other id x₀ was').resolve_left fun no => no.1.elim
    cases h.symm.trans e
    obtain ⟨_, e, d'⟩ := M.stays id y₀ was idle
    cases h'.symm.trans e
    exact (d id).trans ((C.exact idle).1.trans (d' id).symm)
  · obtain ⟨_, e, d⟩ := M.comes id new x h
    cases h'.symm.trans e; exact d.symm

/-- **A host starts to send a packet in a run with Swift**, and its worker writes the departure time as well. The packet that leaves waited
    at the host when the call began, or the host has built it. Both tables have it with the same header. -/
theorem swift_start_same (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l))
    (dry : ∀ p, SwitchArm.saved g.packets p = 0#u32) (steered : S = true → DispatchProof.Completion.Steered g)
    (serial : Started S g n parent g' c) (local' : Started S l n parent l' c') :
    c = c' ∧ ∃ z, Handing n parent (alloc.vec.Vec.new _) c z g' ∧ Twin n (.sends l') (g, l) z l' ∧ ∀ q, Serving l' q → (q ∈ waiting l ∨ packets g q = none ∧ packets l q = none) ∧
      ∃ x y, packets z q = some x ∧ packets l' q = some y ∧ y.descriptor = x.descriptor := by
  obtain ⟨x₁, one, more⟩ := serial
  obtain ⟨y₁, two, more'⟩ := local'
  obtain ⟨rfl, z, over, T, r, serves, leaves⟩ := start_agree P host once roots ready dry steered one two
  have more := service_stamps (whole_slot (by rw [(over.handed T.whole).rowed.rest]; exact T.whole)) (T.service serves (over.handed T.whole).rowed).1 more
  have more' := service_stamps (worker_slot T.mine) (T.service serves (over.handed T.whole).rowed).2 more'
  cases r with
  | none =>
    dsimp only at more more'
    subst more more'
    exact ⟨rfl, z, over, T.may_stamp _ fun _ h => h.elim, fun q ⟨p, S, _⟩ => nomatch serves.one S⟩
  | some p =>
    obtain ⟨from', x, y, hereG, hereL, alike⟩ := leaves p rfl
    obtain ⟨z', more, over⟩ := over.stamp T.whole T.store more
    have there : Serves l'.hosts (some p) := by obtain ⟨_, _, rfl⟩ := (stamp_left T.lstore more').alone; exact serves
    obtain ⟨T, x, y, hereG, hereL, alike⟩ := (T.may_stamp (Serving l') fun _ h => h.elim).stamp ⟨p, there, rfl⟩ id hereG hereL alike more more'
    refine ⟨rfl, z', over, T, fun q ⟨p', S, eq⟩ => ?_⟩
    cases there.one S; subst eq
    exact ⟨from', x, y, hereG, hereL, alike.symm⟩

/-- **The worker of a host without Swift does not call the stamp.** `plain`: the packet that leaves there is not one of Swift. -/
theorem plain_start_same (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (roots : Roots g.image n l.hosts) (ready : Ready n nothing (g, l))
    (dry : ∀ p, SwitchArm.saved g.packets p = 0#u32) (steered : S = true → DispatchProof.Completion.Steered g)
    (plain : ∀ s p, (HostArm.states g'.hosts)[(home n).val]? = some s → s.in_service = some p → ∀ x, packets g' p.val = some x → dated x.descriptor.kind = false)
    (serial : Started S g n parent g' c) (local' : HostArm.step false S l n parent (alloc.vec.Vec.new _) = ok (.Ok (), l', c')) :
    c = c' ∧ ∃ z, Handing n parent (alloc.vec.Vec.new _) c z g' ∧ Twin n nothing (g, l) z l' ∧ ∀ q, Serving l' q → (q ∈ waiting l ∨ packets g q = none ∧ packets l q = none) ∧
      ∃ x y, packets z q = some x ∧ packets l' q = some y ∧ y.descriptor = x.descriptor := by
  obtain ⟨x₁, one, more⟩ := serial
  obtain ⟨rfl, z, over, T, r, serves, leaves⟩ := start_agree P host once roots ready dry steered one local'
  have more := service_stamps (whole_slot (by rw [(over.handed T.whole).rowed.rest]; exact T.whole)) (T.service serves (over.handed T.whole).rowed).1 more
  cases r with
  | none => dsimp only at more; subst more; exact ⟨rfl, z, over, T, fun q ⟨p, S, _⟩ => nomatch serves.one S⟩
  | some p =>
    obtain ⟨from', x, y, hereG, hereL, alike⟩ := leaves p rfl
    obtain ⟨z', more, over⟩ := over.stamp T.whole T.store more
    obtain ⟨_, h, now', _⟩ := (stamp_left T.store more).entry
    cases hereG.symm.trans h
    have off : dated (stamped parent.key.time_ns x.descriptor).kind = false := by
      obtain ⟨s, at', is⟩ := T.serving serves
      obtain ⟨_, _, rfl⟩ := (stamp_left T.store more).alone
      obtain ⟨t, there⟩ := (over.handed (by exact T.whole)).rowed.host at'
      exact plain _ p there is _ (by rw [(over.handed (by exact T.whole)).rowed.rest]; exact (congrFun now' _).trans (ite_eq_left rfl))
    obtain ⟨T, still⟩ := T.unstamped hereG (dated_stamped.symm.trans off) more
    refine ⟨rfl, z', over, T, fun q ⟨p', S, eq⟩ => ?_⟩
    cases serves.one S; subst eq
    exact ⟨from', x, y, still ▸ hereG, hereL, alike.symm⟩

end LocalProof
