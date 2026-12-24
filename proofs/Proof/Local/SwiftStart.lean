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

/-- The packets that carry the time of their departure. -/
def dated : image.PacketKind → Bool
  | .SwiftData _ | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ => true
  | _ => false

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
  rw [HostArm.forward_kind, HostArm.forward_kind, (HostArm.stamped_alike now d).kind, (HostArm.stamped_alike now d).flow]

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
  have R := T.restore' inv inv' (fun q H M => ?_) (fun q z h => ?_) (fun q mem idle => ?_) (fun q h => ?_) fun q h => ?_
  · exact ⟨{ R with books }, _, _, (congrFun x' _).trans (ite_eq_left rfl), (congrFun y' _).trans (ite_eq_left rfl), congrArg (stamped now) alike⟩
  · rw [x', y']
    by_cases h : q = p.val
    · subst h
      simp only [ite_true]
      rw [hereG, hereL] at H M
      refine ⟨⟨fun _ h => ?_, fun w => ?_⟩, ⟨M.count, fun a x₀ was => ?_, fun a => absurd a own, fun a => absurd a own, fun a y₀ was idle => ?_, fun a gone x h => ?_, fun a x₀ was live y h => ?_⟩⟩
      · cases h
        obtain ⟨_, h, C⟩ := H.copy _ rfl; cases h
        exact ⟨_, rfl, stamped_near C.near, C.fewer, fun zero => ⟨congrArg (stamped now) alike, (C.exact zero).2⟩⟩
      · obtain ⟨_, _, h, i, idle, time⟩ := H.waits w; cases h; cases i
        exact ⟨_, _, rfl, rfl, idle, time⟩
      · rcases M.other a x₀ was with no | ⟨_, h, _, t, r⟩
        · exact .inl no
        · cases h; exact .inr ⟨_, rfl, fun no => absurd st no, t, r⟩
      · obtain ⟨_, h, _⟩ := M.stays a y₀ was idle; exact ⟨_, rfl, fun no => absurd st no⟩
      · cases h; exact ⟨_, rfl, congrArg (stamped now) alike.symm⟩
      · obtain ⟨y₀, was', _, zero⟩ := M.was a x₀ was live _ rfl
        cases h; exact ⟨y₀, was', fun no => absurd st no, zero⟩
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
  have R := T.restore' (ps := ps) (ps' := l.packets) inv T.lstore (fun q H M => ⟨eq ▸ H, eq ▸ M⟩) (fun q z h => .inl ⟨z, h, rfl⟩) (fun q _ idle => .inr idle)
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

variable {parent : event.Event} {c c' : alloc.vec.Vec event.Event} {g' l' : State}

/-- The packet of the first event that a call schedules. At the transmitter of a host it is the packet that leaves. -/
def Leaves (c : alloc.vec.Vec event.Event) (q : Nat) : Prop := ∃ e, c.val.head? = some e ∧ q = e.payload.val

/-- The call owns no packet, and it may write the departure time into the packet that leaves. -/
def Owned.sends (c : alloc.vec.Vec event.Event) : Owned := { has := fun _ => False, stamped := Leaves c }

/-- What the dispatcher of a run with Swift does when the transmitter of a host is due. -/
def Started (x : State) (n : Node) (parent : event.Event) (y : State) (c : alloc.vec.Vec event.Event) : Prop :=
  ∃ x₁, HostArm.step false false x n parent (alloc.vec.Vec.new _) = ok (.Ok (), x₁, c) ∧ match c.val.head? with
    | none => y = x₁
    | some e => scalar.host.TransitionState.stamp_swift_tx_ready x₁ n.id e.payload parent.key.time_ns = ok (.Ok (), y)

/-- Both engines start the same packet. It waited at the host, and both tables still have it with the same header. -/
theorem start_agree (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (ready : Ready n nothing (g, l)) {x₁ y₁ : State}
    (one : HostArm.step false false g n parent (alloc.vec.Vec.new _) = ok (.Ok (), x₁, c)) (two : HostArm.step false false l n parent (alloc.vec.Vec.new _) = ok (.Ok (), y₁, c')) :
    c = c' ∧ Twin n nothing (g, l) x₁ y₁ ∧ ∀ q, Leaves c q → q ∈ waiting l ∧
      ∃ x y, packets x₁ q = some x ∧ packets y₁ q = some y ∧ x.descriptor = y.descriptor := by
  unfold HostArm.step at one two
  obtain ⟨⟨r, _, _, _⟩, one, eq⟩ := bound one; cases same eq
  obtain ⟨⟨r, _, _, _⟩, two, eq⟩ := bound two; cases same eq
  obtain ⟨T, e, picks⟩ := host_tx_ready_agree (P.twin nothing fun _ h => h.elim) host (fun _ => id) once ⟨rfl, rfl⟩ ready _ _ one two _ _ rfl rfl
  obtain rfl := congrArg Prod.fst e
  refine ⟨rfl, T, fun q ⟨e, first, eq⟩ => ?_⟩
  subst eq
  obtain ⟨-, wait, y₀, was, idle⟩ := (picks e (by simpa [List.head?_eq_getElem?] using first)).resolve_left (by rw [host]; nofun)
  obtain ⟨x₀, was', C⟩ := (P.held e.payload.val).copy y₀ was
  have M := T.moved e.payload.val
  obtain ⟨x, h, d, _⟩ := (M.other id x₀ was').resolve_left fun no => no.1.elim
  obtain ⟨y, h', d'⟩ := M.stays id y₀ was idle
  exact ⟨wait, x, y, h, h', (d id).trans ((C.exact idle).1.trans (d' id).symm)⟩

/-- **A host starts to send a packet in a run with Swift**, and its worker writes the departure time as well. The packet that leaves waited
    at the host when the call began, and both tables still have it with the same header. -/
theorem swift_start_same (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (ready : Ready n nothing (g, l))
    (serial : Started g n parent g' c) (local' : Started l n parent l' c') :
    c = c' ∧ Twin n (.sends c) (g, l) g' l' ∧ ∀ q, Leaves c q → q ∈ waiting l ∧
      ∃ x y, packets g' q = some x ∧ packets l' q = some y ∧ y.descriptor = x.descriptor := by
  obtain ⟨x₁, one, more⟩ := serial
  obtain ⟨y₁, two, more'⟩ := local'
  obtain ⟨rfl, T, leaves⟩ := start_agree P host once ready one two
  have T := T.may_stamp (Leaves c) fun _ h => h.elim
  cases first : c.val.head? with
  | none =>
    simp only [first] at more more'
    subst more more'
    exact ⟨rfl, T, fun q ⟨_, h, _⟩ => nomatch first.symm.trans h⟩
  | some e =>
    simp only [first] at more more'
    obtain ⟨wait, x, y, hereG, hereL, alike⟩ := leaves e.payload.val ⟨e, first, rfl⟩
    obtain ⟨T, x, y, hereG, hereL, alike⟩ := T.stamp ⟨e, first, rfl⟩ id hereG hereL alike more more'
    refine ⟨rfl, T, fun q ⟨e', h, eq⟩ => ?_⟩
    cases first.symm.trans h; subst eq
    exact ⟨wait, x, y, hereG, hereL, alike.symm⟩

/-- **The worker of a host without Swift does not call the stamp.** `plain`: the packet that leaves there is not one of Swift. -/
theorem plain_start_same (P : Part n g l) (host : n.kind = .Host) (once : (waiting l).Nodup) (ready : Ready n nothing (g, l))
    (plain : ∀ q, Leaves c q → ∀ x, packets g q = some x → dated x.descriptor.kind = false)
    (serial : Started g n parent g' c) (local' : HostArm.step false false l n parent (alloc.vec.Vec.new _) = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n nothing (g, l) g' l' ∧ ∀ q, Leaves c q → q ∈ waiting l ∧ ∃ x y, packets g' q = some x ∧ packets l' q = some y ∧ y.descriptor = x.descriptor := by
  obtain ⟨x₁, one, more⟩ := serial
  obtain ⟨rfl, T, leaves⟩ := start_agree P host once ready one local'
  cases first : c.val.head? with
  | none => simp only [first] at more; subst more; exact ⟨rfl, T, fun q ⟨_, h, _⟩ => nomatch first.symm.trans h⟩
  | some e =>
    simp only [first] at more
    obtain ⟨wait, x, y, hereG, hereL, alike⟩ := leaves e.payload.val ⟨e, first, rfl⟩
    obtain ⟨x₀, _, was, _⟩ := (P.held _).waits wait
    obtain ⟨_, h, d, _⟩ := ((T.moved e.payload.val).other id x₀ was).resolve_left fun no => no.1.elim
    cases hereG.symm.trans h
    obtain ⟨T, still⟩ := T.unstamped hereG (by rw [d id]; exact plain _ ⟨e, first, rfl⟩ _ was) more
    refine ⟨rfl, T, fun q ⟨e', h, eq⟩ => ?_⟩
    cases first.symm.trans h; subst eq
    exact ⟨wait, x, y, still ▸ hereG, hereL, alike.symm⟩

end LocalProof
