import Proof.Local.State

/-! # Writing one header at the start of service

Both engines write the same header. Each keeps its own count of transmissions,
saved lengths and path choices. The observation rule depends on the protocol. -/

namespace LocalProof

open Aeneas Aeneas.Std RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open StoreProof (StoreInv payloadOf specOf storeView)

variable {n : Node} {A : Owned} {o : State × State} {g l x y : State} {p : event.PayloadId}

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

/-- Just one entry changes, together with its possible retained copy. -/
structure HeaderWrite (write : Packet → Packet) (p : Nat) (e : Entry) (x y : State) : Prop where
  alone : ∃ ps observed, y = { x with packets := ps, observed_packets := observed }
  store : StoreInv payloadOf y.packets
  lengths : SwitchArm.saved y.packets = SwitchArm.saved x.packets
  table : packets y = fun q => if q = p then some { e with descriptor := write e.descriptor } else packets x q

theorem Twin.write_header {write : Packet → Packet} {e f} (T : Twin n A o g l)
    (near : ∀ {a b}, Near a b → Near (write a) (write b))
    (uncuts : ∀ {s d}, uncut s (write d) = write (uncut s d))
    (steers : ∀ {net d}, HostArm.sprays net (write d) = HostArm.sprays net d ∧
      SwitchArm.ordinaryReply net (write d) = SwitchArm.ordinaryReply net d)
    (st : A.stamped p.val) (own : ¬A p.val) (hereG : packets g p.val = some e) (hereL : packets l p.val = some f)
    (alike : e.descriptor = f.descriptor)
    (S : HeaderWrite write p.val e g x) (S' : HeaderWrite write p.val f l y) (books : Books A o x y) :
    Twin n A o x y ∧ ∃ e f, packets x p.val = some e ∧ packets y p.val = some f ∧ e.descriptor = f.descriptor := by
  have x' := S.table; have y' := S'.table
  have inv := S.store; have inv' := S'.store
  obtain ⟨ps, kept, rfl⟩ := S.alone
  obtain ⟨ps', kept', rfl⟩ := S'.alone
  change specOf storeView ps = _ at x'
  change specOf storeView ps' = _ at y'
  have cuts : ∀ q, SwitchArm.saved ps q = SwitchArm.saved g.packets q := congrFun S.lengths
  have R := T.restore' inv inv' (fun q H M => ?_) (fun q => (congrFun S'.lengths q).trans (T.bare q)) (fun q z h => ?_) (fun q mem idle => ?_) (fun q h => ?_) fun q h => ?_
  · exact ⟨{ R with books }, _, _, (congrFun x' _).trans (ite_eq_left rfl), (congrFun y' _).trans (ite_eq_left rfl), congrArg write alike⟩
  · rw [x', y', cuts]
    by_cases h : q = p.val
    · subst h
      simp only [ite_true]
      rw [hereG, hereL] at H M
      refine ⟨⟨fun _ h => ?_, fun w => ?_⟩, ⟨M.count, fun a x₀ was => ?_, fun a => absurd a own, fun a => absurd a own, fun a y₀ was idle => ?_, fun a gone x h => ?_, fun a x₀ was live y h => ?_, fun a => absurd a own, fun a => M.length a, fun a y₀ was idle x y h h' => ?_⟩⟩
      · cases h
        obtain ⟨_, h, C⟩ := H.copy _ rfl; cases h
        exact ⟨_, rfl, fun busy => uncuts ▸ near (C.sends busy), C.fewer, fun zero => ⟨congrArg write alike, (C.exact zero).2⟩⟩
      · obtain ⟨_, _, h, i, idle, time⟩ := H.waits w; cases h; cases i
        exact ⟨_, _, rfl, rfl, idle, time⟩
      · rcases M.other a x₀ was with no | ⟨_, h, _, t, r⟩
        · exact .inl no
        · cases h; exact .inr ⟨_, rfl, fun no => absurd st no, t, r⟩
      · obtain ⟨_, h, _⟩ := M.stays a y₀ was idle; exact ⟨_, rfl, fun no => absurd st no⟩
      · cases h; exact ⟨_, rfl, congrArg write alike.symm⟩
      · obtain ⟨y₀, was', _, zero⟩ := M.was a x₀ was live _ rfl
        cases h; exact ⟨y₀, was', fun no => absurd st no, zero⟩
      · cases h; cases h'; exact congrArg write alike.symm
    · simp only [h, ite_false]; exact ⟨H, M⟩
  · rw [y'] at h; dsimp only at h; split at h
    · subst q; cases h; exact .inl ⟨f, hereL, steers.1, steers.2, id⟩
    · exact .inl ⟨z, h, rfl, rfl, id⟩
  · obtain ⟨y, h, zero⟩ := idle
    rw [y']; refine .inr ?_
    by_cases e : q = p.val
    · subst e; cases hereL.symm.trans h; exact ⟨_, ite_eq_left rfl, zero⟩
    · exact ⟨y, (ite_eq_right e).trans h, zero⟩
  · rw [x'] at h; dsimp only at h; split at h <;> first | exact h | cases h
  · rw [y'] at h; dsimp only at h; split at h <;> first | exact h | cases h

end LocalProof
