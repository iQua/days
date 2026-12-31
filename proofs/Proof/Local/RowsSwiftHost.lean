import Proof.Local.RowsDispatch

/-! # Swift scale table reads, transmit stamps, timers and arrivals -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (tabled swiftTables)
open scalar.TransitionState scalar.host.TransitionState scalar.host.timeout.TransitionState

variable {S : Bool} {R : Owed} {g k : State} {n : Node} {parent : event.Event}
  {p : Packet} {children : alloc.vec.Vec event.Event}

/-- The form of the host store includes every precomputed Swift table. -/
@[agree] theorem swift_lookup {hs ks} {slot pos : Usize} {f : Nat → ReplyDebts} (H : FilterHosts f hs ks) :
    Follow (Calls Eq) (scalar.HostStore.swift_table hs slot pos) (scalar.HostStore.swift_table ks slot pos) := by
  have form : tabled hs = tabled ks := congrArg Prod.snd H.laid.symm
  suffices scalar.HostStore.swift_table hs slot pos = scalar.HostStore.swift_table ks slot pos from
    fun x run _ => ⟨x, this.symm.trans run, rfl⟩
  have eq {T : Type} {v w : alloc.vec.Vec T} (same : v.val = w.val) : v = w := by
    apply alloc.vec.Vec.ext
    exact same
  cases hs <;> cases ks <;>
    simp only [tabled, swiftTables, Prod.mk.injEq, Option.some.injEq, List.cons.injEq,
      and_true, reduceCtorEq, and_false] at form <;>
    first
    | rfl
    | exact form.1.elim
    | rw [scalar.HostStore.swift_table, scalar.HostStore.swift_table, eq form.2]
    | simp only [scalar.HostStore.swift_table, form.2]

@[agree] theorem swift_scale {pos sender} (O : Owing R g k) :
    Follow (Tries Eq)
      (swift_scale_table g n pos sender) (swift_scale_table k n pos sender) := by
  unfold swift_scale_table
  walk

@[agree] theorem swift_stamp {node payload now} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y)
      (stamp_swift_tx_ready g node payload now) (stamp_swift_tx_ready k node payload now) := by
  unfold stamp_swift_tx_ready
  walk

@[agree] theorem swift_stamp_service {now} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y)
      (stamp_swift_service g n now) (stamp_swift_service k n now) := by
  unfold stamp_swift_service
  walk

/-- Swift reads the receiver vector directly. Expose its presence on both sides,
    retaining only the filter on the adjacent Falcon table. -/
private inductive SwiftEntries (F : Nat → ReplyDebts) (hs ks : scalar.HostStore) (i : Usize) : Lent → Lent → Prop
  | empty {b y} : SwiftEntries F hs ks i (none, b) y
  | absent {s : image.HostState} {j b y} :
      SwiftEntries F hs ks i (some ({ s with swift_receivers := none }, j), b) y
  | present {s : image.HostState} {j b c} {r : image.SwiftHostReceivers} :
      HostLoan hs ks i { s with swift_receivers := some r } j b c → FilterHosts F hs ks →
      Holding (F i.val false) (HostArm.optionsOf s.tcp_receivers) →
      Holding (F i.val true) (HostArm.bitmapsOf (some r)) →
      SwiftEntries F hs ks i (some ({ s with swift_receivers := some r }, j), b)
        (some ({ s with tcp_receivers := lessReceivers (F i.val false) s.tcp_receivers, swift_receivers := some { r with falcon := r.falcon.map (lessFalcon (F i.val true)) } }, j), c)

private theorem enter_swift {F : Nat → ReplyDebts} {hs ks : scalar.HostStore} {i : Usize} (H : FilterHosts F hs ks) :
    Follow (Calls (SwiftEntries F hs ks i)) (scalar.HostStore.entry_mut hs i) (scalar.HostStore.entry_mut ks i) := by
  intro a read good
  obtain ⟨y, read', h⟩ := enter H _ read good
  refine ⟨y, read', ?_⟩
  cases h with
  | missing => exact .empty
  | @someRow s j b c L store tcp bits =>
    cases eq : s.swift_receivers with
    | none =>
      rw [show s = { s with swift_receivers := none } by rw [← eq]]
      exact .absent (s := s)
    | some r =>
      have given : HostLoan hs ks i { s with swift_receivers := some r } j b c := by rw [← eq]; exact L
      rw [eq] at bits
      have pair := SwiftEntries.present (s := s) (r := r) given store tcp bits
      rw [show s = { s with swift_receivers := some r } by rw [← eq]]
      exact pair

private theorem bits_new (r : image.SwiftHostReceivers) (rows : Slice image.SwiftReceiverState) :
    HostArm.bitmapsOf (some { r with receivers := rows }) = HostArm.bitmapsOf (some r) := by
  rcases r with ⟨_, _ | _⟩ <;> rfl

@[agree] theorem swift_drain_step {flow recd} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (swift_drain g n parent flow recd children) (swift_drain k n parent flow recd children) := by
  have := @enter_swift
  unfold swift_drain
  walk <;> exact bits_new _ _

@[agree] theorem swift_drain_timer (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (host_swift_drain_timer g n parent p children) (host_swift_drain_timer k n parent p children) := by
  unfold host_swift_drain_timer
  walk

@[agree] theorem swift_expiry {recd} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (swift_expire g n parent recd children) (swift_expire k n parent recd children) := by
  unfold swift_expire
  walk

@[agree] theorem swift_timeout (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (host_swift_timeout g n parent children) (host_swift_timeout k n parent children) := by
  unfold host_swift_timeout
  walk

set_option maxHeartbeats 800000 in
@[agree] theorem swift_data {header} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (host_swift_data_arrival S g n parent p header children) (host_swift_data_arrival S k n parent p header children) := by
  have := @enter_swift
  unfold host_swift_data_arrival
  walk <;> exact bits_new _ _

set_option maxHeartbeats 800000 in
@[agree] theorem swift_feedback {kind header} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (host_swift_feedback_arrival S g n parent p kind header children) (host_swift_feedback_arrival S k n parent p kind header children) := by
  unfold host_swift_feedback_arrival
  walk

end LocalProof.Rows
