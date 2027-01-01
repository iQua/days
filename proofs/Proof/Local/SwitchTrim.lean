import Proof.Local.Waits
import Proof.Dispatch.TrimStep

/-! # A switch cuts a packet that arrives

A port that trims decides before the common step of an arrival, and a cut packet joins the headers of the port. The serial engine saves the
length of the packet if the switch upstream still transmits it. A worker never does: the copy that arrives came in a message, so nobody
here transmits it. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets saved)
open DispatchProof.Completion (bound same waitingPackets high pfcOf)
open StoreProof (StoreInv payloadOf specOf storeView)

variable {n : Node} {A : Owned} {o : State × State} {g l : State}

/-- The length of a packet that a switch may cut fits into the field where the serial engine saves it, and it is not zero. A switch cuts the data packets of
    the pairs with selective recovery. -/
def Small (net : image.SimulationImage) (d : Packet) : Prop :=
  ∀ h, d.kind = .RoceData h → DispatchProof.SwitchArrive.selective net d = true → 0 < d.size_bytes.val ∧ d.size_bytes.val < 2 ^ 32

/-- The header that a switch makes of a data packet. -/
@[reducible] def headed (d : Packet) (size : U64) (h : image.RoceTrimmedHeader) : Packet := { d with size_bytes := size, kind := .RoceTrimmed h }
@[reducible] def shortened (e : Entry) (size : U64) (h : image.RoceTrimmedHeader) : Entry := { e with descriptor := headed e.descriptor size h }

/-- The saved length gives the whole packet back. -/
theorem uncut_headed {d : Packet} {size : U64} {data : image.RoceDataHeader} {last : Bool} (kind : d.kind = .RoceData data) (small : 0 < d.size_bytes.val ∧ d.size_bytes.val < 2 ^ 32) :
    uncut (UScalar.cast .U32 d.size_bytes) (headed d size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩) = d := by
  have ⟨some', fits⟩ := small
  have back : UScalar.cast .U64 (UScalar.cast .U32 d.size_bytes) = d.size_bytes := UScalar.eq_of_val_eq (by
    rw [UScalar.cast_val_eq, UScalar.cast_val_eq]
    have := d.size_bytes.hBounds
    simp only [UScalarTy.numBits] at *
    omega)
  have ne : (UScalar.cast .U32 d.size_bytes : U32) ≠ 0#u32 := fun h => by
    rw [h] at back
    have := congrArg UScalar.val back
    simp at this; omega
  obtain ⟨id, flow, size', ecn, k⟩ := d
  cases kind
  simp only [uncut, headed, ne, ite_false]
  exact congrArg (fun s => (⟨id, flow, s, ecn, .RoceData data⟩ : Packet)) back

/-- Both engines cut a packet that arrived. The serial one saves the length while the switch upstream transmits it. -/
theorem cut_cell {owned st en w : Prop} {s₀ s s' : U32} {a₀ b₀ : Option Entry} {x y : Entry} {data : image.RoceDataHeader} {size : U64} {last : Bool}
    (H : Held w s (some x) (some y)) (M : Moved owned st en s₀ s a₀ b₀ (some x) (some y)) (mine : owned) (out : ¬w)
    (kind : x.descriptor.kind = .RoceData data) (small : 0 < x.descriptor.size_bytes.val ∧ x.descriptor.size_bytes.val < 2 ^ 32)
    (now : x.resident.transmitters ≠ 0 → s' = UScalar.cast .U32 x.descriptor.size_bytes) :
    let h := ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩
    Held w s' (some (shortened x size h)) (some (shortened y size h)) ∧ Moved owned st en s₀ s' a₀ b₀ (some (shortened x size h)) (some (shortened y size h)) := by
  intro h
  have idle := M.idle mine y rfl
  have count := M.count
  obtain ⟨_, eq, C⟩ := H.copy y rfl
  cases eq
  have ⟨equal, alive⟩ := C.exact idle
  refine ⟨⟨fun _ e => ?_, fun h => (out h).elim⟩, count, fun h => (h mine).elim, fun _ x₀ e => ?_, fun _ _ e => ?_, fun h => (h mine).elim, fun h => (h mine).elim,
    fun h => (h mine).elim, fun _ _ _ _ _ => nofun, fun h => (h mine).elim, fun h => (h mine).elim⟩
  · cases e
    exact ⟨_, rfl, fun z => absurd idle z, C.fewer, fun _ => ⟨by simp only [equal], alive⟩⟩
  · by_cases busy : x.resident.transmitters = 0
    · left; simp only [sent, Option.elim_some, idle, busy] at count ⊢; omega
    · refine (M.mine mine x₀ e).imp_right ?_
      rintro ⟨_, eq, near⟩
      cases eq
      refine ⟨_, rfl, ?_⟩
      rw [now busy, uncut_headed kind small]
      have plain : uncut s x.descriptor = x.descriptor := by unfold uncut; rw [kind]
      rwa [plain] at near
  · cases e; exact idle

/-- The two loans of a packet from the tables. -/
inductive Loan (ps ps' : Packets) (p : event.PayloadId) :
    Option scalar.ResidentPacket × (Option scalar.ResidentPacket → Packets) → Option scalar.ResidentPacket × (Option scalar.ResidentPacket → Packets) → Prop
  | both {r r' back back'} : packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p = ok (some r, back) →
      packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps' p = ok (some r', back') →
      Loan ps ps' p (some r, back) (some r', back')
  | left {b y} : Loan ps ps' p (none, b) y
  | right {b x} : Loan ps ps' p x (none, b)

@[agree] theorem loan_agree {ps ps' : Packets} {p} (_ : Twin n A o g l) (_ : g.packets = ps) (_ : l.packets = ps') :
    Agree (Loan ps ps' p) (packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p)
      (packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps' p) := by
  rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ x y
  exacts [.left, .left, .right, .both x y]

/-- One loan of a packet and its return. -/
theorem loaned {ps : Packets} (inv : StoreInv payloadOf ps) {p : event.PayloadId} {r back}
    (lend : packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p = ok (some r, back)) :
    storeView ps p.val = some r ∧ ∀ v : scalar.ResidentPacket, v.descriptor.id = p → StoreInv payloadOf (back (some v)) ∧ storeView (back (some v)) = (storeView ps).put p.val v := by
  obtain ⟨back', read, _, write⟩ := StoreProof.packet_store_ops.get_mut ps p inv
  change packet_store.PacketStore.get_mut _ _ ps p = _ at read
  obtain ⟨eq, rfl⟩ := Prod.mk.inj (same (read.symm.trans lend))
  exact ⟨eq, fun v key => write v key (by rw [eq]; nofun)⟩

theorem loaned_stays {ps : Packets} (inv : StoreInv payloadOf ps) {p : event.PayloadId} {r v : scalar.ResidentPacket} {back}
    (lend : packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p = ok (some r, back))
    (key : v.descriptor.id = r.descriptor.id) : storeView (back (some v)) p.val ≠ none := by
  obtain ⟨view, write⟩ := loaned inv lend
  rw [(write v (key.trans (UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ inv _ r view)))).2]
  simp [StoreSpec.Map.put]

@[write] theorem Twin.cut {ps ps' : Packets} {p : event.PayloadId} {r r' : scalar.ResidentPacket} {back back'} {data : image.RoceDataHeader} {last : Bool} {size : U64} {i i' : U32}
    (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (lend : packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps p = ok (some r, back))
    (lend' : packet_store.PacketStore.get_mut scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy ps' p = ok (some r', back'))
    (mine : A p.val) (at' : n.kind = .Switch) (out : p.val ∉ queued l) {d : Packet} (came : Came l p d) (kind : d.kind = .RoceData data) (small : 0 < d.size_bytes.val ∧ d.size_bytes.val < 2 ^ 32)
    (save : (if r.transmitters != 0#u64 then ok (UScalar.cast .U32 d.size_bytes) else ok r.before_trim) = ok i)
    (save' : (if r'.transmitters != 0#u64 then ok (UScalar.cast .U32 d.size_bytes) else ok r'.before_trim) = ok i') :
    Twin n A o { g with packets := back (some { r with descriptor := headed r.descriptor size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩, before_trim := i }) }
      { l with packets := back' (some { r' with descriptor := headed r'.descriptor size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩, before_trim := i' }) } := by
  subst h h'
  obtain ⟨view, write⟩ := loaned T.store lend
  obtain ⟨view', write'⟩ := loaned T.lstore lend'
  have key : r.descriptor.id = p := UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ T.store _ r view)
  have key' : r'.descriptor.id = p := UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ T.lstore _ r' view')
  have has : packets g p.val = some (StoreProof.entryOf r) := by simp [packets, specOf, view]
  have has' : packets l p.val = some (StoreProof.entryOf r') := by simp [packets, specOf, view']
  have idle := (T.moved p.val).idle mine _ has'
  obtain ⟨y, e, rfl⟩ := came
  cases has'.symm.trans e
  obtain ⟨_, e, C⟩ := (T.held p.val).copy _ has'
  cases has.symm.trans e
  have equal := (C.exact idle).1
  have dry : r'.transmitters = 0#u64 := UScalar.eq_of_val_eq idle
  have kept : i' = r'.before_trim := by simp [dry] at save'; exact save'.symm
  obtain ⟨inv, now⟩ := write { r with descriptor := headed r.descriptor size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩, before_trim := i } key
  obtain ⟨inv', now'⟩ := write' { r' with descriptor := headed r'.descriptor size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩, before_trim := i' } key'
  have spec := fun q => congrArg (Option.map StoreProof.entryOf) (congrFun now q)
  have spec' := fun q => congrArg (Option.map StoreProof.entryOf) (congrFun now' q)
  have long : ∀ q, q ≠ p.val → saved (back (some { r with descriptor := headed r.descriptor size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩, before_trim := i })) q = saved g.packets q := fun q ne => by
    unfold saved; rw [now]; simp [StoreSpec.Map.put, ne]
  have long' : saved (back' (some { r' with descriptor := headed r'.descriptor size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩, before_trim := i' })) = saved l.packets :=
    DispatchProof.SwitchArm.saved_put now' (by simp [saved, view', kept])
  have entry : ∀ q, specOf storeView (back (some { r with descriptor := headed r.descriptor size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩, before_trim := i })) q =
      if q = p.val then some (shortened (StoreProof.entryOf r) size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩) else packets g q := fun q => by
    refine (spec q).trans ?_
    by_cases h : q = p.val <;> simp [StoreSpec.Map.put, h, packets, specOf, StoreProof.entryOf, shortened]
  have entry' : ∀ q, specOf storeView (back' (some { r' with descriptor := headed r'.descriptor size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩, before_trim := i' })) q =
      if q = p.val then some (shortened (StoreProof.entryOf r') size ⟨data.psn, data.sent_time_ns, data.retransmission, last⟩) else packets l q := fun q => by
    refine (spec' q).trans ?_
    by_cases h : q = p.val <;> simp [StoreSpec.Map.put, h, packets, specOf, StoreProof.entryOf, shortened]
  have away : p.val ∉ waiting l := by
    have := T.role
    simp only [Role, at'] at this
    simp [waiting, T.hosts.same.mpr this]
  refine T.restore' inv inv' (fun q H M => ?_) (fun q => by rw [long']; exact T.bare q) (fun q z h => ?_)
    (.at' (fun h => out h.1) fun q h => (entry' q).trans (ite_eq_right h)) (fun q h => ?_) (fun q h => ?_)
  · rw [entry, entry']
    by_cases h : q = p.val
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [has, has'] at H M
      refine cut_cell H M mine away (equal ▸ kind) (equal ▸ small) fun busy => ?_
      have busy : r.transmitters ≠ 0#u64 := fun h => busy (congrArg UScalar.val h)
      have cast : i = UScalar.cast .U32 r'.descriptor.size_bytes := by simp [busy] at save; exact save.symm
      rw [show saved _ p.val = i by unfold saved; rw [now]; simp [StoreSpec.Map.put], cast, equal]; rfl
    · rw [ite_eq_right h, ite_eq_right h, long q h]; exact ⟨H, M⟩
  · rw [entry'] at h
    split at h
    · subst q; cases h
      have kind : r'.descriptor.kind = .RoceData data := kind
      refine .inl ⟨_, has', ?_, by unfold SwitchArm.ordinaryReply; rw [show (StoreProof.entryOf r').descriptor.kind = .RoceData data from kind]; rfl, id⟩
      change (HostArm.needsChoice (.RoceTrimmed _) && _) = (HostArm.needsChoice r'.descriptor.kind && _)
      rw [kind]; rfl
    · exact .inl ⟨z, h, rfl, rfl, id⟩
  · rw [entry] at h; split at h <;> first | exact h | cases h
  · rw [entry'] at h; split at h <;> first | exact h | cases h

/-! ## The decision -/

/-- What the decision changes at the port: a packet may join the headers, and nothing else. -/
structure Asks' (q : image.SwitchQueueState) (p : event.PayloadId) (a : scalar.QueueAdmissionAction) (u : image.SwitchQueueState) : Prop where
  low : u.queue = q.queue
  joins : ∀ z ∈ high u.pfc, z ∈ high q.pfc ∨ z = p
  stays : a ≠ .High → a ≠ .Trim → high u.pfc = high q.pfc
  pause : pfcOf u.pfc = pfcOf q.pfc

/-- The part of the link control that trims comes back. -/
theorem trim_back {c : Option image.SwitchLinkControl} {port : trim.TrimQueueState} {back} (lent : image.SwitchLinkControl.trim_mut c = ok (some port, back)) :
    high c = port.high.contents ∧ ∀ port', high (back (some port')) = port'.high.contents ∧ pfcOf (back (some port')) = pfcOf c := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩) <;> simp only [image.SwitchLinkControl.trim_mut] at lent <;> cases same lent <;> exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- What a call of the decision says about its answer. -/
def Told (q : image.SwitchQueueState) (p : event.PayloadId) (x : core.result.Result scalar.QueueAdmissionAction scalar.ExecutionError × image.SwitchQueueState × Packets) : Prop :=
  ∀ a, x.1 = .Ok a → Asks' q p a x.2.1

theorem trim_asks {im q e p bytes slot} {ps ps' : Packets} {a u} (run : scalar.queue.trim im q e p bytes slot ps = ok (.Ok a, u, ps')) : Asks' q p.id a u := by
  have : Agree (fun x _ => Told q p.id x) (scalar.queue.trim im q e p bytes slot ps) (scalar.queue.trim im q e p bytes slot ps) := by
    unfold scalar.queue.trim
    walk
    all_goals
      intro a is
      first
        | (cases is; done)
        | (cases is
           have back := trim_back ‹image.SwitchLinkControl.trim_mut _ = _›
           have step := DispatchProof.SwitchArrive.arrive_joins ‹trim.arrive _ _ _ _ = _›
           dsimp only at step
           refine ⟨rfl, fun z mem => ?_, fun no no' => ?_, (back.2 _).2⟩
           · dsimp only at mem
             rw [(back.2 _).1] at mem; rw [back.1]
             first
               | (rw [step] at mem; exact .inl mem)
               | (rw [step.1] at mem; simpa using mem)
           · first
               | exact absurd rfl no
               | exact absurd rfl no'
               | (dsimp only; rw [(back.2 _).1, back.1, step]))
        | (cases is
           have back := trim_back ‹image.SwitchLinkControl.trim_mut _ = _›
           have same' := (back.2 _).1.trans back.1.symm
           exact ⟨rfl, fun z mem => .inl (same' ▸ mem), fun _ _ => same', (back.2 _).2⟩)
  exact this _ _ run run a rfl

/-- What a successful call leaves in the table. -/
def Stays (p : Nat) (x : core.result.Result scalar.QueueAdmissionAction scalar.ExecutionError × image.SwitchQueueState × Packets) : Prop :=
  ∀ a, x.1 = .Ok a → storeView x.2.2 p ≠ none

/-- The packet stays in the table. -/
theorem trim_here {im q e p bytes slot} {ps ps' : Packets} {a u} (inv : StoreInv payloadOf ps) (run : scalar.queue.trim im q e p bytes slot ps = ok (.Ok a, u, ps'))
    (here : storeView ps p.id.val ≠ none) : storeView ps' p.id.val ≠ none := by
  have : Agree (fun x _ => Stays p.id.val x) (scalar.queue.trim im q e p bytes slot ps) (scalar.queue.trim im q e p bytes slot ps) := by
    unfold scalar.queue.trim
    walk
    all_goals
      intro _ is
      first
        | exact here
        | (cases is; done)
        | (refine loaned_stays inv (r := ?_) ?_ ?_; pick_goal 2; assumption; rfl)
  exact this _ _ run run a rfl

/-- Only data that an earlier decision cuts, with a selective sender, gets a new length. -/
theorem arrive_uncut {port port' : trim.TrimQueueState} {id size ask n} (whole : ∀ a, ask ≠ .Data a true) : trim.arrive port id size ask ≠ ok (.Trimmed n, port') := by
  intro run
  cases ask with
  | Data a b =>
    cases b with
    | true => exact whole a rfl
    | false => cases a <;> simp [trim.arrive] at run
  | _ =>
    simp only [trim.arrive] at run
    obtain ⟨⟨b, _⟩, _, run⟩ := bound run
    cases b <;> cases same run

/-- A switch cuts no packet whose sender does not recover selectively. -/
theorem trim_uncut {im : image.SimulationImage} {q u : image.SwitchQueueState} {e : event.Event} {p : Packet} {bytes slot : U64} {ps ps' : Packets} {a}
    (whole : DispatchProof.SwitchArrive.selective im p = false) (run : scalar.queue.trim im q e p bytes slot ps = ok (a, u, ps')) : ps' = ps := by
  unfold scalar.queue.trim at run
  obtain ⟨⟨o, put⟩, lend, run⟩ := bound run
  cases o with
  | none => cases same run; rfl
  | some port =>
  dsimp only at run
  obtain ⟨r, found, run⟩ := bound run
  obtain ⟨cf, back, run⟩ := bound run
  cases r with
  | Err => cases same back; obtain ⟨_, _, run⟩ := bound run; cases same run; rfl
  | Ok flow =>
  cases same back
  have found := DispatchProof.SwitchArrive.flowAt_of found
  dsimp only at run
  obtain ⟨b, data, run⟩ := bound run
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨⟨k, b⟩, _, run⟩ := bound run
    obtain ⟨ask, asks, run⟩ := bound run
    obtain ⟨⟨out, port'⟩, step, run⟩ := bound run
    have uncut : ∀ a, ask ≠ .Data a true := by cases b <;> cases same asks <;> nofun
    cases out with
    | Trimmed => exact absurd step (arrive_uncut uncut)
    | _ => cases same run; rfl
  | true =>
    simp only [ite_true] at run
    obtain ⟨n, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨r, _, run⟩ := bound run
    obtain ⟨cf, back, run⟩ := bound run
    cases r with
    | Err => cases same back; obtain ⟨_, _, run⟩ := bound run; cases same run; rfl
    | Ok act =>
    cases same back
    dsimp only at run
    cases act with
    | Drop =>
      dsimp only at run
      obtain ⟨⟨k, b⟩, copied, run⟩ := bound run
      obtain ⟨⟨f, t⟩, look, run⟩ := bound run
      have none' : t = false := by
        cases b with
        | false => cases same look; rfl
        | true =>
          have ⟨h, k⟩ : ∃ h, p.kind = .RoceData h := by cases k : p.kind <;> rw [k] at copied <;> cases same copied; exact ⟨_, rfl⟩
          simp only [ite_true] at look
          obtain ⟨_, more, look⟩ := bound look
          cases same more
          obtain ⟨nd, source, look⟩ := bound look
          obtain ⟨_, more, look⟩ := bound look
          cases same more
          obtain ⟨host, state, look⟩ := bound look
          obtain ⟨o, search, look⟩ := bound look
          cases same look
          simpa only [DispatchProof.SwitchArrive.selective, k, found, Option.bind_some, source, state, search, bind_ok, DispatchProof.ControlFrame.result_ok, Option.join_some, core.option.Option.is_some] using whole
      subst none'
      obtain ⟨⟨out, port'⟩, step, run⟩ := bound run
      cases out with
      | Trimmed => exact absurd step (arrive_uncut nofun)
      | _ => cases same run; rfl
    | Enqueue | Mark =>
      dsimp only at run
      obtain ⟨⟨out, port'⟩, step, run⟩ := bound run
      cases out with
      | Trimmed => exact absurd step (arrive_uncut nofun)
      | _ => cases same run; rfl
    | _ => cases same run; rfl

/-- **A port that trims decides the same in both engines**, and it cuts the same packet. -/
@[agree]
theorem trim_agree {im q e p bytes slot} {ps ps' : Packets} (T : Twin n A o g l) (h : g.packets = ps) (h' : l.packets = ps')
    (mine : A p.id.val) (at' : n.kind = .Switch) (out : p.id.val ∉ queued l) (came : Came l p.id p) (small : Small im p) (idle : Idle l p.id.val) :
    Agree (Step fun a b x y => a = b ∧ x.1 = y.1 ∧ Asks' q p.id b y.1 ∧ Twin n A o { g with packets := x.2 } { l with packets := y.2 } ∧ Idle { l with packets := y.2 } p.id.val)
      (scalar.queue.trim im q e p bytes slot ps) (scalar.queue.trim im q e p bytes slot ps') := by
  have both : Agree (Step fun a b x y => a = b ∧ x.1 = y.1 ∧ (DispatchProof.SwitchArrive.selective im p = true → Twin n A o { g with packets := x.2 } { l with packets := y.2 }))
      (scalar.queue.trim im q e p bytes slot ps) (scalar.queue.trim im q e p bytes slot ps') := by
    obtain ⟨_, _, _, _, kind⟩ := p
    unfold scalar.queue.trim
    walk
    all_goals
      intro _ _ x y
      obtain ⟨_, save, x⟩ := bound x
      obtain ⟨_, save', y⟩ := bound y
      obtain ⟨_, head, x⟩ := bound x
      obtain ⟨_, head', y⟩ := bound y
      cases same head; cases same head'
      cases same x; cases same y
      rintro _ _ ⟨⟩ ⟨⟩
      exact ⟨rfl, rfl, fun sel => T.cut h h' ‹_› ‹_› mine at' out came rfl (small _ rfl sel) save save'⟩
  rintro ⟨a, u, x⟩ ⟨b, v, y⟩ one two _ _ rfl rfl
  have ⟨eq, eq', T'⟩ := both _ _ one two _ _ rfl rfl
  have T' : Twin n A o { g with packets := x } { l with packets := y } := by
    cases sel : DispatchProof.SwitchArrive.selective im p with
    | true => exact T' sel
    | false => rw [trim_uncut sel one, trim_uncut sel two, ← h, ← h']; exact T
  have here := trim_here T.lstore (h' ▸ two) (fun gone => by obtain ⟨_, h, _⟩ := idle; simp [packets, specOf, gone] at h)
  obtain ⟨z, at_⟩ := Option.ne_none_iff_exists'.mp here
  exact ⟨eq, eq', trim_asks two, T', _, by simp only [packets, specOf, at_]; rfl, (T'.moved p.id.val).idle mine _ (by simp only [packets, specOf, at_]; rfl)⟩

end LocalProof
