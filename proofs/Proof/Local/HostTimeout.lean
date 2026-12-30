import Proof.Local.HostRoute

/-! # A retransmission timer expires at a host

The handler reads the packet of the timer, if there is one: the token of a queue pair stands for a timeout of RoCE. Any
other packet, or none, stands for a timeout of TCP. The host may still transmit the last attempt of a TCP sender, and
then the two copies can differ in the congestion bit. The handler does not look at it. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)

variable {n : Node} {A : Owned} {o : State × State} {g l g' : State} {S : Bool} {parent : event.Event} {children c : alloc.vec.Vec event.Event}

@[agree] theorem retire_agree : Agree (fun _ _ => True) (scalar.host.timeout.TransitionState.retire_stale_timeout g parent) (scalar.host.timeout.TransitionState.retire_stale_timeout l parent) :=
  fun _ _ _ _ => trivial

/-- A cut changes only data of a queue pair to a cut packet. Both engines see the same kind but for that. -/
theorem _root_.LocalProof.Copy.kind {s : U32} {a b : Entry} {f : image.PacketKind → Bool} (C : Copy s a b) (blind : ∀ h h', f (.RoceTrimmed h) = f (.RoceData h')) :
    f b.descriptor.kind = f a.descriptor.kind := by
  have cut : f (uncut s a.descriptor).kind = f a.descriptor.kind := by
    unfold uncut; split
    · rename_i h is; split
      · rfl
      · rw [is]; exact (blind _ _).symm
    · rfl
  by_cases idle : b.resident.transmitters = 0
  · rw [(C.exact idle).1]
  · obtain ⟨_, eq, _⟩ := C.sends idle
    rw [← cut, eq]

/-- A token of a queue pair. -/
def token (k : image.PacketKind) : Bool := match k with | .RocePacingTimer => true | .HpccPacingTimer => true | _ => false

/-- The serial packet `p` is not one that a switch cut. No timer token is. -/
def Uncut (g : State) (p : event.PayloadId) : Prop := ∀ x, packets g p.val = some x → ∀ h, x.descriptor.kind ≠ .RoceTrimmed h

theorem token_plain {k : image.PacketKind} (h : token k = true) : ∀ h', k ≠ .RoceTrimmed h' := fun _ cut => by rw [cut] at h; exact nomatch h

/-- Only a packet with the header of a cut packet was cut. -/
theorem uncut_plain {s : U32} {d : Packet} (plain : ∀ h, d.kind ≠ .RoceTrimmed h) : uncut s d = d := by
  unfold uncut; split
  · exact absurd ‹_› (plain _)
  · rfl

/-- Both engines read the same token, up to a congestion bit that only the serial copy has. -/
theorem token_agree {p : event.PayloadId} (T : Twin n A o g l) (token : Uncut g p) : Agree (Both Near) (scalar.TransitionState.packet g p) (scalar.TransitionState.packet l p) := by
  rintro _ _ one two _ _ rfl rfl
  obtain ⟨a, x, rfl⟩ := read T.store one
  obtain ⟨b, y, rfl⟩ := read T.lstore two
  obtain ⟨_, h, C⟩ := (T.held p.val).copy b y
  cases x.symm.trans h
  by_cases idle : b.resident.transmitters = 0
  · exact C.idle idle
  · exact uncut_plain (token _ x) ▸ C.sends idle

/-- A flow for which the worker plans segments starts at its host. -/
theorem prepared_own {flow now request p y} (T : Twin n A o g l) (run : scalar.host.TransitionState.prepare_tcp_attempts l n flow now request = ok (.Ok p, y)) :
    owns o.1.image n flow = true := by
  unfold scalar.host.TransitionState.prepare_tcp_attempts at run
  obtain ⟨_ | _, _, run⟩ := bound run
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨_ | _, _⟩, plan, run⟩ := bound run
  swap
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  unfold scalar.host.TransitionState.plan_tcp_attempts at plan
  obtain ⟨_, _, plan⟩ := bound plan
  obtain ⟨_, _, plan⟩ := bound plan
  obtain ⟨⟨r, back⟩, lent, plan⟩ := bound plan
  rcases r with (_ | ⟨at', v⟩) | e
  · cases same plan
  swap
  · cases same plan
  unfold scalar.TransitionState.flow_source_mut at lent
  obtain ⟨r, slot, lent⟩ := bound lent
  unfold scalar.TransitionState.local_state_slot at slot
  rw [T.mine, local_slot_self] at slot
  cases same slot
  obtain ⟨⟨_ | ⟨s, i⟩, b⟩, entry, lent⟩ := bound lent
  · cases same lent
  obtain ⟨⟨parts, _⟩, open', lent⟩ := bound lent
  cases same open'
  obtain ⟨⟨_ | position, j⟩, first, lent⟩ := bound lent
  · cases same lent
  exact owned T (HostArm.entered entry) first

/-- Both engines plan the same segments for a timeout. -/
theorem retry_agree {flow now request} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Planned n o (alloc.vec.Vec.deref a.packets).val ∧ Twin n A o x y)
      (scalar.host.TransitionState.prepare_tcp_attempts g n flow now request) (scalar.host.TransitionState.prepare_tcp_attempts l n flow now request) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ one two a b rfl rfl
  exact prepare_attempts_agree T (.inl (prepared_own T two)) _ _ one two _ _ rfl rfl

@[agree] theorem tcp_timeout_agree (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.host_tcp_timeout S g n parent children) (scalar.host.timeout.TransitionState.host_tcp_timeout S l n parent children) := by
  unfold scalar.host.timeout.TransitionState.host_tcp_timeout
  have := @retry_agree n A o
  have cut := (Logged.refl T).cut
  walk
  exact Grew.refl

@[agree] theorem roce_expire_agree {rows} (T : Twin n A o g l) (token : Uncut g parent.payload) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.timeout.TransitionState.roce_expire g n parent rows children) (scalar.host.timeout.TransitionState.roce_expire l n parent rows children) := by
  unfold scalar.host.timeout.TransitionState.roce_expire
  have := @token_agree n A o
  walk

@[agree] theorem roce_timeout_agree (T : Twin n A o g l) (token : Uncut g parent.payload) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.host_roce_timeout g n parent children) (scalar.host.timeout.TransitionState.host_roce_timeout l n parent children) := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout
  walk

@[agree] theorem selective_expire_agree {rows flow} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x.1 y.1 ∧ x.2 = y.2)
      (scalar.host.timeout.TransitionState.selective_expire g n parent flow rows children) (scalar.host.timeout.TransitionState.selective_expire l n parent flow rows children) := by
  unfold scalar.host.timeout.TransitionState.selective_expire
  walk

@[agree] theorem selective_timeout_agree {flow} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.host_roce_selective_timeout g n parent flow children) (scalar.host.timeout.TransitionState.host_roce_selective_timeout l n parent flow children) := by
  unfold scalar.host.timeout.TransitionState.host_roce_selective_timeout
  walk

@[agree] theorem chosen_timeout_agree (T : Twin n A o g l) (token : Uncut g parent.payload) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective g n parent children) (scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective l n parent children) := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective
  have := @token_agree n A o
  walk
  exact token

/-- If the serial engine has a timer token of a queue pair for the payload, the worker has a packet for it. -/
def Tokened (p : event.PayloadId) (g l : State) : Prop := ∀ x, packets g p.val = some x → x.descriptor.kind = .RocePacingTimer → packets l p.val ≠ none

/-- The timeout is that of a queue pair. -/
def paired (r : Option scalar.ResidentPacket) : Bool := r.any fun r => match r.descriptor.kind with | .RocePacingTimer => true | _ => false

/-- The handler of a timeout without the repetition for each kind of packet. -/
theorem timeout_eq {SELECTIVE : Bool} (x : State) :
    scalar.host.timeout.TransitionState.host_retransmission_timeout false S SELECTIVE x n parent children = (do
      let r ← packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy x.packets parent.payload
      if paired r then
        if SELECTIVE then scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective x n parent children
        else scalar.host.timeout.TransitionState.host_roce_timeout x n parent children
      else scalar.host.timeout.TransitionState.host_tcp_timeout S x n parent children) := by
  unfold scalar.host.timeout.TransitionState.host_retransmission_timeout
  congr 1; funext r
  rcases r with _ | ⟨⟨id, flow, size, ecn, kind⟩, t, m, d⟩
  · simp [core.option.Option.map, paired]
  · cases kind <;> simp [core.option.Option.map, paired, scalar.host.timeout.TransitionState.host_retransmission_timeout.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ResidentPacketPacketKind.call_once]

theorem paired_agree (T : Twin n A o g l) (known : Tokened parent.payload g l) :
    Agree (fun a b => paired a = paired b ∧ (paired a = true → Uncut g parent.payload))
      (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy g.packets parent.payload)
      (packet_store.PacketStore.get scalar.ResidentPacket.Insts.Days_executorPacket_storeResident scalar.ResidentPacket.Insts.CoreMarkerCopy l.packets parent.payload) := by
  intro a b one two
  cases same ((StoreProof.store_get _ _ StoreProof.payloadOf StoreProof.reads _ T.store _).symm.trans one)
  cases same ((StoreProof.store_get _ _ StoreProof.payloadOf StoreProof.reads _ T.lstore _).symm.trans two)
  clear one two
  have copy := (T.held parent.payload.val).copy
  have known := known
  unfold Tokened at known
  unfold Uncut
  generalize SwitchArm.saved g.packets _ = s at copy
  simp only [packets, StoreProof.specOf, StoreProof.storeView_eq] at copy known ⊢
  generalize StoreProof.storeMap _ g.packets _ = a at *
  generalize StoreProof.storeMap _ l.packets _ = b at *
  rcases b with _ | b
  · rcases a with _ | a
    · exact ⟨rfl, nofun⟩
    · have other : a.descriptor.kind ≠ .RocePacingTimer := fun h => known _ rfl h rfl
      cases kind : a.descriptor.kind <;> simp_all [paired]
  · obtain ⟨_, h, C⟩ := copy _ rfl
    obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨?_, fun is x here => ?_⟩
    · exact (C.kind (f := fun k => match k with | .RocePacingTimer => true | _ => false) fun _ _ => rfl).symm
    · cases here
      cases sort : a.descriptor.kind <;> simp_all [paired, StoreProof.entryOf]

@[agree] theorem retransmission_agree {SELECTIVE : Bool} (T : Twin n A o g l) (host : n.kind = .Host) (known : Tokened parent.payload g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.host_retransmission_timeout false S SELECTIVE g n parent children)
      (scalar.host.timeout.TransitionState.host_retransmission_timeout false S SELECTIVE l n parent children) := by
  rw [timeout_eq, timeout_eq]
  refine Agree.call (paired_agree T known) ?_
  rintro a b ⟨same, token⟩
  rw [← same]
  cases is : paired a
  · walk
  · have token := token is
    walk

/-- For a host without selective repeat, the selective variant is the plain one. -/
theorem bare_retransmission (whole : g.local_node = none) (bare : Bare n g)
    (run : scalar.host.timeout.TransitionState.host_retransmission_timeout false S true g n parent children = ok (.Ok (), g', c)) :
    scalar.host.timeout.TransitionState.host_retransmission_timeout false S false g n parent children = ok (.Ok (), g', c) := by
  rw [timeout_eq] at run ⊢
  obtain ⟨r, read, run⟩ := bound run
  rw [read, bind_ok]
  cases h : paired r <;> rw [h] at run
  · exact run
  · exact bare_timeout whole bare run

/-- **A retransmission timer expires at a host.** -/
@[agree] theorem timeout_agree (T : Twin n A o g l) (host : n.kind = .Host) (which : Chosen n g) (known : Tokened parent.payload g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false S g n parent children)
      (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false S l n parent children) := by
  unfold scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout scalar.host.timeout.TransitionState.host_retransmission_timeout_selective
  have flag := T.selective
  cases here : selects g.image n <;> rw [here] at flag
  · rw [flag]
    split
    · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ one two _ _ rfl rfl
      exact retransmission_agree T host known _ _ (bare_retransmission T.whole (which.bare here) one) two _ _ rfl rfl
    · exact retransmission_agree T host known
  · rw [flag, which.flag here]
    exact retransmission_agree T host known

/-- **A retransmission timer that expires at host `n` does the same on the state of its worker**: the same events, the
    same records, and the worker's state is still the part of the serial state. `known`: the worker has the timer
    token of a queue pair if the serial engine has it. -/
theorem host_timeout_same {c' : alloc.vec.Vec event.Event} {l' : State} (P : Part n g l) (host : n.kind = .Host) (which : Chosen n g) (known : Tokened parent.payload g l)
    (serial : scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false S g n parent children = ok (.Ok (), g', c))
    (local' : scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false S l n parent children = ok (.Ok (), l', c')) :
    c = c' ∧ Twin n nothing (g, l) g' l' :=
  (timeout_agree (P.twin nothing fun _ h => h.elim) host which known _ _ serial local' _ _ rfl rfl).symm

/-- **A timeout at another host keeps the part of `n`.** -/
theorem host_timeout_elsewhere {m : Node} {k k' : State} {c' : alloc.vec.Vec event.Event} (P : Part n g l) (Q : Part m g k) (host : m.kind = .Host)
    (which : Chosen m g) (apart : Apart m n) (share : ∀ p, sent (packets l p) + sent (packets k p) ≤ sent (packets g p)) (known : Tokened parent.payload g k) (single : ∀ p, SwitchArm.saved g.packets p ≠ 0#u32 → sent (packets g p) = 1)
    (serial : scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false S g m parent children = ok (.Ok (), g', c))
    (local' : scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false S k m parent children = ok (.Ok (), k', c')) :
    Part n g' l :=
  (host_timeout_same Q host which known serial local').2.keeps P apart share (fun _ h => h.elim) (fun _ h => h.elim) single

end LocalProof
