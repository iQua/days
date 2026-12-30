import Proof.Round.Setup.Maps
import Proof.Dispatch.Owners

/-! # How the loader marks and shares the packets that ports hold

`hold` gives an LP a packet of the image and notes how the LP uses it. `Marks` connects the notes with the uses so far, and `Grown` says how the share of the LP changes. The scans of the queues
(`hold_all`, `hold_port`, `hold_ports`, `share_ports`) are then described by the uses they add. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at vec_at carried)

abbrev Node := image.NodeDescriptor
abbrev Use := cpu.start.Use

/-- The uses of the packets: LP `k` (its place in the image) uses packet `q` in the way `u`. -/
abbrev Uses := Nat → PacketId → Use → Prop

variable {H M : Type} {ps : List Packet} {U V : Uses}

/-- **A note says how the LPs use a packet.** -/
structure Marked (U : Uses) (q : PacketId) (f : cpu.start.Found) : Prop where
  waits : f.waits = true ↔ ∃ k, U k q .Waits
  serves : f.in_service = true ↔ ∃ k, U k q .InService
  completes : f.completes = true ↔ ∃ k, U k q .Completes
  holder : ∀ k, f.holder = some k → ∃ u, U k.val q u
  none' : f.holder = none → ∀ k u, ¬U k q u

/-- The id of an entry of the list. -/
abbrev idOf (e : cpu.start.Entry) : PacketId := e.id

/-- **The list of the packets**: each packet of the image is found under its id, and its note has its uses. -/
structure Marks (ps : List Packet) (U : Uses) (l : cpu.start.Listed) : Prop where
  distinct : (ps.map (·.id)).Nodup
  store : StoreProof.StoreInv idOf l.entries
  finds : ∀ q e, StoreProof.storeMap idOf l.entries q = some e → ∃ p, ps[e.index.val]? = some p ∧ p.id = e.id ∧ p.id.val = q
  long : l.found.val.length = ps.length
  marked : ∀ (i : Nat) p f, ps[i]? = some p → l.found.val[i]? = some f → Marked U p.id f

theorem Marks.congr {l : cpu.start.Listed} (K : Marks ps U l) (all : ∀ k q u, V k q u ↔ U k q u) : Marks ps V l := by
  rwa [show V = U from funext fun k => funext fun q => funext fun u => propext (all k q u)]

/-- The share of an LP has packet `q`. -/
def Has (s : cpu.start.Share H M) (q : PacketId) : Prop := q ∈ s.packets.entries.map (·.1)

/-- **The packets of a share** are packets of the image, each under its id. -/
structure Sound (ps : List Packet) (s : cpu.start.Share H M) : Prop where
  keyed : Keyed s.packets.entries
  real : ∀ e ∈ s.packets.entries, e.2 ∈ ps ∧ e.2.id = e.1

/-- **A share got packets.** `gets` are their ids. The rest of the share is as before. -/
structure Grown (ps : List Packet) (gets : PacketId → Prop) (s s' : cpu.start.Share H M) : Prop where
  sound : Sound ps s'
  has : ∀ q, Has s' q ↔ Has s q ∨ gets q
  futures : s'.futures = s.futures
  pinned : s'.pinned = s.pinned
  segments : s'.tcp_segments = s.tcp_segments

theorem Grown.refl {s : cpu.start.Share H M} (S : Sound ps s) : Grown ps (fun _ => False) s s := ⟨S, fun _ => by simp, rfl, rfl, rfl⟩

theorem Grown.trans {f g : PacketId → Prop} {a b c : cpu.start.Share H M} (one : Grown ps f a b) (two : Grown ps g b c) : Grown ps (fun q => f q ∨ g q) a c :=
  ⟨two.sound, fun q => by rw [two.has, one.has, or_assoc], two.futures.trans one.futures, two.pinned.trans one.pinned, two.segments.trans one.segments⟩

theorem Grown.congr {f g : PacketId → Prop} {a b : cpu.start.Share H M} (K : Grown ps f a b) (all : ∀ q, g q ↔ f q) : Grown ps g a b := by
  rwa [show g = f from funext fun q => propext (all q)]

/-- An insertion of a packet of the image into the packets of a share. -/
theorem put_packet {s : cpu.start.Share H M} {q : PacketId} {p : Packet} {o} {m} (S : Sound ps s) (real : p ∈ ps) (own : p.id = q)
    (run : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd s.packets q p = ok (o, m)) :
    Keyed m.entries ∧ (∀ e ∈ m.entries, e.2 ∈ ps ∧ e.2.id = e.1) ∧ ∀ x, x ∈ m.entries.map (·.1) ↔ Has s x ∨ x = q := by
  obtain ⟨keyed, all⟩ := put_map S.keyed run
  refine ⟨keyed, fun e mem => ?_, fun x => ?_⟩
  · rcases (all e).mp mem with rfl | ⟨_, mem⟩
    · exact ⟨real, own⟩
    · exact S.real e mem
  · simp only [Has, List.mem_map]
    constructor
    · rintro ⟨e, mem, rfl⟩
      rcases (all e).mp mem with rfl | ⟨_, mem⟩
      · exact .inr rfl
      · exact .inl ⟨e, mem, rfl⟩
    · intro mem
      by_cases eq : x = q
      · exact ⟨_, (all _).mpr (.inl rfl), eq.symm⟩
      · obtain ⟨e, there, rfl⟩ := mem.resolve_right eq
        exact ⟨e, (all e).mpr (.inr ⟨eq, there⟩), rfl⟩

/-! ## One packet -/

/-- The uses with one more. -/
abbrev Uses.add (U : Uses) (k : Nat) (q : PacketId) (u : Use) : Uses := fun k' q' u' => U k' q' u' ∨ (k' = k ∧ q' = q ∧ u' = u)

private theorem marked_other {q x : PacketId} {k : Nat} {u : Use} {f : cpu.start.Found} (K : Marked U x f) (other : x ≠ q) : Marked (U.add k q u) x f := by
  have : ∀ k' v, (U.add k q u) k' x v ↔ U k' x v := fun k' v => by simp [Uses.add, other]
  exact ⟨by simpa only [this] using K.waits, by simpa only [this] using K.serves, by simpa only [this] using K.completes, by simpa only [this] using K.holder, by simpa only [this] using K.none'⟩

/-- **`hold` gives an LP one packet of the image**, and notes the use. -/
theorem hold_run {packets : Slice Packet} {l l' : cpu.start.Listed} {s s' : cpu.start.Share H M} {slot : Usize} {q : PacketId} {u : Use} (K : Marks packets.val U l) (S : Sound packets.val s)
    (run : cpu.start.hold packets l s slot q u = ok (.Ok (), l', s')) : Marks packets.val (U.add slot.val q u) l' ∧ Grown packets.val (· = q) s s' := by
  unfold cpu.start.hold at run
  obtain ⟨o, get, run⟩ := bound run
  rw [StoreProof.store_get _ _ idOf (fun _ => rfl) l.entries K.store q] at get
  cases same get
  split at run
  · cases same run
  next e found =>
  obtain ⟨p, at', own, key⟩ := K.finds _ _ found
  obtain rfl : p.id = q := UScalar.eq_of_val_eq key
  obtain ⟨⟨f, back⟩, borrow, run⟩ := bound run
  obtain ⟨here, write⟩ := lent_vec borrow
  have M := K.marked _ p f at' here
  obtain ⟨i, first, run⟩ := bound run
  obtain ⟨⟨b, b1, b2⟩, note, run⟩ := bound run
  obtain ⟨pd, read, run⟩ := bound run
  cases (slice_at read).symm.trans at'
  obtain ⟨⟨_, bm⟩, put, run⟩ := bound run
  cases same run
  have ⟨keyed, real, has⟩ := put_packet S (List.mem_of_getElem? at') rfl put
  have least : i = slot ∨ f.holder = some i := by
    cases at'' : f.holder with
    | none => rw [at''] at first; cases same first; exact .inl rfl
    | some j =>
      rw [at''] at first
      simp only at first
      split at first <;> cases same first
      · exact .inr rfl
      · exact .inl rfl
  refine ⟨⟨K.distinct, K.store, K.finds, by simp only [write, List.length_set]; exact K.long, fun j x g there now => ?_⟩, ⟨keyed, real⟩, has, rfl, rfl, rfl⟩
  simp only [write] at now
  by_cases same' : j = e.index.val
  · subst same'
    cases at'.symm.trans there
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at now
    cases now
    refine ⟨?_, ?_, ?_, fun k is => ?_, fun is => by cases is⟩
    · cases u <;> cases same note <;> simp [Uses.add, M.waits]
    · cases u <;> cases same note <;> simp [Uses.add, M.serves]
    · cases u <;> cases same note <;> simp [Uses.add, M.completes]
    · cases is
      rcases least with rfl | old
      · exact ⟨u, .inr ⟨rfl, rfl, rfl⟩⟩
      · exact (M.holder _ old).imp fun _ => .inl
  · rw [List.getElem?_set_ne (Ne.symm same')] at now
    refine marked_other (K.marked j x g there now) fun eq => same' ?_
    have low := (List.getElem?_eq_some_iff.mp there)
    have low' := (List.getElem?_eq_some_iff.mp at')
    exact (List.Nodup.getElem_inj_iff K.distinct (hi := by simpa using low.1) (hj := by simpa using low'.1)).mp (by simp [low.2, low'.2, eq])

/-! ## The queues -/

/-- What an LP names with the queue `waiting` and the packet `served` in transmission. -/
def portNames (waiting : List PacketId) (served : Option PacketId) (q : PacketId) (u : Use) : Prop := (q ∈ waiting ∧ u = .Waits) ∨ (served = some q ∧ u = .InService)

/-- The uses with those of LP `k` in `N`. -/
abbrev Uses.join (U : Uses) (k : Nat) (N : PacketId → Use → Prop) : Uses := fun k' q u => U k' q u ∨ (k' = k ∧ N q u)

theorem hold_all_loop {packets : Slice Packet} {slot : Usize} {waiting : Slice PacketId} {l' : cpu.start.Listed} {s' : cpu.start.Share H M} (n : Nat) :
    ∀ {l : cpu.start.Listed} {s : cpu.start.Share H M} {i : Usize} {U : Uses}, waiting.val.length - i.val = n → Marks packets.val U l → Sound packets.val s →
      cpu.start.hold_all_loop packets l s slot waiting i = ok (.Ok (), l', s') →
      Marks packets.val (U.join slot.val (portNames (waiting.val.drop i.val) none)) l' ∧ Grown packets.val (· ∈ waiting.val.drop i.val) s s' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l s i U left K S run
    rw [cpu.start.hold_all_loop] at run
    split at run
    swap
    · rename_i done
      have none' : waiting.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using done)
      cases same run
      rw [none']
      exact ⟨K.congr fun k q u => by simp [Uses.join, portNames], (Grown.refl S).congr fun q => by simp⟩
    rename_i inside
    obtain ⟨p, read, run⟩ := bound run
    obtain ⟨⟨r, l1, s1⟩, one, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap
    · obtain ⟨r1, res, run⟩ := bound run
      cases same run
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at res
    simp only at run
    obtain ⟨j, step, run⟩ := bound run
    have step := next step
    obtain ⟨low, at'⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
    have rest : waiting.val.drop i.val = p :: waiting.val.drop j.val := by rw [step, List.drop_eq_getElem_cons low, at']
    obtain ⟨K1, G1⟩ := hold_run K S one
    obtain ⟨K2, G2⟩ := ih _ (by omega) rfl K1 G1.sound run
    rw [rest]
    refine ⟨K2.congr fun k q u => ?_, (G1.trans G2).congr fun q => List.mem_cons⟩
    simp only [Uses.join, Uses.add, portNames, List.mem_cons]
    grind

/-- An error is not a return. -/
theorem no_break {T E : Type} {e : E} {r : core.result.Result T E} {t : T}
    (res : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e) = ok r) : r ≠ .Ok t := by
  rintro rfl
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at res

/-- `hold_all` gives an LP the packets of a slice that waits there. -/
theorem hold_all_run {packets : Slice Packet} {slot : Usize} {waiting : Slice PacketId} {l l' : cpu.start.Listed} {s s' : cpu.start.Share H M} (K : Marks packets.val U l)
    (S : Sound packets.val s) (run : cpu.start.hold_all packets l s slot waiting = ok (.Ok (), l', s')) :
    Marks packets.val (U.join slot.val (portNames waiting.val none)) l' ∧ Grown packets.val (· ∈ waiting.val) s s' := by
  simpa using hold_all_loop _ rfl K S run

/-- **`hold_port` gives an LP the packets of a port**: those of its queue, and the one in transmission. -/
theorem hold_port_run {packets : Slice Packet} {slot : Usize} {a b : Slice PacketId} {served : Option PacketId} {l l' : cpu.start.Listed} {s s' : cpu.start.Share H M}
    (K : Marks packets.val U l) (S : Sound packets.val s) (run : cpu.start.hold_port packets l s slot (a, b) served = ok (.Ok (), l', s')) :
    Marks packets.val (U.join slot.val (portNames (a.val ++ b.val) served)) l' ∧ Grown packets.val (fun q => ∃ u, portNames (a.val ++ b.val) served q u) s s' := by
  unfold cpu.start.hold_port at run
  obtain ⟨⟨r, l1, s1⟩, one, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · obtain ⟨r1, res, run⟩ := bound run
    cases same run
    exact absurd rfl (no_break res)
  simp only at run
  obtain ⟨⟨r, l2, s2⟩, two, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap
  · obtain ⟨r1, res, run⟩ := bound run
    cases same run
    exact absurd rfl (no_break res)
  obtain ⟨K1, G1⟩ := hold_all_run K S one
  obtain ⟨K2, G2⟩ := hold_all_run K1 G1.sound two
  cases served with
  | none =>
    cases same run
    refine ⟨K2.congr fun k q u => ?_, (G1.trans G2).congr fun q => ?_⟩ <;> simp only [Uses.join, portNames, List.mem_append] <;> grind
  | some p =>
    simp only at run
    obtain ⟨⟨r, l3, s3⟩, three, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap
    · obtain ⟨r1, res, run⟩ := bound run
      cases same run
      exact absurd rfl (no_break res)
    cases same run
    obtain ⟨K3, G3⟩ := hold_run K2 G2.sound three
    refine ⟨K3.congr fun k q u => ?_, ((G1.trans G2).trans G3).congr fun q => ?_⟩ <;> simp only [Uses.join, Uses.add, portNames, List.mem_append, Option.some.injEq] <;> grind

/-- What an LP names with its ports. -/
def portsNames (ports : List image.SwitchQueueState) (q : PacketId) (u : Use) : Prop :=
  ∃ port ∈ ports, portNames (DispatchProof.Completion.waitingPackets port) port.in_service q u

private theorem sliced {q : alloc.collections.vec_deque.VecDeque PacketId alloc.alloc.Global} {a b : Slice PacketId} (run : alloc.collections.vec_deque.VecDeque.as_slices q = ok (a, b)) :
    a.val ++ b.val = q.contents := by
  unfold alloc.collections.vec_deque.VecDeque.as_slices at run
  split at run
  · cases same run; simp [Slice.from_val]
  · simp at run

theorem hold_ports_loop {packets : Slice Packet} {slot : Usize} {ports : Slice image.SwitchQueueState} {l' : cpu.start.Listed} {s' : cpu.start.Share H M} (n : Nat) :
    ∀ {l : cpu.start.Listed} {s : cpu.start.Share H M} {i : Usize} {U : Uses}, ports.val.length - i.val = n → Marks packets.val U l → Sound packets.val s →
      cpu.start.hold_ports_loop packets l s slot ports i = ok (.Ok (), l', s') →
      Marks packets.val (U.join slot.val (portsNames (ports.val.drop i.val))) l' ∧ Grown packets.val (fun q => ∃ u, portsNames (ports.val.drop i.val) q u) s s' := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l s i U left K S run
    rw [cpu.start.hold_ports_loop] at run
    split at run
    swap
    · rename_i done
      have none' : ports.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using done)
      cases same run
      rw [none']
      exact ⟨K.congr fun k q u => by simp [Uses.join, portsNames], (Grown.refl S).congr fun q => by simp [portsNames]⟩
    rename_i inside
    obtain ⟨p, read, run⟩ := bound run
    obtain ⟨⟨a, b⟩, cut, run⟩ := bound run
    obtain ⟨⟨r, l1, s1⟩, one, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    swap
    · obtain ⟨r1, res, run⟩ := bound run
      cases same run
      exact absurd rfl (no_break res)
    obtain ⟨t, trimAt, run⟩ := bound run
    obtain ⟨low, at'⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
    obtain ⟨K1, G1⟩ := hold_port_run K S one
    rw [sliced cut] at K1 G1
    have high := DispatchProof.Owners.high_read trimAt
    have finish : ∀ {l2 s2} {j : Usize}, j.val = i.val + 1 →
        Marks packets.val (U.join slot.val (portNames (DispatchProof.Completion.waitingPackets p) p.in_service)) l2 →
        Grown packets.val (fun q => ∃ u, portNames (DispatchProof.Completion.waitingPackets p) p.in_service q u) s s2 →
        cpu.start.hold_ports_loop packets l2 s2 slot ports j = ok (.Ok (), l', s') →
        Marks packets.val (U.join slot.val (portsNames (ports.val.drop i.val))) l' ∧
        Grown packets.val (fun q => ∃ u, portsNames (ports.val.drop i.val) q u) s s' := by
      intro l2 s2 j step K2 G2 tail
      have rest : ports.val.drop i.val = p :: ports.val.drop j.val := by
        rw [step, List.drop_eq_getElem_cons low, at']
      obtain ⟨K3, G3⟩ := ih _ (by omega) rfl K2 G2.sound tail
      rw [rest]
      refine ⟨K3.congr fun k q u => ?_, (G2.trans G3).congr fun q => ?_⟩
      · simp only [Uses.join, portsNames, List.mem_cons, exists_eq_or_imp]; grind
      · simp only [portsNames, List.mem_cons, exists_eq_or_imp, exists_or]
    cases t with
    | none =>
      obtain ⟨j, step, run⟩ := bound run
      refine finish (next step) ?_ ?_ run <;> rw [DispatchProof.Completion.waitingPackets, high]
      · exact K1
      · exact G1
    | some t =>
      obtain ⟨⟨a', b'⟩, cut', run⟩ := bound run
      obtain ⟨⟨r, l2, s2⟩, two, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · obtain ⟨j, step, run⟩ := bound run
        obtain ⟨K2, G2⟩ := hold_port_run K1 G1.sound two
        rw [sliced cut'] at K2 G2
        refine finish (next step) (K2.congr fun k q u => ?_) ((G1.trans G2).congr fun q => ?_) run <;>
          simp only [DispatchProof.Completion.waitingPackets, high, Option.map_some, Option.getD_some,
            Uses.join, portNames, List.mem_append] <;> grind
      · obtain ⟨r1, res, run⟩ := bound run
        cases same run
        exact absurd rfl (no_break res)

theorem hold_ports_run {packets : Slice Packet} {slot : Usize} {ports : Slice image.SwitchQueueState} {l l' : cpu.start.Listed} {s s' : cpu.start.Share H M} (K : Marks packets.val U l)
    (S : Sound packets.val s) (run : cpu.start.hold_ports packets l s slot ports = ok (.Ok (), l', s')) :
    Marks packets.val (U.join slot.val (portsNames ports.val)) l' ∧ Grown packets.val (fun q => ∃ u, portsNames ports.val q u) s s' := by
  simpa using hold_ports_loop _ rfl K S run

/-- What LP `n` names in the image: the packets of its ports. -/
def nodeNames (im : image.SimulationImage) (n : Node) (q : PacketId) (u : Use) : Prop := match n.kind with
  | .Host => ∃ h, im.host_states.val[n.state_slot.val]? = some h ∧ portNames h.queue.contents h.in_service q u
  | .Switch => ∃ s, im.switch_states.val[n.state_slot.val]? = some s ∧ portsNames s.queues.val q u

/-- The packets that the LPs from place `i` on name with their ports. -/
def portUses (im : image.SimulationImage) (i : Nat) : Uses := fun k q u => i ≤ k ∧ ∃ n, im.nodes.val[k]? = some n ∧ nodeNames im n q u

/-- **Each share got packets**, those of `gets`. -/
def Shared (ps : List Packet) (gets : Nat → PacketId → Prop) (a b : List (cpu.start.Share H M)) : Prop :=
  a.length = b.length ∧ ∀ (k : Nat) s s', a[k]? = some s → b[k]? = some s' → Grown ps (gets k) s s'

theorem Shared.congr {f g : Nat → PacketId → Prop} {a b : List (cpu.start.Share H M)} (K : Shared ps f a b) (all : ∀ k q, g k q ↔ f k q) : Shared ps g a b := by
  rwa [show g = f from funext fun k => funext fun q => propext (all k q)]

theorem Shared.refl {a : List (cpu.start.Share H M)} (S : ∀ s ∈ a, Sound ps s) : Shared ps (fun _ _ => False) a a :=
  ⟨rfl, fun k s s' one two => by cases one.symm.trans two; exact Grown.refl (S s (List.mem_of_getElem? one))⟩

theorem Shared.trans {f g : Nat → PacketId → Prop} {a b c : List (cpu.start.Share H M)} (one : Shared ps f a b) (two : Shared ps g b c) : Shared ps (fun k q => f k q ∨ g k q) a c :=
  ⟨one.1.trans two.1, fun k s s' here there => by
    have low : k < b.length := one.1 ▸ (List.getElem?_eq_some_iff.mp here).1
    exact (one.2 k s _ here (List.getElem?_eq_getElem low)).trans (two.2 k _ s' (List.getElem?_eq_getElem low) there)⟩

/-- One share changes. -/
theorem Shared.one {f : PacketId → Prop} {a : List (cpu.start.Share H M)} {k : Nat} {s s' : cpu.start.Share H M} (S : ∀ s ∈ a, Sound ps s) (at' : a[k]? = some s) (G : Grown ps f s s') :
    Shared ps (fun k' q => k' = k ∧ f q) a (a.set k s') := by
  refine ⟨by simp, fun k' x x' here there => ?_⟩
  by_cases eq : k' = k
  · subst eq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
    cases there; cases at'.symm.trans here
    exact G.congr fun q => by simp
  · rw [List.getElem?_set_ne (Ne.symm eq)] at there
    cases here.symm.trans there
    exact (Grown.refl (S x (List.mem_of_getElem? here))).congr fun q => by simp [eq]

theorem Shared.sound {f : Nat → PacketId → Prop} {a b : List (cpu.start.Share H M)} (K : Shared ps f a b) : ∀ s ∈ b, Sound ps s := fun s mem => by
  obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
  have low : k < a.length := K.1 ▸ (List.getElem?_eq_some_iff.mp at').1
  exact (K.2 k _ s (List.getElem?_eq_getElem low) at').sound

theorem share_ports_loop {im : image.SimulationImage} {l' : cpu.start.Listed} {shares' : Slice (cpu.start.Share H M)} (n : Nat) :
    ∀ {l : cpu.start.Listed} {shares : Slice (cpu.start.Share H M)} {i : Usize} {U : Uses}, im.nodes.val.length - i.val = n → Marks im.initial_packets.val U l →
      (∀ s ∈ shares.val, Sound im.initial_packets.val s) →
      cpu.start.share_ports_loop im.nodes im.host_states im.switch_states l shares im.initial_packets i = ok (.Ok (), l', shares') →
      Marks im.initial_packets.val (fun k q u => U k q u ∨ portUses im i.val k q u) l' ∧ Shared im.initial_packets.val (fun k q => ∃ u, portUses im i.val k q u) shares.val shares'.val := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l shares i U left K S run
    rw [cpu.start.share_ports_loop] at run
    split at run
    swap
    · rename_i done
      have gone : im.nodes.val.length ≤ i.val := by simpa using done
      have none' : ∀ k q u, ¬portUses im i.val k q u := by
        rintro k q u ⟨le, n, at', _⟩
        have := (List.getElem?_eq_some_iff.mp at').1
        omega
      cases same run
      exact ⟨K.congr fun k q u => by simp [none'], (Shared.refl S).congr fun k q => by simp [none']⟩
    rename_i inside
    obtain ⟨d, read, run⟩ := bound run
    obtain ⟨state, cast, run⟩ := bound run
    have state' : state.val = d.state_slot.val := by cases same cast; exact StoreProof.cast_u32 d.state_slot
    have here := vec_at read
    have low := (List.getElem?_eq_some_iff.mp here).1
    -- the scan of one LP, and the scans of the others
    have join : ∀ {l1 : cpu.start.Listed} {share share1 : cpu.start.Share H M} {j : Usize} {next' : Slice (cpu.start.Share H M)}, shares.val[i.val]? = some share → j.val = i.val + 1 →
        next'.val = shares.val.set i.val share1 → Marks im.initial_packets.val (U.join i.val (nodeNames im d)) l1 → Grown im.initial_packets.val (fun q => ∃ u, nodeNames im d q u) share share1 →
        cpu.start.share_ports_loop im.nodes im.host_states im.switch_states l1 next' im.initial_packets j = ok (.Ok (), l', shares') →
        Marks im.initial_packets.val (fun k q u => U k q u ∨ portUses im i.val k q u) l' ∧ Shared im.initial_packets.val (fun k q => ∃ u, portUses im i.val k q u) shares.val shares'.val := by
      intro l1 share share1 j next' at' step now K1 G1 run
      have first := Shared.one S at' G1
      rw [← now] at first
      obtain ⟨K2, G2⟩ := ih _ (by omega) rfl K1 first.sound run
      have split' : ∀ k q u, portUses im i.val k q u ↔ (k = i.val ∧ nodeNames im d q u) ∨ portUses im j.val k q u := by
        intro k q u
        unfold portUses
        rw [step]
        constructor
        · rintro ⟨le, n, at'', names⟩
          rcases Nat.eq_or_lt_of_le le with rfl | lt
          · cases here.symm.trans at''; exact .inl ⟨rfl, names⟩
          · exact .inr ⟨lt, n, at'', names⟩
        · rintro (⟨rfl, names⟩ | ⟨le, n, at'', names⟩)
          · exact ⟨Nat.le_refl _, d, here, names⟩
          · exact ⟨by omega, n, at'', names⟩
      exact ⟨K2.congr fun k q u => by rw [split', or_assoc], (first.trans G2).congr fun k q => by simp only [split', exists_or, exists_and_left]⟩
    obtain ⟨⟨nk, states⟩, long, run⟩ := bound run
    change (if state ≥ states then _ else _) = _ at run
    split at run
    · cases same run
    obtain ⟨⟨share, back⟩, borrow, run⟩ := bound run
    obtain ⟨at', write⟩ := lent borrow
    cases kind : d.kind with
    | Host =>
      rw [kind] at long
      cases same long
      simp only at run
      obtain ⟨h, readh, run⟩ := bound run
      obtain ⟨⟨a, b⟩, cut, run⟩ := bound run
      obtain ⟨⟨r, l1, s1⟩, one, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap
      · obtain ⟨r1, res, run⟩ := bound run
        cases same run
        exact absurd rfl (no_break res)
      simp only at run
      obtain ⟨j, step, run⟩ := bound run
      have readh := state' ▸ vec_at readh
      have names : ∀ q u, nodeNames im d q u ↔ portNames h.queue.contents h.in_service q u := fun q u => by simp [nodeNames, kind, readh]
      obtain ⟨K1, G1⟩ := hold_port_run (packets := alloc.vec.Vec.deref im.initial_packets) (by simpa [alloc.vec.Vec.deref] using K) (by simpa [alloc.vec.Vec.deref] using S _ (List.mem_of_getElem? at')) one
      rw [sliced cut] at K1 G1
      exact join at' (next step) (write _) ((by simpa [alloc.vec.Vec.deref] using K1 : Marks im.initial_packets.val _ l1).congr fun k q u => by simp only [Uses.join, names])
        ((by simpa [alloc.vec.Vec.deref] using G1 : Grown im.initial_packets.val _ share s1).congr fun q => by simp only [names]) run
    | Switch =>
      rw [kind] at long
      cases same long
      simp only at run
      obtain ⟨h, readh, run⟩ := bound run
      obtain ⟨⟨r, l1, s1⟩, one, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      swap
      · obtain ⟨r1, res, run⟩ := bound run
        cases same run
        exact absurd rfl (no_break res)
      simp only at run
      obtain ⟨j, step, run⟩ := bound run
      have readh := state' ▸ vec_at readh
      have names : ∀ q u, nodeNames im d q u ↔ portsNames h.queues.val q u := fun q u => by simp [nodeNames, kind, readh]
      obtain ⟨K1, G1⟩ := hold_ports_run (packets := alloc.vec.Vec.deref im.initial_packets) (by simpa [alloc.vec.Vec.deref] using K)
        (by simpa [alloc.vec.Vec.deref] using S _ (List.mem_of_getElem? at')) one
      simp only [alloc.vec.Vec.deref, Slice.from_val] at K1 G1
      exact join at' (next step) (write _) (K1.congr fun k q u => by simp only [Uses.join, names]) (G1.congr fun q => by simp only [names]) run

/-- **`share_ports` gives each LP the packets of its ports.** -/
theorem share_ports_run {im : image.SimulationImage} {l l' : cpu.start.Listed} {shares shares' : Slice (cpu.start.Share H M)} (K : Marks im.initial_packets.val U l)
    (S : ∀ s ∈ shares.val, Sound im.initial_packets.val s) (run : cpu.start.share_ports im l shares = ok (.Ok (), l', shares')) :
    Marks im.initial_packets.val (fun k q u => U k q u ∨ portUses im 0 k q u) l' ∧ Shared im.initial_packets.val (fun k q => ∃ u, portUses im 0 k q u) shares.val shares'.val := by
  simpa using share_ports_loop _ rfl K S run

end SetupProof
