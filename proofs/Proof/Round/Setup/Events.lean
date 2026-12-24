import Proof.Round.Setup.Hold

/-! # How the loader shares the events of the image

`share_events` inserts each event of the image into the event list of its LP, in the order of the image, and gives the LP the packet that the event names. A timeout names no packet that the LP
needs. `Fed` says what this does to one share, and `Feeds` what it does to all. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at vec_at carried)

abbrev Raw := event.Event

variable {H M T : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M} {ps : List Packet} {U : Uses} {im : image.SimulationImage}

/-- **The calls of `insert`** that take the event list `s` to `t`: one for each event, in this order, and each returns `Ok`. -/
inductive Filled (P : fel.PendingHeap H) (F : fel.TimerMap M) : List Raw → fel.FutureEvents H M → fel.FutureEvents H M → Prop
  | nil {s} : Filled P F [] s s
  | cons {e es s t u} (one : fel.FutureEvents.insert P F s e = ok (.Ok (), t)) (rest : Filled P F es t u) : Filled P F (e :: es) s u

theorem Filled.append {es fs : List Raw} {s t u : fel.FutureEvents H M} (one : Filled P F es s t) (two : Filled P F fs t u) : Filled P F (es ++ fs) s u := by
  induction one with
  | nil => exact two
  | cons one _ ih => exact .cons one (ih two)

/-- **A share got packets and events.** -/
structure Fed (P : fel.PendingHeap H) (F : fel.TimerMap M) (ps : List Packet) (gets : PacketId → Prop) (es : List Raw) (s s' : cpu.start.Share H M) : Prop where
  sound : Sound ps s'
  has : ∀ q, Has s' q ↔ Has s q ∨ gets q
  futures : Filled P F es s.futures s'.futures
  pinned : s'.pinned = s.pinned
  segments : s'.tcp_segments = s.tcp_segments

theorem Grown.fed {gets : PacketId → Prop} {s s' : cpu.start.Share H M} (G : Grown ps gets s s') : Fed P F ps gets [] s s' :=
  ⟨G.sound, G.has, by rw [G.futures]; exact .nil, G.pinned, G.segments⟩

theorem Fed.trans {f g : PacketId → Prop} {es fs : List Raw} {a b c : cpu.start.Share H M} (one : Fed P F ps f es a b) (two : Fed P F ps g fs b c) :
    Fed P F ps (fun q => f q ∨ g q) (es ++ fs) a c :=
  ⟨two.sound, fun q => by rw [two.has, one.has, or_assoc], one.futures.append two.futures, two.pinned.trans one.pinned, two.segments.trans one.segments⟩

theorem Fed.congr {f g : PacketId → Prop} {es fs : List Raw} {a b : cpu.start.Share H M} (K : Fed P F ps f es a b) (all : ∀ q, g q ↔ f q) (eq : fs = es) : Fed P F ps g fs a b := by
  rwa [show g = f from funext fun q => propext (all q), eq]

/-- **Each share got packets and events.** -/
def Feeds (P : fel.PendingHeap H) (F : fel.TimerMap M) (ps : List Packet) (gets : Nat → PacketId → Prop) (evs : Nat → List Raw) (a b : List (cpu.start.Share H M)) : Prop :=
  a.length = b.length ∧ ∀ (k : Nat) s s', a[k]? = some s → b[k]? = some s' → Fed P F ps (gets k) (evs k) s s'

theorem Shared.feeds {gets : Nat → PacketId → Prop} {a b : List (cpu.start.Share H M)} (S : Shared ps gets a b) : Feeds P F ps gets (fun _ => []) a b :=
  ⟨S.1, fun k s s' one two => (S.2 k s s' one two).fed⟩

theorem Feeds.trans {f g : Nat → PacketId → Prop} {es fs : Nat → List Raw} {a b c : List (cpu.start.Share H M)} (one : Feeds P F ps f es a b) (two : Feeds P F ps g fs b c) :
    Feeds P F ps (fun k q => f k q ∨ g k q) (fun k => es k ++ fs k) a c :=
  ⟨one.1.trans two.1, fun k s s' here there => by
    have low : k < b.length := one.1 ▸ (List.getElem?_eq_some_iff.mp here).1
    exact (one.2 k s _ here (List.getElem?_eq_getElem low)).trans (two.2 k _ s' (List.getElem?_eq_getElem low) there)⟩

theorem Feeds.congr {f g : Nat → PacketId → Prop} {es fs : Nat → List Raw} {a b : List (cpu.start.Share H M)} (K : Feeds P F ps f es a b) (all : ∀ k q, g k q ↔ f k q) (eq : ∀ k, fs k = es k) :
    Feeds P F ps g fs a b := by
  rwa [show g = f from funext fun k => funext fun q => propext (all k q), show fs = es from funext eq]

theorem Feeds.sound {f : Nat → PacketId → Prop} {es : Nat → List Raw} {a b : List (cpu.start.Share H M)} (K : Feeds P F ps f es a b) : ∀ s ∈ b, Sound ps s := fun s mem => by
  obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
  have low : k < a.length := K.1 ▸ (List.getElem?_eq_some_iff.mp at').1
  exact (K.2 k _ s (List.getElem?_eq_getElem low) at').sound

/-- One share changes. -/
theorem Feeds.one {f : PacketId → Prop} {es : List Raw} {a : List (cpu.start.Share H M)} {k : Nat} {s s' : cpu.start.Share H M} (S : ∀ s ∈ a, Sound ps s) (at' : a[k]? = some s)
    (G : Fed P F ps f es s s') : Feeds P F ps (fun k' q => k' = k ∧ f q) (fun k' => if k' = k then es else []) a (a.set k s') := by
  refine ⟨by simp, fun k' x x' here there => ?_⟩
  by_cases eq : k' = k
  · subst eq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
    cases there; cases at'.symm.trans here
    exact G.congr (fun q => by simp) (by simp)
  · rw [List.getElem?_set_ne (Ne.symm eq)] at there
    cases here.symm.trans there
    exact (Grown.refl (S x (List.mem_of_getElem? here))).fed.congr (fun q => by simp [eq]) (by simp [eq])

/-! ## Which LP -/

/-- LP `k` is the target of event `e`. -/
def targets (im : image.SimulationImage) (k : Nat) (e : Raw) : Bool := (im.nodes.val[k]?).any fun n => decide (n.id = e.target)

/-- `slot_of` returns the place of an LP. -/
theorem slot_run {node : event.NodeId} {k : Usize} (run : cpu.start.slot_of im node = ok (.Ok k)) : ∃ n, im.nodes.val[k.val]? = some n ∧ n.id = node := by
  unfold cpu.start.slot_of cpu.node_slot at run
  obtain ⟨o, look, run⟩ := bound run
  obtain ⟨slot, cast, look⟩ := bound look
  cases same cast
  dsimp only at look
  split at look
  swap
  · cases same look; cases same run
  obtain ⟨n, read, look⟩ := bound look
  obtain ⟨b, test, look⟩ := bound look
  cases b with
  | false => cases same look; cases same run
  | true =>
    cases same look; cases same run
    exact ⟨n, vec_at read, by simpa [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] using test⟩

/-- The place of an LP with this id. -/
theorem place_one (ids : (im.nodes.val.map (·.id)).Nodup) {node : event.NodeId} {k : Nat} {n : Node} (at' : im.nodes.val[k]? = some n) (own : n.id = node) (j : Nat) :
    (im.nodes.val[j]?).any (fun n => decide (n.id = node)) = decide (j = k) := by
  rw [Bool.eq_iff_iff]
  simp only [Option.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n', there, eq⟩
    have low := List.getElem?_eq_some_iff.mp at'
    have low' := List.getElem?_eq_some_iff.mp there
    exact (List.Nodup.getElem_inj_iff ids (hi := by simpa using low'.1) (hj := by simpa using low.1)).mp (by simp [low.2, low'.2, own, eq])
  · rintro rfl; exact ⟨n, at', own⟩

/-! ## The events -/

/-- How an event uses the packet that it names. -/
def useOf : event.EventKind → Use
  | .PacketArrival => .Waits
  | .RemoteArrival => .Waits
  | .PacingTimer => .Waits
  | .TxComplete => .Completes
  | .TxReady => .Other
  | .RetransmissionTimeout => .Other

/-- What the events `es` use: each LP the packets of the events for it, but not that of a timeout. -/
def eventUses (im : image.SimulationImage) (es : List Raw) : Uses := fun k q u => ∃ e ∈ es, targets im k e = true ∧ e.kind ≠ .RetransmissionTimeout ∧ e.payload = q ∧ u = useOf e.kind

private theorem not_timeout {k : event.EventKind} {b : Bool} (run : core.cmp.PartialEq.ne.trait_default event.EventKind.Insts.CoreCmpPartialEqEventKind k .RetransmissionTimeout = ok b) :
    b = true ↔ k ≠ .RetransmissionTimeout := by
  cases k <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, event.EventKind.Insts.CoreCmpPartialEqEventKind.eq,
    event.EventKind.read_discriminant] at run ⊢ <;> exact run

variable {OP : core.ops.function.Fn T Usize Bool} {owned : T}

theorem share_events_loop (ids : (im.nodes.val.map (·.id)).Nodup) (every : ∀ k, OP.call owned k = ok true) {l' : cpu.start.Listed} {shares' : Slice (cpu.start.Share H M)} {count : U64} (n : Nat) :
    ∀ {l : cpu.start.Listed} {shares : Slice (cpu.start.Share H M)} {keys : alloc.collections.btree.set.BTreeSet event.EventKey alloc.alloc.Global} {events : U64} {i : Usize} {U : Uses},
      im.initial_events.val.length - i.val = n → Marks im.initial_packets.val U l → (∀ s ∈ shares.val, Sound im.initial_packets.val s) →
      cpu.start.share_events_loop P F OP im.stop_time_ns im.nodes im.host_states im.switch_states im.flows im.initial_packets im.links im.channels im.initial_events im.seed im.stage_joins
        im.seeded_all_to_alls im.stage_streams im.spray owned l shares im.initial_packets keys events i = ok (.Ok count, l', shares') →
      Marks im.initial_packets.val (fun k q u => U k q u ∨ eventUses im (im.initial_events.val.drop i.val) k q u) l' ∧
        Feeds P F im.initial_packets.val (fun k q => ∃ u, eventUses im (im.initial_events.val.drop i.val) k q u) (fun k => (im.initial_events.val.drop i.val).filter (targets im k)) shares.val shares'.val := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l shares keys events i U left K S run
    rw [cpu.start.share_events_loop] at run
    split at run
    swap
    · rename_i done
      have none' : im.initial_events.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using done)
      cases same run
      rw [none']
      exact ⟨K.congr fun k q u => by simp [eventUses], (Shared.refl S).feeds.congr (fun k q => by simp [eventUses]) fun k => rfl⟩
    obtain ⟨e, read, run⟩ := bound run
    obtain ⟨⟨b, keys1⟩, _, run⟩ := bound run
    cases b with
    | false => cases same run
    | true =>
    obtain ⟨r, find, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨k, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    swap
    · obtain ⟨r1, res, run⟩ := bound run
      cases same run
      exact absurd rfl (no_break res)
    obtain ⟨d, place, own⟩ := slot_run find
    have mine : ∀ j, targets im j e = decide (j = k.val) := place_one ids place own
    obtain ⟨b1, call, run⟩ := bound run
    cases same (call.symm.trans (every k))
    obtain ⟨⟨share, back⟩, borrow, run⟩ := bound run
    obtain ⟨at', write⟩ := lent borrow
    obtain ⟨⟨r1, fe⟩, push, run⟩ := bound run
    obtain ⟨c, branch, run⟩ := bound run
    rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    swap
    · obtain ⟨r1, res, run⟩ := bound run
      cases same run
      exact absurd rfl (no_break res)
    obtain ⟨events1, _, run⟩ := bound run
    obtain ⟨b2, test, run⟩ := bound run
    have test := not_timeout test
    obtain ⟨low, at''⟩ := List.getElem?_eq_some_iff.mp (vec_at read)
    have rest : ∀ {j : Usize}, j.val = i.val + 1 → im.initial_events.val.drop i.val = e :: im.initial_events.val.drop j.val := fun step => by rw [step, List.drop_eq_getElem_cons low, at'']
    have split' : ∀ {j : Usize}, j.val = i.val + 1 → ∀ k' q u, eventUses im (im.initial_events.val.drop i.val) k' q u ↔
        (k' = k.val ∧ e.kind ≠ .RetransmissionTimeout ∧ q = e.payload ∧ u = useOf e.kind) ∨ eventUses im (im.initial_events.val.drop j.val) k' q u := fun step k' q u => by
      rw [rest step]
      simp only [eventUses, List.mem_cons, exists_eq_or_imp, mine, decide_eq_true_eq, eq_comm (a := q)]
    have filter' : ∀ {j : Usize}, j.val = i.val + 1 → ∀ k', (im.initial_events.val.drop i.val).filter (targets im k') =
        (if k' = k.val then [e] else []) ++ (im.initial_events.val.drop j.val).filter (targets im k') := fun step k' => by
      rw [rest step, List.filter_cons, mine]
      by_cases eq : k' = k.val <;> simp [eq]
    have before := S share (List.mem_of_getElem? at')
    -- the share with the event
    have fed : Fed P F im.initial_packets.val (fun _ => False) [e] share { share with futures := fe } :=
      ⟨⟨before.keyed, before.real⟩, fun q => by simp [Has], .cons push .nil, rfl, rfl⟩
    cases kind : b2 with
    | false =>
      rw [kind] at run test
      have late : e.kind = .RetransmissionTimeout := by simpa using test.symm
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      have first := Feeds.one S at' fed
      rw [← write] at first
      obtain ⟨K2, G2⟩ := ih _ (by omega) rfl K first.sound run
      exact ⟨K2.congr fun k' q u => by simp [split' step, late], (first.trans G2).congr (fun k' q => by simp [split' step, late]) (filter' step)⟩
    | true =>
      rw [kind] at run test
      have early : e.kind ≠ .RetransmissionTimeout := by simpa using test.symm
      obtain ⟨used, how, run⟩ := bound run
      have how : used = useOf e.kind := by cases is : e.kind <;> rw [is] at how <;> exact (same how).symm
      obtain ⟨⟨share1, back1⟩, borrow1, run⟩ := bound run
      obtain ⟨at1, write1⟩ := lent borrow1
      rw [write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at at1
      cases at1
      obtain ⟨⟨r2, l1, share2⟩, held, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      swap
      · obtain ⟨r1, res, run⟩ := bound run
        cases same run
        exact absurd rfl (no_break res)
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      obtain ⟨K1, G1⟩ := hold_run (packets := alloc.vec.Vec.deref im.initial_packets) (by simpa [alloc.vec.Vec.deref] using K) (by simpa [alloc.vec.Vec.deref] using fed.sound) held
      simp only [alloc.vec.Vec.deref, Slice.from_val] at K1 G1
      have first := Feeds.one S at' (fed.trans G1.fed)
      rw [show shares.val.set k.val share2 = (back1 share2).val by rw [write1, write, List.set_set]] at first
      obtain ⟨K2, G2⟩ := ih _ (by omega) rfl K1 first.sound run
      refine ⟨K2.congr fun k' q u => ?_, (first.trans G2).congr (fun k' q => ?_) fun k' => ?_⟩
      · rw [split' step, how]; simp only [Uses.add, early, ne_eq, not_false_eq_true, true_and, or_assoc]
      · simp only [split' step, exists_or, early, ne_eq, not_false_eq_true, true_and, false_or]
        refine or_congr_left ⟨fun ⟨u, a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨_, a, b, rfl⟩⟩
      · rw [filter' step]; rfl

/-- **`share_events` gives each LP its events, and the packets that they name.** -/
theorem share_events_run (ids : (im.nodes.val.map (·.id)).Nodup) (every : ∀ k, OP.call owned k = ok true) {l l' : cpu.start.Listed} {shares shares' : Slice (cpu.start.Share H M)} {count : U64}
    (K : Marks im.initial_packets.val U l) (S : ∀ s ∈ shares.val, Sound im.initial_packets.val s) (run : cpu.start.share_events P F OP im owned l shares = ok (.Ok count, l', shares')) :
    Marks im.initial_packets.val (fun k q u => U k q u ∨ eventUses im im.initial_events.val k q u) l' ∧
      Feeds P F im.initial_packets.val (fun k q => ∃ u, eventUses im im.initial_events.val k q u) (fun k => im.initial_events.val.filter (targets im k)) shares.val shares'.val := by
  unfold cpu.start.share_events at run
  obtain ⟨keys, _, run⟩ := bound run
  simpa using share_events_loop ids every _ rfl K S run

end SetupProof
