import Proof.Round.Setup.Dealing

/-! # What the loader returns

The coordinator calls `share_all`, which collects a share for each LP. It deals the slots of the LPs to the workers, and each worker gets the shares of its slots. The worker calls `build_owned_lps`, which
opens an LP from each share with `new_local`. `Share` says what a share has, and `built` what the LPs of all workers together are. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at vec_at carried isTcpData seeding)

variable {H M T : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M} {im : image.SimulationImage} {toks : Tokens} {OP : core.ops.function.Fn T Usize Bool} {owned : T}

/-- **The uses of the packets in the image**: by its events and by the ports of its LPs. -/
def uses (im : image.SimulationImage) : Uses := fun k q u => eventUses im im.initial_events.val k q u ∨ portUses im 0 k q u

/-- **What the loader collects for the LP at place `k`.** -/
structure Share (P : fel.PendingHeap H) (F : fel.TimerMap M) (im : image.SimulationImage) (toks : Tokens) (k : Nat) (s : cpu.start.Share H M) : Prop where
  sound : Sound im.initial_packets.val s
  once : s.pinned.entries.Nodup
  /-- The event list has the events for this LP, inserted in the order of the image. -/
  futures : ∃ e, fel.FutureEvents.with_capacity P F 0#usize = ok e ∧ Filled P F (im.initial_events.val.filter (targets im k)) e s.futures
  /-- A packet is there if the LP uses it or keeps it. -/
  has : ∀ q, Has s q ↔ (∃ u, uses im k q u) ∨ q ∈ s.pinned.entries
  pins : ∀ q ∈ s.pinned.entries, ∃ p ∈ im.initial_packets.val, p.id = q ∧ Pins im (uses im) toks p k
  timers : ∀ p ∈ im.initial_packets.val, isTimer p = true → ∀ j : Usize, (p.id, j) ∈ toks.entries → j.val = k → p.id ∈ s.pinned.entries
  segments : s.tcp_segments.val = im.initial_packets.val.filter fun p => seeding im p && sourceAt im p.flow k

private theorem mut_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref_mut v).1.val = v.val ∧ ∀ s : Slice α, ((alloc.vec.Vec.deref_mut v).2 s).val = s.val := by
  refine ⟨?_, fun s => ?_⟩ <;> simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val]

/-- **`share_all` collects the share of each LP.** -/
theorem share_all_run (ids : (im.nodes.val.map (·.id)).Nodup) (every : ∀ k, OP.call owned k = ok true) {shares : alloc.vec.Vec (cpu.start.Share H M)} {count : U64}
    (run : cpu.start.share_all P F OP im owned = ok (.Ok (shares, count))) :
    ∃ toks, cpu.start.queue_pair_tokens im = ok toks ∧ shares.val.length = im.nodes.val.length ∧ (∀ (k : Nat) s, shares.val[k]? = some s → Share P F im toks k s) ∧
      ∀ p ∈ im.initial_packets.val, Skips (uses im) p ∨ ∃ (k : Nat) (s : cpu.start.Share H M), shares.val[k]? = some s ∧ p.id ∈ s.pinned.entries := by
  unfold cpu.start.share_all at run
  obtain ⟨r, list, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨l, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  swap
  · exact absurd rfl (no_break run)
  have K0 : Marks im.initial_packets.val (fun _ _ _ => False) l := by simpa [alloc.vec.Vec.deref, Slice.from_val] using list_packets_run list
  obtain ⟨blank, empty, run⟩ := bound run
  obtain ⟨long0, empty⟩ := empty_shares_run empty
  obtain ⟨⟨s1, back1⟩, lend1, run⟩ := bound run
  have ⟨val1, _⟩ := mut_val blank
  rw [same lend1] at val1
  obtain ⟨⟨r1, l1, s2⟩, events, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨n, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  swap
  · exact absurd rfl (no_break run)
  have back1' : ∀ s : Slice (cpu.start.Share H M), (back1 s).val = s.val := by have := (mut_val blank).2; rw [same lend1] at this; exact this
  have S0 : ∀ s ∈ s1.val, Sound im.initial_packets.val s := fun s mem => by
    have E := empty s (val1 ▸ mem)
    exact ⟨by simp [Keyed, E.packets], by simp [E.packets]⟩
  obtain ⟨K1, G1⟩ := share_events_run ids every K0 S0 events
  obtain ⟨⟨s3, back3⟩, lend3, run⟩ := bound run
  have ⟨val3, back3'⟩ := mut_val (back1 s2)
  rw [same lend3] at val3 back3'
  simp only [back1'] at val3 back3'
  obtain ⟨⟨r2, l2, s4⟩, ports, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  swap
  · exact absurd rfl (no_break run)
  obtain ⟨K2, G2⟩ := share_ports_run K1 (val3 ▸ G1.sound) ports
  rw [val3] at G2
  have G := G1.trans (G2.feeds (P := P) (F := F))
  obtain ⟨⟨s6, back6⟩, lend6, run⟩ := bound run
  have ⟨val6, back6'⟩ := mut_val (back3 s4)
  rw [same lend6] at val6 back6'
  simp only [back3'] at val6 back6'
  obtain ⟨⟨r3, s7⟩, packets, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  swap
  · exact absurd rfl (no_break run)
  cases same run
  -- the packets are the last to be looked at, and until then nothing is pinned
  have none' : ∀ s ∈ s4.val, s.pinned.entries = [] ∧ s.tcp_segments.val = [] := fun s mem => by
    obtain ⟨k, at'⟩ := List.mem_iff_getElem?.mp mem
    have low : k < s1.val.length := by have := (List.getElem?_eq_some_iff.mp at').1; have := G.1; omega
    have D := G.2 k _ s (List.getElem?_eq_getElem low) at'
    have E := empty s1.val[k] (by rw [← val1]; exact List.getElem_mem low)
    exact ⟨by rw [D.pinned, E.pinned], by rw [D.segments, E.segments]⟩
  obtain ⟨toks, tokens, long7, looked, kept⟩ := share_packets_run (U := uses im) ids (K2.congr fun k q u => by rw [false_or]; rfl) (fun s mem => by
    rw [val6] at mem; exact ⟨G.sound s mem, by simp [(none' s mem).1]⟩) packets
  refine ⟨toks, tokens, ?_, fun k s at' => ?_, by rw [back6']; exact kept⟩
  · rw [back6', ← long7, val6, ← G.1, val1, long0]; simp
  rw [back6'] at at'
  have low6 : k < s4.val.length := by rw [← val6, long7]; exact (List.getElem?_eq_some_iff.mp at').1
  have low1 : k < s1.val.length := by have := G.1; omega
  have L := looked k s4.val[k] s (by rw [val6]; exact List.getElem?_eq_getElem low6) at'
  have D := G.2 k _ _ (List.getElem?_eq_getElem low1) (List.getElem?_eq_getElem low6)
  have E := empty s1.val[k] (by rw [← val1]; exact List.getElem_mem low1)
  have ⟨pinned, segs⟩ := none' _ (List.getElem_mem low6)
  have has : ∀ q, Has s4.val[k] q ↔ ∃ u, uses im k q u := fun q => by
    rw [D.has]; simp [Has, E.packets, uses, exists_or]
  have pins : ∀ q ∈ s.pinned.entries, Has s q ∧ ∃ p ∈ im.initial_packets.val, p.id = q ∧ Pins im (uses im) toks p k := fun q mem => (L.pins q mem).resolve_left (by simp [pinned])
  exact ⟨L.sound, L.once, ⟨_, E.futures, by rw [L.futures]; simpa using D.futures⟩, fun q => ⟨fun h => (L.has q h).imp_left (has q).mp, fun h => h.elim (fun h => L.more q ((has q).mpr h)) fun h => (pins q h).1⟩,
    fun q mem => (pins q mem).2, L.timers, by rw [L.segments, segs]; rfl⟩

/-! ## The LPs -/

/-- The packets of a share, as an iterator that `new_local` reads. -/
abbrev reader (H M : Type) := cpu.start.OpenOpenedHM.open.closure.Insts.CoreOpsFunctionFnMutTupleOptionPacketDescriptor H M

theorem reads_all : ∀ (es : List (PacketId × Packet)), TcpProof.Bank.Reads (reader H M) ⟨es⟩ (es.map (·.2))
  | [] => .nil (t' := ⟨[]⟩) (by simp [cpu.start.OpenOpenedHM.open.closure.Insts.CoreOpsFunctionFnMutTupleOptionPacketDescriptor.call_mut,
      alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next])
  | e :: es => .cons (t' := ⟨es⟩) (by simp [cpu.start.OpenOpenedHM.open.closure.Insts.CoreOpsFunctionFnMutTupleOptionPacketDescriptor.call_mut,
      alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next]) (reads_all es)

/-- **The loader built the LP at place `k`** from the share `s`. -/
structure Built (im : image.SimulationImage) (mode : scalar.ObservationMode) (k : Nat) (s : cpu.start.Share H M) (lp : cpu.CpuLp H M) : Prop where
  slot : lp.lp_slot.val = k
  node : im.nodes.val[k]? = some lp.node
  state : scalar.TransitionState.new_local (reader H M) im lp.node ⟨s.packets.entries⟩ (alloc.vec.Vec.deref s.tcp_segments) mode = ok (.Ok lp.transitions)
  futures : lp.futures = s.futures
  pinned : lp.pinned_packets = s.pinned

theorem open_run {o o' : cpu.start.Opened H M} {k : Usize} {s : cpu.start.Share H M} (run : cpu.start.Opened.Insts.Days_executorCpuStartOpen.open o k s = ok (.Ok (), o')) :
    o'.input = o.input ∧ o'.observation_mode = o.observation_mode ∧ ∃ lp, o'.lps.val = o.lps.val ++ [lp] ∧ Built o.input o.observation_mode k.val s lp := by
  unfold cpu.start.Opened.Insts.Days_executorCpuStartOpen.open at run
  obtain ⟨n, read, run⟩ := bound run
  obtain ⟨it, into, run⟩ := bound run
  cases same into
  obtain ⟨r, make, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨y, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  swap
  · obtain ⟨r1, res, run⟩ := bound run
    cases same run
    exact absurd rfl (no_break res)
  obtain ⟨v, push, run⟩ := bound run
  cases same run
  exact ⟨rfl, rfl, _, pushed push, rfl, vec_at read, make, rfl, rfl⟩

/-- `build_owned_lps` opens one LP for each share that it gets, in their order. -/
theorem open_run_all {mode : scalar.ObservationMode} {got : alloc.vec.Vec (Usize × cpu.start.Share H M)} {lps : alloc.vec.Vec (cpu.CpuLp H M)}
    (run : cpu.start.build_owned_lps P F im mode got = ok (.Ok lps)) : List.Forall₂ (fun e lp => Built im mode e.1.val e.2 lp) got.val lps.val := by
  have loop : ∀ (l : List (Usize × cpu.start.Share H M)) {it : alloc.vec.into_iter.IntoIter (Usize × cpu.start.Share H M)} {o o' : cpu.start.Opened H M}, it.val = l →
      cpu.start.open_owned_loop (cpu.start.Opened.Insts.Days_executorCpuStartOpen H M) it o = ok (.Ok (), o') →
      ∃ more, o'.lps.val = o.lps.val ++ more ∧ List.Forall₂ (fun e lp => Built o.input o.observation_mode e.1.val e.2 lp) l more := by
    intro l
    induction l with
    | nil =>
      intro it o o' rest run
      rw [cpu.start.open_owned_loop] at run
      obtain ⟨⟨x, it'⟩, step, run⟩ := bound run
      rcases next_run step with ⟨_, rfl⟩ | ⟨x, rfl, eq⟩
      · cases same run; exact ⟨[], by simp, .nil⟩
      · rw [rest] at eq; cases eq
    | cons y l ih =>
      intro it o o' rest run
      rw [cpu.start.open_owned_loop] at run
      obtain ⟨⟨x, it'⟩, step, run⟩ := bound run
      rcases next_run step with ⟨none', _⟩ | ⟨x, rfl, eq⟩
      · rw [rest] at none'; cases none'
      obtain ⟨rfl, rfl⟩ := List.cons.inj (rest.symm.trans eq)
      obtain ⟨⟨r, o1⟩, one, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      swap
      · obtain ⟨r1, res, run⟩ := bound run
        cases same run
        exact absurd rfl (no_break res)
      obtain ⟨input, mode, lp, lps, built⟩ := open_run one
      obtain ⟨more, all, rest⟩ := ih rfl run
      rw [input, mode] at rest
      exact ⟨lp :: more, by rw [all, lps, List.append_assoc]; rfl, .cons built rest⟩
  unfold cpu.start.build_owned_lps at run
  obtain ⟨⟨r, o⟩, opened, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  swap
  · exact absurd rfl (no_break run)
  cases same run
  unfold cpu.start.open_owned at opened
  obtain ⟨it, into, opened⟩ := bound opened
  cases same into
  obtain ⟨more, eq, all⟩ := loop _ rfl opened
  rwa [show o.lps.val = more by simpa [alloc.vec.Vec.with_capacity] using eq]

/-! ## The LPs of all workers -/

/-- The list that is dealt: each slot with the number of its node, in the order of the image. -/
def Numbered (im : image.SimulationImage) (slots : List (Usize × event.NodeId)) : Prop :=
  slots.map (fun e => (e.1.val, e.2)) = im.nodes.val.zipIdx.map fun e => (e.2, e.1.id)

/-- **What a worker gets**: for each slot that was dealt to it (`mine`), the slot and its share, in the same order. -/
def Given (shares : List (cpu.start.Share H M)) (mine : List (Usize × event.NodeId)) (got : List (Usize × cpu.start.Share H M)) : Prop :=
  List.Forall₂ (fun e g => g.1 = e.1 ∧ shares[e.1.val]? = some g.2) mine got

/-- The LPs of all workers, one worker after the other. -/
abbrev together {n : Nat} (parts : Fin n → alloc.vec.Vec (cpu.CpuLp H M)) : List (cpu.CpuLp H M) := (List.finRange n).flatMap fun w => (parts w).val

/-- **The LPs `lps` are those of the image**: each slot has one LP, and the LP was opened with the share of its slot. Each packet of the image is pinned in some LP, or the loader leaves it alone. -/
structure Complete (P : fel.PendingHeap H) (F : fel.TimerMap M) (im : image.SimulationImage) (mode : scalar.ObservationMode) (toks : Tokens) (lps : List (cpu.CpuLp H M)) : Prop where
  tokens : cpu.start.queue_pair_tokens im = ok toks
  slots : (lps.map (·.lp_slot.val)).Perm (List.range im.nodes.val.length)
  each : ∀ lp ∈ lps, ∃ s, Share P F im toks lp.lp_slot.val s ∧ Built im mode lp.lp_slot.val s lp
  kept : ∀ p ∈ im.initial_packets.val, Skips (uses im) p ∨ ∃ lp ∈ lps, p.id ∈ lp.pinned_packets.entries

/-- Each slot of the image has an LP. -/
theorem Complete.at {mode : scalar.ObservationMode} {lps : List (cpu.CpuLp H M)} (L : Complete P F im mode toks lps) {k : Nat} (low : k < im.nodes.val.length) : ∃ lp ∈ lps, lp.lp_slot.val = k :=
  List.mem_map.mp (L.slots.mem_iff.mpr (List.mem_range.mpr low))

theorem Numbered.slots {slots : List (Usize × event.NodeId)} (all : Numbered im slots) : slots.map (·.1.val) = List.range im.nodes.val.length := by
  have := congrArg (List.map Prod.fst) all
  rw [List.map_map, List.map_map] at this
  rw [List.range_eq_range', ← List.zipIdx_map_snd]
  exact this

theorem Numbered.node {slots : List (Usize × event.NodeId)} (all : Numbered im slots) {e : Usize × event.NodeId} (mem : e ∈ slots) : ∃ n, im.nodes.val[e.1.val]? = some n ∧ n.id = e.2 := by
  have : (e.1.val, e.2) ∈ im.nodes.val.zipIdx.map fun e => (e.2, e.1.id) := all ▸ List.mem_map_of_mem mem
  obtain ⟨⟨n, k⟩, inside, eq⟩ := List.mem_map.mp this
  obtain ⟨place, id⟩ := Prod.mk.inj eq
  exact ⟨n, place ▸ List.mem_zipIdx_iff_getElem?.mp inside, id⟩

/-- The LPs that a worker opens, beside the slots that were dealt to it. -/
theorem opens_run {shares : List (cpu.start.Share H M)} {mine : alloc.vec.Vec (Usize × event.NodeId)} {got : alloc.vec.Vec (Usize × cpu.start.Share H M)} {mode : scalar.ObservationMode}
    {lps : alloc.vec.Vec (cpu.CpuLp H M)} (gives : Given shares mine.val got.val) (opens : cpu.start.build_owned_lps P F im mode got = ok (.Ok lps)) :
    List.Forall₂ (fun e lp => ∃ s, shares[e.1.val]? = some s ∧ Built im mode e.1.val s lp) mine.val lps.val := by
  have all := open_run_all opens
  unfold Given at gives
  generalize lps.val = l, mine.val = m, got.val = g at all gives ⊢
  induction gives generalizing l with
  | nil => cases all; exact .nil
  | cons one _ ih =>
    cases all with | cons built rest =>
    exact .cons ⟨_, one.2, one.1 ▸ built⟩ (ih _ rest)

/-- The lists that `deal` returned are the lists of the workers. -/
theorem dealt_lists {α : Type} {n : Nat} {lists : List α} {mine : Fin n → α} (long : lists.length = n) (starts : ∀ w, lists[w.val]? = some (mine w)) : lists = (List.finRange n).map mine := by
  refine List.ext_getElem (by simp [long]) fun k low _ => ?_
  have := starts ⟨k, long ▸ low⟩
  rw [List.getElem?_eq_getElem low] at this
  simpa using this

/-- **What the workers have after the calls of `build_owned_lps`.** The coordinator called `share_all` for all LPs, and `deal` for the list of all slots. Worker `w` got the shares of the slots `mine w`
    and opened the LPs `parts w`. Then the workers together have one LP for each slot. -/
theorem built (ids : (im.nodes.val.map (·.id)).Nodup) (every : ∀ k, OP.call owned k = ok true) {shares : alloc.vec.Vec (cpu.start.Share H M)} {count : U64}
    (share : cpu.start.share_all P F OP im owned = ok (.Ok (shares, count))) {slots : alloc.vec.Vec (Usize × event.NodeId)} (all : Numbered im slots.val)
    {n : Usize} {loads : Option (Slice U128)} {lists : alloc.vec.Vec (alloc.vec.Vec (Usize × event.NodeId))} (deals : cpu.start.deal dealing slots loads n = ok lists)
    {mine : Fin n.val → alloc.vec.Vec (Usize × event.NodeId)} (starts : ∀ w, lists.val[w.val]? = some (mine w))
    {got : Fin n.val → alloc.vec.Vec (Usize × cpu.start.Share H M)} (gives : ∀ w, Given shares.val (mine w).val (got w).val)
    {mode : scalar.ObservationMode} {parts : Fin n.val → alloc.vec.Vec (cpu.CpuLp H M)} (opens : ∀ w, cpu.start.build_owned_lps P F im mode (got w) = ok (.Ok (parts w))) :
    ∃ toks, Complete P F im mode toks (together parts) := by
  obtain ⟨toks, tokens, long, each, kept⟩ := share_all_run ids every share
  obtain ⟨long', perm⟩ := deal_run deals
  rw [dealt_lists long' starts, flat, List.flatMap_map] at perm
  have run := fun w => opens_run (gives w) (opens w)
  have places : ∀ w, (parts w).val.map (·.lp_slot.val) = (mine w).val.map (·.1.val) := fun w => by
    have := run w
    generalize (parts w).val = l, (mine w).val = m at this
    induction this with
    | nil => rfl
    | cons one _ ih => obtain ⟨_, _, B⟩ := one; rw [List.map_cons, List.map_cons, ih, B.slot]
  have slots' : ((together parts).map (·.lp_slot.val)).Perm (List.range im.nodes.val.length) := by
    rw [← all.slots, List.map_flatMap, List.flatMap_congr fun w _ => places w, ← List.map_flatMap]
    exact perm.map _
  have open' : ∀ lp ∈ together parts, ∃ s, shares.val[lp.lp_slot.val]? = some s ∧ Built im mode lp.lp_slot.val s lp := fun lp mem => by
    obtain ⟨w, _, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨i, at'⟩ := List.getElem?_of_mem mem
    obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp at'
    obtain ⟨s, here, B⟩ := (List.forall₂_iff_get.mp (run w)).2 i ((run w).length_eq ▸ low) low
    simp only [List.get_eq_getElem, is] at B
    rw [B.slot]
    exact ⟨s, here, B⟩
  refine ⟨toks, tokens, slots', fun lp mem => ?_, fun p mem => (kept p mem).imp_right ?_⟩
  · obtain ⟨s, here, B⟩ := open' lp mem
    exact ⟨s, each _ s here, B⟩
  · rintro ⟨k, s, here, pinned⟩
    obtain ⟨lp, mem', slot⟩ := List.mem_map.mp (slots'.mem_iff.mpr (List.mem_range.mpr (long ▸ (List.getElem?_eq_some_iff.mp here).1)))
    obtain ⟨s', here', B⟩ := open' lp mem'
    rw [slot] at here'
    cases here.symm.trans here'
    exact ⟨lp, mem', B.pinned ▸ pinned⟩

end SetupProof
