import Proof.Round.Setup.Lists

/-! # What the loader returns

`share_all` collects a share for each LP, and `open_owned` builds the LP from it with `new_local`. `Share` says what a share has, and `built` what `build_owned_lps` returns when it builds all LPs, as
the default multicore run does (`cpu.rs`, `initialize_lps`). -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at vec_at carried isTcpData)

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
  segments : s.tcp_segments.val = im.initial_packets.val.filter fun p => isTcpData p && sourceAt im p.flow k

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

theorem open_owned_run (every : ∀ k, OP.call owned k = ok true) {o o' : cpu.start.Opened H M} {a b : Slice (cpu.start.Share H M)}
    (run : cpu.start.open_owned P F (cpu.start.Opened.Insts.Days_executorCpuStartOpen H M) OP o owned a = ok (.Ok (), o', b)) :
    ∃ more : List (cpu.CpuLp H M), o'.lps.val = o.lps.val ++ more ∧ List.Forall₂ (fun (e : cpu.start.Share H M × Nat) lp => Built o.input o.observation_mode e.2 e.1 lp) a.val.zipIdx more := by
  have loop : ∀ (n : Nat) {o : cpu.start.Opened H M} {a : Slice (cpu.start.Share H M)} {i : Usize}, a.val.length - i.val = n →
      cpu.start.open_owned_loop P F (cpu.start.Opened.Insts.Days_executorCpuStartOpen H M) OP o owned a i = ok (.Ok (), o', b) →
      ∃ more : List (cpu.CpuLp H M), o'.lps.val = o.lps.val ++ more ∧
        List.Forall₂ (fun (e : cpu.start.Share H M × Nat) lp => Built o.input o.observation_mode e.2 e.1 lp) ((a.val.drop i.val).zipIdx i.val) more := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro o a i left run
      rw [cpu.start.open_owned_loop] at run
      split at run
      swap
      · rename_i done
        have gone : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using done)
        rw [gone]
        cases same run
        exact ⟨[], by simp, .nil⟩
      obtain ⟨b1, call, run⟩ := bound run
      cases same (call.symm.trans (every i))
      obtain ⟨⟨s, back⟩, borrow, run⟩ := bound run
      obtain ⟨at', write⟩ := lent borrow
      obtain ⟨s1, make, run⟩ := bound run
      obtain ⟨⟨r, o1⟩, one, run⟩ := bound run
      obtain ⟨c, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      swap
      · obtain ⟨r1, res, run⟩ := bound run
        cases same run
        exact absurd rfl (no_break res)
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      obtain ⟨low, at''⟩ := List.getElem?_eq_some_iff.mp at'
      obtain ⟨input, mode, lp, lps, built⟩ := open_run one
      obtain ⟨more, all, rest⟩ := ih _ (by rw [write, List.length_set]; omega) rfl run
      refine ⟨lp :: more, by rw [all, lps, List.append_assoc]; rfl, ?_⟩
      rw [List.drop_eq_getElem_cons low, List.zipIdx_cons, at'']
      refine .cons built ?_
      rw [input, mode, write, List.drop_set_of_lt (by omega), step] at rest
      exact rest
  simpa using loop _ rfl run

/-- **What `build_owned_lps` returns** when it builds every LP: one LP for each node, in the order of the image, each from its share.
    Each packet of the image is pinned in some share, or the loader leaves it alone. -/
theorem built (ids : (im.nodes.val.map (·.id)).Nodup) (every : ∀ k, OP.call owned k = ok true) {mode : scalar.ObservationMode} {lps : alloc.vec.Vec (cpu.CpuLp H M)} {count : U64}
    (run : cpu.start.build_owned_lps P F OP im mode owned = ok (.Ok (lps, count))) :
    ∃ (toks : Tokens) (shares : List (cpu.start.Share H M)), cpu.start.queue_pair_tokens im = ok toks ∧ lps.val.length = im.nodes.val.length ∧ shares.length = im.nodes.val.length ∧
      (∀ (k : Nat) lp, lps.val[k]? = some lp → ∃ s, shares[k]? = some s ∧ Share P F im toks k s ∧ Built im mode k s lp) ∧
      ∀ p ∈ im.initial_packets.val, Skips (uses im) p ∨ ∃ (k : Nat) (s : cpu.start.Share H M), shares[k]? = some s ∧ p.id ∈ s.pinned.entries := by
  unfold cpu.start.build_owned_lps at run
  obtain ⟨r, all, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨shares, n⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  swap
  · exact absurd rfl (no_break run)
  obtain ⟨⟨s, back⟩, lend, run⟩ := bound run
  have val := (mut_val shares).1
  rw [same lend] at val
  obtain ⟨⟨r1, o, b⟩, opened, run⟩ := bound run
  obtain ⟨c, branch, run⟩ := bound run
  rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  swap
  · exact absurd rfl (no_break run)
  cases same run
  obtain ⟨toks, tokens, long, each, kept⟩ := share_all_run ids every all
  obtain ⟨more, eq, lps⟩ := open_owned_run every opened
  rw [val] at lps
  have eq : o.lps.val = more := by simpa using eq
  have count : more.length = shares.val.length := by rw [← lps.length_eq]; simp
  refine ⟨toks, shares.val, tokens, by rw [eq, count, long], long, fun k lp at' => ?_, kept⟩
  rw [eq] at at'
  have low := (List.getElem?_eq_some_iff.mp at').1
  have low' : k < shares.val.length := count ▸ low
  have B := (List.forall₂_iff_get.mp lps).2 k (by simpa using low') low
  simp only [List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add, (List.getElem?_eq_some_iff.mp at').2] at B
  exact ⟨_, List.getElem?_eq_getElem low', each k _ (List.getElem?_eq_getElem low'), B⟩

end SetupProof
