import Proof.Round.Setup.Pin
import Proof.Dispatch.Senders

/-! # The start and the end of the loader's scan

`list_packets` lists the packets of the image, `empty_shares` makes one empty share per LP, `queue_pair_tokens` maps each timer packet of a queue pair to a host that names it, and `share_packets` looks
at every packet of the image. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (bound same next slice_at vec_at carried isTcpData)

variable {H M : Type} {P : fel.PendingHeap H} {F : fel.TimerMap M} {ps : List Packet} {U : Uses} {im : image.SimulationImage} {toks : Tokens}

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {a : α} (run : alloc.vec.Vec.push v a = ok w) : w.val = v.val ++ [a] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases same run; simp
  · simp at run

/-- One call of `next` on the iterator of a list. -/
theorem next_run {α : Type} {it it' : alloc.vec.into_iter.IntoIter α} {o : Option α} (run : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o, it')) :
    (it.val = [] ∧ o = none) ∨ ∃ x, o = some x ∧ it.val = x :: it'.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at run
  split at run
  · next none' => cases same run; exact .inl ⟨none', rfl⟩
  · next x rest eq => cases same run; refine .inr ⟨x, rfl, eq.trans ?_⟩; simp

/-! ## The list of the packets -/

private structure Listing (ps : List Packet) (n : Nat) (entries : packet_store.PacketStore cpu.start.Entry) (found : List cpu.start.Found) : Prop where
  distinct : ((ps.take n).map (·.id)).Nodup
  store : StoreProof.StoreInv idOf entries
  finds : ∀ q e, StoreProof.storeMap idOf entries q = some e → ∃ p, ps[e.index.val]? = some p ∧ p.id = e.id ∧ p.id.val = q
  there : ∀ p ∈ ps.take n, StoreProof.storeMap idOf entries p.id.val ≠ none
  long : found.length = n
  blank : ∀ f ∈ found, f = ⟨none, false, false, false⟩

theorem list_packets_run {packets : Slice Packet} {l : cpu.start.Listed} (run : cpu.start.list_packets packets = ok (.Ok l)) : Marks packets.val (fun _ _ _ => False) l := by
  have loop : ∀ (n : Nat) {i : Usize} {entries found}, packets.val.length - i.val = n → i.val ≤ packets.val.length → Listing packets.val i.val entries found.val →
      cpu.start.list_packets_loop packets entries found i = ok (.Ok l) → Listing packets.val packets.val.length l.entries l.found.val := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro i entries found left le L run
      rw [cpu.start.list_packets_loop] at run
      split at run
      swap
      · rename_i done
        have eq : i.val = packets.val.length := Nat.le_antisymm le (by simpa using done)
        cases same run
        exact eq ▸ L
      obtain ⟨p, read, run⟩ := bound run
      obtain ⟨⟨o, entries1⟩, put, run⟩ := bound run
      have at' := slice_at read
      have low := (List.getElem?_eq_some_iff.mp at').1
      have room := StoreProof.store_insert_room _ _ idOf (fun _ => rfl) entries L.store ⟨p.id, i⟩ put
      obtain ⟨t', put', store, map, _⟩ := StoreProof.store_insert cpu.start.Entry.Insts.Days_executorPacket_storeResident cpu.start.Entry.Insts.CoreMarkerCopy idOf (fun _ => rfl) entries L.store ⟨p.id, i⟩ room
      cases same (put.symm.trans put')
      change (if core.option.Option.is_some _ = true then _ else _) = _ at run
      split at run
      · cases same run
      rename_i fresh
      have fresh : StoreProof.storeMap idOf entries p.id.val = none := by simpa [idOf] using fresh
      obtain ⟨found1, push, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      have more : packets.val.take j.val = packets.val.take i.val ++ [p] := by simp [step, List.take_add_one, at']
      refine ih _ (by omega) rfl (by omega) ⟨?_, store, fun q e is => ?_, fun x mem => ?_, ?_, ?_⟩ run
      · rw [more, List.map_append, List.nodup_append]
        refine ⟨L.distinct, by simp, ?_⟩
        rintro a mem b one rfl
        obtain ⟨x, mem, eq⟩ := List.mem_map.mp mem
        rw [List.map_cons, List.map_nil, List.mem_singleton] at one
        exact L.there x mem (by rw [eq, one]; exact fresh)
      · rw [map] at is
        unfold StoreSpec.Map.put at is
        split at is
        · next eq => cases is; exact ⟨p, at', rfl, eq.symm⟩
        · exact L.finds q e is
      · rw [map]
        unfold StoreSpec.Map.put
        split
        · simp
        · rename_i other
          rw [more, List.mem_append, List.mem_singleton] at mem
          exact L.there x (mem.resolve_right fun eq => other (by rw [eq]))
      · rw [pushed push, List.length_append, L.long, step]; rfl
      · intro f mem
        rw [pushed push, List.mem_append, List.mem_singleton] at mem
        exact mem.elim (L.blank f) id
  unfold cpu.start.list_packets at run
  obtain ⟨entries, start, run⟩ := bound run
  have start : entries = .Small (alloc.vec.Vec.new _) := by unfold packet_store.PacketStore.new at start; exact (same start).symm
  subst start
  have L := loop _ rfl (Nat.zero_le _) ⟨by simp, by simp [StoreProof.StoreInv, StoreProof.Distinct], fun q e is => by simp [StoreProof.storeMap, StoreProof.lookup] at is, by simp,
    by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ run
  refine ⟨by simpa using L.distinct, L.store, L.finds, L.long, fun i p f _ at' => ?_⟩
  cases L.blank f (List.mem_of_getElem? at')
  exact ⟨by simp, by simp, by simp, by simp, by simp⟩

/-! ## The empty shares -/

/-- A share without anything: `empty_share` returned it. -/
structure Empty (P : fel.PendingHeap H) (F : fel.TimerMap M) (s : cpu.start.Share H M) : Prop where
  futures : fel.FutureEvents.with_capacity P F 0#usize = ok s.futures
  packets : s.packets.entries = []
  pinned : s.pinned.entries = []
  segments : s.tcp_segments.val = []

theorem empty_run {s : cpu.start.Share H M} (run : cpu.start.empty_share P F = ok s) : Empty P F s := by
  unfold cpu.start.empty_share at run
  obtain ⟨fe, futures, run⟩ := bound run
  obtain ⟨m, map, run⟩ := bound run
  obtain ⟨t, set, run⟩ := bound run
  cases same map; cases same set; cases same run
  exact ⟨futures, rfl, rfl, rfl⟩

theorem empty_shares_run {count : Usize} {v : alloc.vec.Vec (cpu.start.Share H M)} (run : cpu.start.empty_shares P F count = ok v) : v.val.length = count.val ∧ ∀ s ∈ v.val, Empty P F s := by
  have loop : ∀ (n : Nat) {a : alloc.vec.Vec (cpu.start.Share H M)}, count.val - a.val.length = n → a.val.length ≤ count.val → (∀ s ∈ a.val, Empty P F s) →
      cpu.start.empty_shares_loop P F count a = ok v → v.val.length = count.val ∧ ∀ s ∈ v.val, Empty P F s := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro a left le all run
      rw [cpu.start.empty_shares_loop] at run
      split at run
      swap
      · rename_i done
        cases same run
        exact ⟨Nat.le_antisymm le (by simpa using done), all⟩
      rename_i more
      have more : a.val.length < count.val := by simpa using more
      obtain ⟨s, make, run⟩ := bound run
      obtain ⟨b, push, run⟩ := bound run
      have push := pushed push
      refine ih _ ?_ rfl (by rw [push]; simp; omega) (fun x mem => ?_) run
      · rw [push]; simp; omega
      · rw [push, List.mem_append, List.mem_singleton] at mem
        rcases mem with mem | rfl
        · exact all x mem
        · exact empty_run make
  exact loop _ rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) run

/-! ## The timer packets of the queue pairs -/

/-- The timer packets that host `h` names: the pacing timer of each queue pair, and the drain timers of the receivers of Swift. -/
def hostTokens (h : image.HostState) (q : PacketId) : Prop :=
  (∃ g ∈ h.generators.val, DispatchProof.Start.tokenOf g = some q) ∨ ∃ s, h.swift_receivers = some s ∧ ∃ r ∈ s.receivers.val, r.drain_timer_payload = q

/-- LP `k` is a host that names the timer packet `q`. -/
def HostTokenAt (im : image.SimulationImage) (k : Nat) (q : PacketId) : Prop :=
  ∃ n h, im.nodes.val[k]? = some n ∧ n.kind = .Host ∧ im.host_states.val[n.state_slot.val]? = some h ∧ hostTokens h q

/-- The second scan asks for the ACK timer at the target of the flow at index `i`. -/
def AckAt (im : image.SimulationImage) (i k : Nat) (q : PacketId) : Prop :=
  ∃ f, im.flows.val[i]? = some f ∧ (UScalar.cast .Usize f.target).val = k ∧
    cpu.start.ack_token im (UScalar.cast .Usize f.target) f.id = ok (some q)

/-- The third scan asks for the token of the departure events at the source of the flow at index `i`. -/
def DepartAt (im : image.SimulationImage) (i k : Nat) (q : PacketId) : Prop :=
  ∃ f, im.flows.val[i]? = some f ∧ (UScalar.cast .Usize f.source).val = k ∧ cpu.start.departure_token im f.id = ok (some q)

def TokenAt (im : image.SimulationImage) (k : Nat) (q : PacketId) : Prop :=
  HostTokenAt im k q ∨ (im.has_falcon = ok true ∧ ∃ i, AckAt im i k q) ∨ im.has_bbr = ok true ∧ ∃ i, DepartAt im i k q

/-- The map got the names `N` for place `k`. A name that was there may have moved. -/
private structure Adds (k : Usize) (N : PacketId → Prop) (a b : Tokens) : Prop where
  keyed : Keyed b.entries
  sound : ∀ q j, (q, j) ∈ b.entries → (q, j) ∈ a.entries ∨ (j = k ∧ N q)
  still : ∀ q j, (q, j) ∈ a.entries → ∃ j, (q, j) ∈ b.entries
  there : ∀ q, N q → ∃ j, (q, j) ∈ b.entries

private theorem Adds.refl {k : Usize} {a : Tokens} (keyed : Keyed a.entries) : Adds k (fun _ => False) a a := ⟨keyed, fun _ _ => .inl, fun _ j h => ⟨j, h⟩, fun _ h => h.elim⟩

private theorem Adds.trans {k : Usize} {N L : PacketId → Prop} {a b c : Tokens} (one : Adds k N a b) (two : Adds k L b c) : Adds k (fun q => N q ∨ L q) a c :=
  ⟨two.keyed, fun q j h => (two.sound q j h).elim (fun h => (one.sound q j h).imp_right fun ⟨a, b⟩ => ⟨a, .inl b⟩) fun ⟨a, b⟩ => .inr ⟨a, .inr b⟩,
    fun q j h => (one.still q j h).elim fun j h => two.still q j h, fun q h => h.elim (fun h => (one.there q h).elim fun j h => two.still q j h) (two.there q)⟩

private theorem Adds.congr {k : Usize} {N L : PacketId → Prop} {a b : Tokens} (K : Adds k N a b) (all : ∀ q, L q ↔ N q) : Adds k L a b := by
  rwa [show L = N from funext fun q => propext (all q)]

private theorem adds_one {k : Usize} {q : PacketId} {a b : Tokens} {o} (keyed : Keyed a.entries)
    (run : alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd a q k = ok (o, b)) : Adds k (· = q) a b := by
  obtain ⟨keyed', all⟩ := put_map keyed run
  refine ⟨keyed', fun x j h => ?_, fun x j h => ?_, fun x eq => ⟨k, (all _).mpr (.inl (by rw [eq]))⟩⟩
  · rcases (all _).mp h with eq | ⟨_, h⟩
    · cases eq; exact .inr ⟨rfl, rfl⟩
    · exact .inl h
  · by_cases eq : x = q
    · exact ⟨k, (all _).mpr (.inl (by rw [eq]))⟩
    · exact ⟨j, (all _).mpr (.inr ⟨eq, h⟩)⟩

private theorem pacing_run {gs : Slice image.FlowGeneratorState} {k : Usize} {b : Tokens} (n : Nat) : ∀ {a : Tokens} {i : Usize}, gs.val.length - i.val = n → Keyed a.entries →
    cpu.start.pacing_tokens_loop gs k a i = ok b → Adds k (fun q => ∃ g ∈ gs.val.drop i.val, DispatchProof.Start.tokenOf g = some q) a b := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a i left keyed run
    rw [cpu.start.pacing_tokens_loop] at run
    split at run
    swap
    · rename_i done
      cases same run
      exact (Adds.refl keyed).congr fun q => by simp [List.drop_eq_nil_of_le (show gs.val.length ≤ i.val by simpa using done)]
    obtain ⟨g, read, run⟩ := bound run
    obtain ⟨t, token, run⟩ := bound run
    have token : t = DispatchProof.Start.tokenOf g := by
      unfold DispatchProof.Start.tokenOf
      cases kind : g.kind <;> rw [kind] at token <;> exact (same token).symm
    obtain ⟨c, put, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have step := next step
    obtain ⟨low, at'⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
    have rest : gs.val.drop i.val = g :: gs.val.drop j.val := by rw [step, List.drop_eq_getElem_cons low, at']
    have one : Adds k (fun q => DispatchProof.Start.tokenOf g = some q) a c := by
      cases is : t with
      | none => rw [is] at put token; cases same put; exact (Adds.refl keyed).congr fun q => by simp [← token]
      | some x =>
        rw [is] at put token
        obtain ⟨⟨_, c'⟩, put, eq⟩ := bound put
        cases same eq
        exact (adds_one keyed put).congr fun q => by simp [← token, eq_comm]
    exact (one.trans (ih _ (by omega) rfl one.keyed run)).congr fun q => by rw [rest]; simp

private theorem drain_run {rs : Slice image.SwiftReceiverState} {k : Usize} {b : Tokens} (n : Nat) : ∀ {a : Tokens} {i : Usize}, rs.val.length - i.val = n → Keyed a.entries →
    cpu.start.drain_tokens_loop rs k a i = ok b → Adds k (fun q => ∃ r ∈ rs.val.drop i.val, r.drain_timer_payload = q) a b := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a i left keyed run
    rw [cpu.start.drain_tokens_loop] at run
    split at run
    swap
    · rename_i done
      cases same run
      exact (Adds.refl keyed).congr fun q => by simp [List.drop_eq_nil_of_le (show rs.val.length ≤ i.val by simpa using done)]
    obtain ⟨r, read, run⟩ := bound run
    obtain ⟨⟨_, c⟩, put, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have step := next step
    obtain ⟨low, at'⟩ := List.getElem?_eq_some_iff.mp (slice_at read)
    have rest : rs.val.drop i.val = r :: rs.val.drop j.val := by rw [step, List.drop_eq_getElem_cons low, at']
    have one := adds_one keyed put
    exact (one.trans (ih _ (by omega) rfl one.keyed run)).congr fun q => by rw [rest]; simp [eq_comm]

/-- **A scan over the flows** adds the token that `ask` finds for a flow, with the place `side` of the flow. `B` are the tokens from before. -/
private theorem flow_run {scan : Tokens → Usize → Result Tokens} {side : image.FlowDescriptor → event.NodeId}
    {ask : Usize → event.FlowId → Result (Option PacketId)} {B : Nat → PacketId → Prop}
    (steps : ∀ a i, scan a i = if i < alloc.vec.Vec.len im.flows then do
        let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice image.FlowDescriptor) im.flows i
        let slot ← lift (UScalar.cast .Usize (side f))
        let o ← ask slot f.id
        let b ← match o with
          | none => ok a
          | some token => do
            let (_, b) ← alloc.collections.btree.map.BTreeMap.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone event.PayloadId.Insts.CoreCmpOrd a token slot
            ok b
        let j ← i + 1#usize
        scan b j
      else ok a) (n : Nat) :
    let At := fun (m k : Nat) (q : PacketId) => ∃ f, im.flows.val[m]? = some f ∧ (UScalar.cast .Usize (side f)).val = k ∧ ask (UScalar.cast .Usize (side f)) f.id = ok (some q)
    ∀ {a : Tokens} {i : Usize}, im.flows.val.length - i.val = n → Keyed a.entries →
    (∀ q (j : Usize), (q, j) ∈ a.entries → B j.val q ∨ ∃ m, At m j.val q) →
    (∀ k q, B k q → ∃ j, (q, j) ∈ a.entries) →
    (∀ m k q, m < i.val → At m k q → ∃ j, (q, j) ∈ a.entries) →
    scan a i = ok toks →
    Keyed toks.entries ∧ (∀ q (j : Usize), (q, j) ∈ toks.entries → B j.val q ∨ ∃ m, At m j.val q) ∧
      ∀ k q, (B k q ∨ ∃ m, At m k q) → ∃ j, (q, j) ∈ toks.entries := by
  intro At
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a i left keyed sound base there run
    rw [steps] at run
    split at run
    swap
    · rename_i done
      cases same run
      have gone : im.flows.val.length ≤ i.val := by simpa using done
      refine ⟨keyed, sound, fun k q T => ?_⟩
      rcases T with h | ⟨m, h⟩
      · exact base k q h
      refine there m k q ?_ h
      obtain ⟨f, at', _⟩ := h
      have := (List.getElem?_eq_some_iff.mp at').1
      omega
    obtain ⟨f, read, run⟩ := bound run
    obtain ⟨slot, cast, run⟩ := bound run
    cases same cast
    obtain ⟨o, token, run⟩ := bound run
    obtain ⟨b, put, run⟩ := bound run
    obtain ⟨j, step, run⟩ := bound run
    have step := next step
    have here := vec_at read
    have low := (List.getElem?_eq_some_iff.mp here).1
    have one : Adds (UScalar.cast .Usize (side f)) (fun q => o = some q) a b := by
      cases o with
      | none => cases same put; exact (Adds.refl keyed).congr fun q => by simp
      | some x =>
        obtain ⟨⟨_, b'⟩, put, eq⟩ := bound put
        cases same eq
        exact (adds_one keyed put).congr fun q => by simp [eq_comm]
    refine ih _ (by omega) rfl one.keyed (fun q x mem => ?_) (fun k q h => ?_) (fun m k q less h => ?_) run
    · rcases one.sound q x mem with old | ⟨rfl, eq⟩
      · exact sound q x old
      subst o
      exact .inr ⟨i.val, f, here, rfl, token⟩
    · obtain ⟨x, mem⟩ := base k q h
      exact one.still q x mem
    · by_cases eq : m = i.val
      · subst m
        obtain ⟨g, get, _, asked⟩ := h
        cases here.symm.trans get
        exact one.there q (same (token.symm.trans asked))
      obtain ⟨x, mem⟩ := there m k q (by omega) h
      exact one.still q x mem

private def scanned (im : image.SimulationImage) (t : Tokens) :=
  (im.stop_time_ns, im.nodes, im.host_states, im.switch_states, im.flows, im.initial_packets,
    im.links, im.channels, im.initial_events, im.seed, im.stage_joins, im.seeded_all_to_alls,
    im.stage_streams, im.spray, t)

/-- **The map of the timer packets** has exactly those that a host names, each with the place of such a host. -/
theorem tokens_run (run : cpu.start.queue_pair_tokens im = ok toks) :
    Keyed toks.entries ∧ (∀ q (j : Usize), (q, j) ∈ toks.entries → TokenAt im j.val q) ∧ ∀ k q, TokenAt im k q → ∃ j, (q, j) ∈ toks.entries := by
  unfold cpu.start.queue_pair_tokens at run
  obtain ⟨a, new, run⟩ := bound run
  cases same new
  obtain ⟨res, scan, run⟩ := bound run
  have loop : ∀ (n : Nat) {a : Tokens} {i : Usize}, im.nodes.val.length - i.val = n → Keyed a.entries → (∀ q (j : Usize), (q, j) ∈ a.entries → HostTokenAt im j.val q) →
      (∀ k q, k < i.val → HostTokenAt im k q → ∃ j, (q, j) ∈ a.entries) → cpu.start.queue_pair_tokens_loop im a i = ok res →
      ∃ toks : Tokens, res = scanned im toks ∧ Keyed toks.entries ∧ (∀ q (j : Usize), (q, j) ∈ toks.entries → HostTokenAt im j.val q) ∧ ∀ k q, HostTokenAt im k q → ∃ j, (q, j) ∈ toks.entries := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro a i left keyed sound there run
      rw [cpu.start.queue_pair_tokens_loop] at run
      split at run
      swap
      · rename_i done
        have eq := same run
        have gone : im.nodes.val.length ≤ i.val := by simpa using done
        refine ⟨a, eq.symm, keyed, sound, fun k q T => there k q ?_ T⟩
        obtain ⟨n, h, at', _⟩ := T
        have := (List.getElem?_eq_some_iff.mp at').1
        omega
      obtain ⟨d, read, run⟩ := bound run
      obtain ⟨state, cast, run⟩ := bound run
      have state' : state.val = d.state_slot.val := by cases same cast; exact StoreProof.cast_u32 d.state_slot
      obtain ⟨b, test, run⟩ := bound run
      obtain ⟨c, add, run⟩ := bound run
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      have here := vec_at read
      have low := (List.getElem?_eq_some_iff.mp here).1
      have host : b = true ↔ d.kind = .Host := by cases kind : d.kind <;> rw [kind] at test <;> cases same test <;> simp [model.NodeKind.read_discriminant]
      have one : Adds i (fun q => d.kind = .Host ∧ ∃ h, im.host_states.val[d.state_slot.val]? = some h ∧ hostTokens h q) a c := by
        cases b with
        | false => cases same add; exact (Adds.refl keyed).congr fun q => by simp [← host]
        | true =>
          simp only [ite_true] at add
          split at add
          swap
          · rename_i out
            cases same add
            refine (Adds.refl keyed).congr fun q => ⟨fun ⟨_, h, at', _⟩ => ?_, False.elim⟩
            have := (List.getElem?_eq_some_iff.mp at').1
            exact out (by simpa [state'] using this)
          obtain ⟨h, readh, add⟩ := bound add
          have readh := state' ▸ vec_at readh
          obtain ⟨c1, pace, add⟩ := bound add
          have first := pacing_run _ rfl keyed pace
          cases swift : h.swift_receivers with
          | none =>
            rw [swift] at add; cases same add
            exact first.congr fun q => by simp [host.mp rfl, readh, hostTokens, swift, alloc.vec.Vec.deref, Slice.from_val]
          | some s =>
            rw [swift] at add
            exact (first.trans (drain_run _ rfl first.keyed add)).congr fun q => by simp [host.mp rfl, readh, hostTokens, swift, alloc.vec.Vec.deref, Slice.from_val]
      refine ih _ (by omega) rfl one.keyed (fun q x mem => ?_) (fun k q less T => ?_) run
      · rcases one.sound q x mem with mem | ⟨rfl, kind, h, at', names⟩
        · exact sound q x mem
        · exact ⟨d, h, here, kind, at', names⟩
      · by_cases eq : k = i.val
        · subst eq
          obtain ⟨n, h, at', kind, seat, names⟩ := T
          cases here.symm.trans at'
          exact one.there q ⟨kind, h, seat, names⟩
        · obtain ⟨j, mem⟩ := there k q (by omega) T
          exact one.still q j mem
  obtain ⟨t, rfl, keyed, names, there⟩ := loop _ rfl (by simp [Keyed]) (by simp) (by simp) scan
  obtain ⟨has, test, run⟩ := bound run
  change im.has_falcon = ok has at test
  obtain ⟨t', acks, run⟩ := bound run
  have second : Keyed t'.entries ∧ (∀ q (j : Usize), (q, j) ∈ t'.entries → HostTokenAt im j.val q ∨ im.has_falcon = ok true ∧ ∃ i, AckAt im i j.val q) ∧
      ∀ k q, (HostTokenAt im k q ∨ im.has_falcon = ok true ∧ ∃ i, AckAt im i k q) → ∃ j, (q, j) ∈ t'.entries := by
    cases has with
    | false =>
      cases same acks
      refine ⟨keyed, fun q j mem => .inl (names q j mem), fun k q T => ?_⟩
      rcases T with host | ⟨on, _⟩
      · exact there k q host
      · cases same (test.symm.trans on)
    | true =>
      obtain ⟨keyed, names, there⟩ := flow_run (im := im) (toks := t') (scan := cpu.start.ack_tokens_loop im) (side := (·.target)) (ask := cpu.start.ack_token im)
        (B := HostTokenAt im) (fun a i => by rw [cpu.start.ack_tokens_loop]; rfl) _ rfl keyed (fun q j mem => .inl (names q j mem)) there (by simp) acks
      exact ⟨keyed, fun q j mem => (names q j mem).imp_right fun h => ⟨test, h⟩, fun k q T => there k q (T.imp_right And.right)⟩
  obtain ⟨keyed, names, there⟩ := second
  obtain ⟨has, test, run⟩ := bound run
  change im.has_bbr = ok has at test
  cases has with
  | false =>
    cases same run
    refine ⟨keyed, fun q j mem => (names q j mem).imp_right .inl, fun k q T => ?_⟩
    rcases T with host | acks | ⟨on, _⟩
    · exact there k q (.inl host)
    · exact there k q (.inr acks)
    · cases same (test.symm.trans on)
  | true =>
    obtain ⟨keyed, names, there⟩ := flow_run (im := im) (toks := toks) (scan := cpu.start.departure_tokens_loop im) (side := (·.source))
      (ask := fun _ => cpu.start.departure_token im) (B := fun k q => HostTokenAt im k q ∨ im.has_falcon = ok true ∧ ∃ i, AckAt im i k q)
      (fun a i => by rw [cpu.start.departure_tokens_loop]; rfl) _ rfl keyed (fun q j mem => .inl (names q j mem)) there (by simp) run
    refine ⟨keyed, fun q j mem => ?_, fun k q T => there k q ?_⟩
    · rcases names q j mem with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨test, h⟩)
    · rcases T with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h.2

/-! ## All packets -/

/-- **`share_packets` looks at every packet of the image**: it leaves the packet alone, or some share has it pinned after the call. -/
theorem share_packets_run (ids : (im.nodes.val.map (·.id)).Nodup) {l : cpu.start.Listed} (K : Marks im.initial_packets.val U l) {a b : Slice (cpu.start.Share H M)}
    (S : ∀ s ∈ a.val, Sound im.initial_packets.val s ∧ s.pinned.entries.Nodup) (run : cpu.start.share_packets im (alloc.vec.Vec.deref l.found) a = ok (.Ok (), b)) :
    ∃ toks, cpu.start.queue_pair_tokens im = ok toks ∧ a.val.length = b.val.length ∧
      (∀ (k : Nat) s s', a.val[k]? = some s → b.val[k]? = some s' → Looked im U toks im.initial_packets.val im.initial_packets.val k s s') ∧
      ∀ p ∈ im.initial_packets.val, Skips U p ∨ ∃ (k : Nat) (s : cpu.start.Share H M), b.val[k]? = some s ∧ p.id ∈ s.pinned.entries := by
  unfold cpu.start.share_packets at run
  obtain ⟨toks, tokens, run⟩ := bound run
  refine ⟨toks, tokens, ?_⟩
  have keyed := (tokens_run tokens).1
  have loop : ∀ (n : Nat) {a : Slice (cpu.start.Share H M)} {i : Usize}, im.initial_packets.val.length - i.val = n → (∀ s ∈ a.val, Sound im.initial_packets.val s ∧ s.pinned.entries.Nodup) →
      cpu.start.share_packets_loop im (alloc.vec.Vec.deref l.found) a toks i = ok (.Ok (), b) → a.val.length = b.val.length ∧
        (∀ (k : Nat) s s', a.val[k]? = some s → b.val[k]? = some s' → Looked im U toks im.initial_packets.val (im.initial_packets.val.drop i.val) k s s') ∧
        ∀ p ∈ im.initial_packets.val.drop i.val, Skips U p ∨ ∃ (k : Nat) (s : cpu.start.Share H M), b.val[k]? = some s ∧ p.id ∈ s.pinned.entries := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro a i left S run
      rw [cpu.start.share_packets_loop] at run
      split at run
      swap
      · rename_i done
        cases same run
        have gone := List.drop_eq_nil_of_le (show im.initial_packets.val.length ≤ i.val by simpa using done)
        refine ⟨rfl, fun k s s' one two => ?_, fun p mem => by rw [gone] at mem; cases mem⟩
        cases one.symm.trans two
        rw [gone]
        have ⟨A, B⟩ := S s (List.mem_of_getElem? one)
        exact .nil A B
      obtain ⟨f, readf, run⟩ := bound run
      obtain ⟨p, read, run⟩ := bound run
      obtain ⟨⟨r, c⟩, one, run⟩ := bound run
      obtain ⟨x, branch, run⟩ := bound run
      rcases carried branch with ⟨⟨⟩, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      swap
      · obtain ⟨r1, res, run⟩ := bound run
        cases same run
        exact absurd rfl (no_break res)
      obtain ⟨j, step, run⟩ := bound run
      have step := next step
      have here := vec_at read
      obtain ⟨low, at'⟩ := List.getElem?_eq_some_iff.mp here
      have rest : im.initial_packets.val.drop i.val = [p] ++ im.initial_packets.val.drop j.val := by rw [step, List.drop_eq_getElem_cons low, at']; rfl
      have mark := K.marked i.val p f here (by simpa [alloc.vec.Vec.deref, Slice.from_val] using slice_at readf)
      obtain ⟨long, first, kept⟩ := share_packet_run ids (List.mem_of_getElem? here) mark keyed S one
      have S1 : ∀ s ∈ c.val, Sound im.initial_packets.val s ∧ s.pinned.entries.Nodup := fun s mem => by
        obtain ⟨k, there⟩ := List.mem_iff_getElem?.mp mem
        have low : k < a.val.length := long ▸ (List.getElem?_eq_some_iff.mp there).1
        have L := first k _ s (List.getElem?_eq_getElem low) there
        exact ⟨L.sound, L.once⟩
      obtain ⟨long', second, kept'⟩ := ih _ (by omega) rfl S1 run
      refine ⟨long.trans long', fun k s s' one two => ?_, fun q mem => ?_⟩
      swap
      · rw [rest] at mem
        rcases List.mem_append.mp mem with mem | mem
        swap; exact kept' q mem
        cases List.mem_singleton.mp mem
        refine kept.imp_right fun ⟨k, s, there, pinned⟩ => ?_
        have low : k < b.val.length := long' ▸ (List.getElem?_eq_some_iff.mp there).1
        exact ⟨k, _, List.getElem?_eq_getElem low, (second k s _ there (List.getElem?_eq_getElem low)).still _ pinned⟩
      have low : k < c.val.length := long ▸ (List.getElem?_eq_some_iff.mp one).1
      rw [rest]
      exact (first k s _ one (List.getElem?_eq_getElem low)).trans (second k _ s' (List.getElem?_eq_getElem low) two)
  simpa using loop _ rfl S run

end SetupProof
