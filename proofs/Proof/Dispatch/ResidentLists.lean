import Proof.Dispatch.Accepted
import Proof.Dispatch.Listing
import Proof.Dispatch.Resumed
import Proof.Dispatch.RunImage

/-! # The two lists of packets at a cut

`mem_gathered` says which packets the model lists at a cut (`gatherResidents`): the packets that a queue, a link, a timer or a pin holds, and then the sent TCP segments. `named_spread`
says that the sent segments of the hosts, one host after the other, and the table of the engine give the same
segment for each id. -/

namespace DispatchProof.ResidentLists

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

section Gathered

variable {S : StateFamily} (net : SimulationImage S) (pending : List Event) (stored : List PacketIdentity) (held marked : List Nat)
  (segments : List TcpSegment)

/-- The packets that the image pins. -/
abbrev pins : List Nat := net.nodes.flatMap fun n => net.pinnedPayloads n.id

/-- **The model keeps the packet `k`**: it is pinned, or it is stored and a queue, a link or a timer has it. -/
def Kept (k : Nat) : Prop :=
  k ∈ pins net ∨ k ∈ stored.map (·.id) ∧
    (k ∈ held ∨ ∃ b ∈ pending, (b.kind = .packetArrival ∨ b.kind = .remoteArrival ∨ b.kind = .pacingTimer) ∧ b.payload = k)

/-- The packets of the model with a CE bit. -/
abbrev bits : List Nat := markedPayloads pending (marked ++ (pins net).filter net.initialCE)

variable {net pending stored held marked segments}

private theorem named_same {l : List PacketIdentity} (same : ∀ p ∈ l, p = net.packetIdentity p.id) (m : List Nat) (k : Nat) :
    (k ∈ l.map (·.id) → Listing.named (l.map fun p => p.toDescriptor (m.contains p.id)) k =
      some ((net.packetIdentity k).toDescriptor (m.contains k))) ∧
    (k ∉ l.map (·.id) → Listing.named (l.map fun p => p.toDescriptor (m.contains p.id)) k = none) := by
  induction l with
  | nil => simp [Listing.named]
  | cons p l ih =>
    obtain ⟨yes, no⟩ := ih fun q mem => same q (List.mem_cons_of_mem _ mem)
    have here := same p List.mem_cons_self
    by_cases is : p.id = k
    · subst is
      refine ⟨fun _ => ?_, fun out => absurd List.mem_cons_self out⟩
      rw [← here]
      simp [Listing.named, PacketIdentity.toDescriptor]
    · have skip : Listing.named ((p :: l).map fun p => p.toDescriptor (m.contains p.id)) k =
          Listing.named (l.map fun p => p.toDescriptor (m.contains p.id)) k := by
        simp [Listing.named, PacketIdentity.toDescriptor, is]
      rw [skip]
      refine ⟨fun mem => yes ?_, fun out => no fun mem => out (List.mem_cons_of_mem _ mem)⟩
      exact (List.mem_cons.mp mem).resolve_left fun eq => is eq.symm

open Classical in
/-- **What the model lists at a cut**, if no pacing timer has a TCP attempt: each kept packet as the image describes
    it, with its CE bit, and each other sent segment without a CE bit. `whole` and `intact`: neither is described as the header of a cut packet. -/
theorem mem_gathered (attempts : ∀ b ∈ pending, b.kind = .pacingTimer → net.tcpAttempt b.payload = none) (ids : ∀ k, (net.packetIdentity k).id = k)
    (coherent : ∀ p ∈ stored, p = net.packetIdentity p.id) (whole : ∀ k, (net.packetIdentity k).kind ≠ .roceTrimmed)
    (intact : ∀ s ∈ segments, s.packet.kind ≠ .roceTrimmed) (d : PacketDescriptor) :
    d ∈ gatherResidents net pending stored held marked segments ↔
      (if Kept net pending stored held d.id then
          some ((net.packetIdentity d.id).toDescriptor ((bits net pending marked).contains d.id))
        else ((segments.map (·.packet)).find? fun p => p.id = d.id).map (·.toDescriptor false)) = some d := by
  let live := (stored.filter fun p =>
      (held ++ (pending.filter fun e => e.kind == .packetArrival || e.kind == .remoteArrival).map Event.payload).contains p.id ||
        ((net.tcpAttempt p.id).isNone && ((pending.filter fun e => e.kind == .pacingTimer).map Event.payload).contains p.id)) ++
    (pins net).map net.packetIdentity
  have list : gatherResidents net pending stored held marked segments = canonicalizeDescriptors
      (live.map (fun p => p.toDescriptor ((bits net pending marked).contains p.id)) ++
        (segments.map (·.packet)).map fun p => p.toDescriptor false) := rfl
  have same : ∀ p ∈ live, p = net.packetIdentity p.id := by
    intro p mem
    rcases List.mem_append.mp mem with mem | mem
    · exact coherent p (List.mem_filter.mp mem).1
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem; rw [ids]
  have kept : ∀ k, k ∈ live.map (·.id) ↔ Kept net pending stored held k := by
    intro k
    simp only [live, List.map_append, List.mem_append, List.mem_map, List.mem_filter, Kept, Option.isNone_iff_eq_none, Bool.and_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]
    constructor
    · rintro (⟨p, ⟨mem, holds⟩, rfl⟩ | ⟨_, ⟨q, mem, rfl⟩, rfl⟩)
      · refine .inr ⟨⟨p, mem, rfl⟩, ?_⟩
        rcases holds with (inside | ⟨b, ⟨mb, is | is⟩, eq⟩) | ⟨_, b, ⟨mb, is⟩, eq⟩
        · exact .inl inside
        · exact .inr ⟨b, mb, .inl is, eq⟩
        · exact .inr ⟨b, mb, .inr (.inl is), eq⟩
        · exact .inr ⟨b, mb, .inr (.inr is), eq⟩
      · rw [ids]; exact .inl mem
    · rintro (mem | ⟨⟨p, mem, rfl⟩, inside | ⟨b, mb, is | is | is, eq⟩⟩)
      · exact .inr ⟨_, ⟨k, mem, rfl⟩, ids k⟩
      · exact .inl ⟨p, ⟨mem, .inl (.inl inside)⟩, rfl⟩
      · exact .inl ⟨p, ⟨mem, .inl (.inr ⟨b, ⟨mb, .inl is⟩, eq⟩)⟩, rfl⟩
      · exact .inl ⟨p, ⟨mem, .inl (.inr ⟨b, ⟨mb, .inr is⟩, eq⟩)⟩, rfl⟩
      · exact .inl ⟨p, ⟨mem, .inr ⟨eq ▸ attempts b mb is, b, ⟨mb, is⟩, eq⟩⟩, rfl⟩
  have clear : (((segments.map (·.packet)).map fun p => p.toDescriptor false).any fun g => g.id == d.id && g.ecnMarked) = false := by
    simp [PacketIdentity.toDescriptor]
  have last : Listing.named ((segments.map (·.packet)).map fun p => p.toDescriptor false) d.id =
      ((segments.map (·.packet)).find? fun p => p.id = d.id).map (·.toDescriptor false) := by
    unfold Listing.named; rw [List.find?_map]; rfl
  rw [list, Listing.mem_canonical, Listing.first_whole _ fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
      rw [same p inside]; exact whole p.id
    · obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨s, there, rfl⟩ := List.mem_map.mp inside
      exact intact s there]
  rw [Listing.named_append, List.any_append, clear, Bool.or_false]
  obtain ⟨yes, no⟩ := named_same same (bits net pending marked) d.id
  by_cases is : Kept net pending stored held d.id
  · have mem := (kept _).mpr is
    rw [yes mem, ite_eq_left is]
    have bit : ((live.map fun p => p.toDescriptor ((bits net pending marked).contains p.id)).any fun g => g.id == d.id && g.ecnMarked) =
        (bits net pending marked).contains d.id := by
      obtain ⟨p, mp, eq⟩ := List.mem_map.mp mem
      rw [Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨_, mg, both⟩
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp mg
        obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp both
        exact (beq_iff_eq.mp one : q.id = d.id) ▸ two
      · intro on
        exact ⟨_, List.mem_map_of_mem mp, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr eq, by rw [eq]; exact on⟩⟩
    rw [bit]; rfl
  · have out := fun mem => is ((kept d.id).mp mem)
    have bit : ((live.map fun p => p.toDescriptor ((bits net pending marked).contains p.id)).any fun g => g.id == d.id && g.ecnMarked) =
        false := by
      refine List.any_eq_false.mpr fun g mg both => ?_
      obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mg
      exact out (List.mem_map.mpr ⟨q, mq, beq_iff_eq.mp (Bool.and_eq_true_iff.mp both).1⟩)
    rw [no out, Option.none_or, last, bit, ite_eq_right is, Option.map_map]
    rfl

theorem gathered_sorted : Trace.Sorted (gatherResidents net pending stored held marked segments) := Listing.canonical_sorted _

end Gathered

/-! ## The sent segments -/

private theorem findSome_one {α β : Type} {l : List α} {h : α → Option β} {v : β} {a : α} (mem : a ∈ l) (here : h a = some v)
    (same : ∀ b ∈ l, ∀ w, h b = some w → w = v) : l.findSome? h = some v := by
  cases found : l.findSome? h with
  | none => rw [List.findSome?_eq_none_iff] at found; rw [found a mem] at here; cases here
  | some w =>
    obtain ⟨b, inside, eq⟩ := List.exists_of_findSome?_eq_some found
    rw [same b inside w eq]

open Completion Model SwitchArm HostArm in
/-- **The hosts list the sent segments of the table**: for each id, the first segment is the same. A packet is among
    the segments of one flow only, so the order of the hosts does not matter. -/
theorem named_spread {bits : SentBits} {image : SimulationImage (family (Role HostArm.Kept))} {s : MachineState (family (Role HostArm.Kept))}
    {net : RustTime.image.SimulationImage} {x : Rust} (once : SentOnce x) (still : Still net x)
    (agrees : Agrees image (arena (hostStorage bits) x) s) (owned : ExactStateOwnership image)
    (lists : ∀ n ∈ image.nodes, image.tcpSegments n (s.localState n) = Start.sentAt (s.localState n))
    (count : (image.stateArena .host).length = net.host_states.val.length) (k : Nat) :
    ((image.nodes.flatMap fun n => image.tcpSegments n (s.localState n)).map (·.packet)).find? (fun p => p.id = k) =
      (Resumed.named (Resumed.segments x.tcp_sent_segments.entries) k).map Start.identityOf := by
  -- What one flow has for `k`.
  let pick := fun e : event.FlowId × alloc.collections.btree.map.BTreeMap U64 RustTime.image.PacketDescriptor alloc.alloc.Global =>
    ((e.2.entries.reverse.map (·.2)).find? fun d => d.id.val = k).map Start.identityOf
  have whole : (Resumed.named (Resumed.segments x.tcp_sent_segments.entries) k).map Start.identityOf =
      x.tcp_sent_segments.entries.reverse.findSome? pick := by
    unfold Resumed.named Resumed.segments
    rw [List.find?_flatMap, List.map_findSome?]; rfl
  have part : ∀ l : List (event.FlowId × alloc.collections.btree.map.BTreeMap U64 RustTime.image.PacketDescriptor alloc.alloc.Global),
      ((l.reverse.flatMap fun e => e.2.entries.reverse.map fun d => (⟨d.1.val, Start.identityOf d.2⟩ : TcpSegment)).map (·.packet)).find?
        (fun p => p.id = k) = l.reverse.findSome? pick := by
    intro l
    rw [List.map_flatMap, List.find?_flatMap]
    congr 1; funext e
    simp only [pick, List.map_map, List.find?_map, Option.map_map]
    rfl
  have table : ∀ m ∈ image.nodes, ∀ v, ((image.tcpSegments m (s.localState m)).map (·.packet)).find? (fun p => p.id = k) = some v →
      ∃ e ∈ x.tcp_sent_segments.entries, pick e = some v := by
    intro m declared v found
    rw [lists m declared] at found
    have here := agrees m declared
    obtain ⟨id, kind, slot⟩ := m
    cases kind with
    | switch => cases found
    | host =>
      obtain ⟨r, at', eq⟩ := List.mem_map.mp (List.mem_of_getElem? here)
      obtain ⟨i, h, _, rfl⟩ := List.mem_mapIdx.mp at'
      rw [← eq] at found
      obtain ⟨e, mem, is⟩ := List.exists_of_findSome?_eq_some ((part _).symm.trans found)
      exact ⟨e, (List.mem_filter.mp (List.mem_reverse.mp mem)).1, is⟩
  have single : ∀ e ∈ x.tcp_sent_segments.entries, ∀ f ∈ x.tcp_sent_segments.entries, ∀ v w, pick e = some v → pick f = some w → w = v := by
    intro e me f mf v w one two
    have has : ∀ {e v}, pick e = some v → ∃ t ∈ e.2.entries, t.2.id.val = k := by
      intro e v is
      obtain ⟨d, found, _⟩ := Option.map_eq_some_iff.mp is
      obtain ⟨t, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
      exact ⟨t, List.mem_reverse.mp mem, by simpa using List.find?_some found⟩
    obtain ⟨a, ma, ia⟩ := has one
    obtain ⟨b, mb, ib⟩ := has two
    have flow := once.one e me f mf a ma b mb (UScalar.eq_of_val_eq (ia.trans ib.symm))
    have : e = f := by
      by_contra ne
      obtain ⟨i, bi, rfl⟩ := List.mem_iff_getElem.mp me
      obtain ⟨j, bj, rfl⟩ := List.mem_iff_getElem.mp mf
      have flow := congrArg (·.val) flow
      rcases Nat.lt_trichotomy i j with lt | rfl | lt
      · exact Nat.ne_of_lt (List.pairwise_iff_getElem.mp still.sent.order i j bi bj lt) flow
      · exact ne rfl
      · exact Nat.ne_of_gt (List.pairwise_iff_getElem.mp still.sent.order j i bj bi lt) flow
    subst this
    exact Option.some.inj (two.symm.trans one)
  rw [whole, List.map_flatMap, List.find?_flatMap]
  by_cases some' : ∃ e ∈ x.tcp_sent_segments.entries, ∃ v, pick e = some v
  · obtain ⟨e, mem, v, is⟩ := some'
    rw [findSome_one (List.mem_reverse.mpr mem) is fun f mf w two => single e mem f (List.mem_reverse.mp mf) v w is two]
    -- The host with the sender of the flow lists the whole flow.
    obtain ⟨h0, mh, g0, mg, flow⟩ := still.sent.sender e mem fun none' => by simp [pick, none'] at is
    obtain ⟨i, small, at0⟩ := List.mem_iff_getElem.mp mh
    have same := congrArg (·[i]?) still.fixed
    simp only [senders, List.getElem?_map, List.getElem?_eq_getElem small, at0, Option.map_some, Option.map_eq_some_iff] at same
    obtain ⟨_, ⟨h, ath, rfl⟩, fixed⟩ := same
    obtain ⟨g, mem', one⟩ := List.mem_map.mp (fixed ▸ List.mem_map_of_mem mg : fixedOf g0 ∈ h.generators.val.map fixedOf)
    obtain ⟨n, declared, kind, slot, _⟩ := (owned.2 .host i).mp (count ▸ small)
    refine findSome_one declared ?_ fun m dm w two => ?_
    · rw [lists n declared]
      have here := agrees n declared
      obtain ⟨id, kind, slot⟩ := n
      subst kind; subst slot
      have row : (arena (hostStorage bits) x .host)[slot]? =
          some (decode ((hostStorage bits).table x) (row bits (indices x.hosts) x.tcp_sent_segments x.image slot h)) := by
        exact List.getElem?_map.trans (congrArg (Option.map _) (List.getElem?_mapIdx.trans (congrArg (Option.map _) ath)))
      rw [← Option.some.inj (row.symm.trans here)]
      refine (part _).trans (findSome_one (List.mem_reverse.mpr (List.mem_filter.mpr ⟨mem, ?_⟩)) is fun f mf w two =>
        single e mem f (List.mem_filter.mp (List.mem_reverse.mp mf)).1 v w is two)
      exact List.any_eq_true.mpr ⟨g, mem', decide_eq_true ((congrArg Prod.fst one).trans flow)⟩
    · obtain ⟨f, mf, two⟩ := table m dm w two
      exact single e mem f mf v w is two
  · rw [List.findSome?_eq_none_iff.mpr fun m dm => ?_, List.findSome?_eq_none_iff.mpr fun e mem => ?_]
    · by_contra has
      obtain ⟨w, two⟩ := Option.ne_none_iff_exists'.mp has
      exact some' ⟨e, List.mem_reverse.mp mem, w, two⟩
    · by_contra has
      obtain ⟨w, two⟩ := Option.ne_none_iff_exists'.mp has
      obtain ⟨f, mf, two⟩ := table m dm w two
      exact some' ⟨f, mf, w, two⟩

end DispatchProof.ResidentLists
