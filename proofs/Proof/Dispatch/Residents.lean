import Proof.Dispatch.Complete
import Proof.Dispatch.Pins
import Proof.Dispatch.ResidentLists

/-! # The packets that stay after a run

`Ended` is what a run leaves: the last state, in which no pending event is due. Then a stored packet
waits in a queue, or an arrival or a timer comes with it, or it went nowhere since the start (`Ended.kept`).
The CE bit in the store is the bit of that place (`Ended.bit`). `Passed.residents` puts this together with
what `resumable_packets` returns ([Resumed.lean](Resumed.lean)) and what the model lists
([ResidentLists.lean](ResidentLists.lean)). `Screened.residents` is the same for the run of `first_run` and
of `first_swift_run`. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

/-- The loop returns when no event is due. -/
theorem Loop.quiet {H M A : Type} [Ord M] {S : StateFamily} {c : Containers H M A} {image : SimulationImage S} {body : Body S}
    {cut : Option Nat} {q last : Queue H M} {before after : MachineState S} {frames : List (Frame S)}
    (loop : Loop c image body cut q before frames last after) : Check c last image.stopTimeNs cut false := by
  induction loop with
  | stop guard => exact guard
  | next _ _ _ _ ih => exact ih

end DispatchProof

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model SwitchArm Assembly ResidentLists
open scoped HostArm
open HostArm (kindOf payloads)

variable {HeapT M A Y : Type}

/-- **The end of a run**: the invariant holds, and no pending event is due. -/
structure Ended (r : Setting HeapT M A Y) (final : State) (after : MachineState Rows) : Prop where
  wf : MachineWellFormed r.image after
  agree : Agrees r.image (arena (hostStorage r.values.sent) final) after
  keeps : r.Keeps final after
  quiet : NoEligibleEvent (FelSpec.Eligible r.image.stopTimeNs r.d.cut) after.pending

theorem Ended.of_run [Ord M] {r : Setting HeapT M A Y} {body : Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows}
    {x final : State} {y : Y} {log : List (Visit HeapT M State)} {frames : List (Frame Rows)}
    (run : Execution r.c r.d r.image body r.shape q before x y last final log frames after) : Ended r final after :=
  ⟨run.pending.machine, run.synced.arena, run.synced.valid.2.2, stopped r.c run.pending.model run.pending.size run.loop.quiet⟩

variable {l : Launch HeapT M A Y} {via : Wiring.Choices} {mode : scalar.ObservationMode} {final : State} {after : MachineState Rows}

/-- A packet that goes nowhere has the CE bit of the image. -/
theorem Starts.spare_bit (start : Starts l.im mode l.x) {k : Nat} (spare : Spare l.setting.image l.setting.facts l.x k) :
    ∃ u, content l.x k = some u ∧ u.2.ecn_marked = l.setting.image.initialCE k := by
  obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp (show content l.x k ≠ none from spare.1)
  refine ⟨u, now, ?_⟩
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp (show (SwitchArm.packets l.x k).bind _ = some u from now)
  split at is
  · cases is
  cases is
  change Start.packets l.x k = some e at stored
  rw [start.table, initial, Option.map_eq_some_iff] at stored
  obtain ⟨d, found, rfl⟩ := stored
  change _ = (imageTable l.im k).any Resident.marked
  simp [imageTable, found]

/-- The image names a packet by its id. -/
theorem identity_id (l : Launch HeapT M A Y) (k : Nat) : (l.setting.image.packetIdentity k).id = k := (runImage_oracle k).1

/-- Each LP of the image has its own state. -/
theorem Passed.owned [Ord M] (p : Passed l.im via) (start : Starts l.im mode l.x) : ExactStateOwnership l.setting.image :=
  DispatchProof.Projects.owned (p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start (log := l.log)).toProjects
    p.exact.1 p.exact.2

namespace Ended

variable (E : Ended l.setting final after) (p : Passed l.im via) (start : Starts l.im mode l.x)

include E start in
/-- A packet that goes nowhere is still in the store, with the CE bit of the image. -/
theorem spare {k : Nat} (spare : Spare l.setting.image l.setting.facts l.x k) :
    ∃ u, content final k = some u ∧ u.2.ecn_marked = l.setting.image.initialCE k := by
  obtain ⟨_, _, _, _, _, _, _, during⟩ := E.keeps
  obtain ⟨u, was, bit⟩ := start.spare_bit spare
  exact ⟨u, ((during.rests.idle k spare).1.trans was :), bit⟩

include E start in
/-- **A packet in service is in the store**: its completion is not due, so it arrives later. -/
theorem serves {n : NodeDescriptor} (declared : n ∈ l.setting.image.nodes) {k : Nat}
    (busy : k ∈ (after.localState n).committedService) :
    ∃ u, content final k = some u ∧ (after.localState n).marked.contains k = u.2.ecn_marked := by
  obtain ⟨_, _, sound, _, _, _, _, during⟩ := E.keeps
  obtain ⟨b, mem, done, home, rfl⟩ := during.rests.serves n declared k busy
  have mark := (sound.serving b mem done n declared home.symm).2
  rcases during.rests.pairs b mem done (E.quiet b mem) with spare | ⟨c, coming, kind, same, _, bit⟩
  · obtain ⟨u, now, is⟩ := E.spare start spare
    exact ⟨u, now, by rw [← mark, (during.rests.idle _ spare).2.2.2.2 b mem done rfl, is]⟩
  · obtain ⟨u, now, _, is⟩ := during.comes c coming (.inl kind)
    exact ⟨u, same ▸ now, by rw [← mark, ← bit, is]⟩

include E in
/-- A packet that waits has the CE bit of the store. -/
theorem waits {n : NodeDescriptor} (declared : n ∈ l.setting.image.nodes) {k : Nat} (queued : k ∈ (after.localState n).serviceQueue) :
    ∃ u, content final k = some u ∧ (after.localState n).marked.contains k = u.2.ecn_marked := by
  obtain ⟨_, _, sound, _, _, _, _, during⟩ := E.keeps
  obtain ⟨u, now⟩ := Option.ne_none_iff_exists'.mp (during.rests.waits n declared k queued)
  refine ⟨u, now, ?_⟩
  have here := E.agree n declared
  simp only [arena, List.getElem?_map, Option.map_eq_some_iff] at here
  obtain ⟨R, _, here⟩ := here
  have once := sound.copies n declared
  rw [← here] at queued once ⊢
  have off : k ∉ R.busy.toList := fun busy => (List.nodup_append.mp once).2.2 k queued k busy rfl
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp (show (SwitchArm.packets final k).bind _ = some u from now)
  split at is
  · cases is
  cases is
  have table : (hostStorage l.setting.values.sent).table final k = some (resident e) := by simp [storage, stored]
  have waiting : k ∈ R.queue := queued
  rw [Bool.eq_iff_iff, List.contains_iff_mem]
  simp only [decode, List.mem_append, List.mem_filter, off, false_and, or_false, waiting, true_and, table, Option.any_some]
  rfl

include E start in
theorem copies {n : NodeDescriptor} (declared : n ∈ l.setting.image.nodes) {k : Nat} (held : k ∈ (after.localState n).wireCopies) :
    ∃ u, content final k = some u ∧ (after.localState n).marked.contains k = u.2.ecn_marked :=
  (List.mem_append.mp held).elim (E.waits declared) (E.serves start declared)

variable [Ord M]

include E p start in
/-- **A packet that has ended is not in the store any more.** -/
theorem live {k : Nat} {e : StoreSpec.Entry Packet} (stored : SwitchArm.packets final k = some e) :
    content final k = some (e.sourceTime, e.descriptor) := by
  cases over : e.resident.terminal with
  | false => simp [content, stored, over]
  | true =>
    obtain ⟨real, _, _, _, _, _, _, during⟩ := E.keeps
    have sends := real.leaves k e stored over
    rw [← real.counted k e stored] at sends
    obtain ⟨kind, R, mem, busy⟩ : ∃ kind, ∃ R ∈ (hostStorage l.setting.values.sent).rows final kind, R.busy = some k := by
      rcases Nat.add_pos_iff_pos_or_pos.mp sends with some' | some' <;>
        (obtain ⟨R, mem, is⟩ := List.countP_pos_iff.mp some'; exact ⟨_, R, mem, by simpa using is⟩)
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp at').1
    have size : ((hostStorage l.setting.values.sent).rows final kind).length = (l.setting.image.stateArena kind).length := by
      rw [(p.accepted start p.single).arenas]
      cases kind with
      | host => exact List.length_mapIdx.trans during.still.lengths.1
      | switch => exact List.length_mapIdx.trans during.still.lengths.2
    obtain ⟨n, declared, rfl, rfl, _⟩ := ((p.owned start).2 kind i).mp (size ▸ low)
    have here := E.agree n declared
    simp only [arena, List.getElem?_map, at', Option.map_some, Option.some.injEq] at here
    obtain ⟨u, now, _⟩ := E.serves start declared (k := k) (by rw [← here]; simp [decode, busy])
    simp [content, stored, over] at now

omit [Ord M] in
include E in
/-- The model store of an LP has each packet that the LP refers to. -/
theorem resident {n : NodeDescriptor} (declared : n ∈ l.setting.image.nodes) {r : OwnedPacketReference}
    (mem : r ∈ machineOwnedReferencesFor l.setting.image after n) :
    r.descriptor.id ∈ ((l.setting.image.nodes.flatMap after.packetStore).map PacketStoreEntry.descriptor).map (·.id) := by
  have count := (E.wf.2.2.2.2.2.1 n declared).1 r mem
  obtain ⟨e, inside, id⟩ := exists_payload_of_ownedReferenceCount_positive r _ (count ▸ List.count_pos_iff.mpr mem)
  exact List.mem_map.mpr ⟨_, List.mem_map_of_mem (List.mem_flatMap.mpr ⟨n, declared, inside⟩), id⟩

/-- `Kept` at the end of the run. -/
abbrev Lists (image : SimulationImage Rows) (s : MachineState Rows) : Nat → Prop :=
  Kept image s.pending ((image.nodes.flatMap s.packetStore).map PacketStoreEntry.descriptor)
    (image.nodes.flatMap fun n => (s.localState n).wireCopies)

include E p start in
/-- **The store has the packets that the model lists.** `made`: no new packet is a timer token. -/
theorem kept (made : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .rocePacingTimer) (k : Nat) :
    content final k ≠ none ↔ Lists l.setting.image after k := by
  obtain ⟨_, _, _, _, _, _, _, during⟩ := E.keeps
  constructor
  · intro has
    rcases during.rests.ends k has with ⟨n, declared, waits⟩ | ⟨b, mem, comes, same⟩ | spare
    · have here := E.resident declared (r := ownedQueueReference _ n.id k)
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem waits)))
      exact .inr ⟨identity_id l k ▸ here, .inl (List.mem_flatMap.mpr ⟨n, declared, List.mem_append_left _ waits⟩)⟩
    · have kind : b.kind = .packetArrival ∨ b.kind = .remoteArrival ∨ b.kind = .pacingTimer := by
        rcases comes with (kind | kind) | books
        · exact .inr (.inl kind)
        · exact .inl kind
        · exact .inr (.inr books.1)
      obtain ⟨_, n, declared, home, _⟩ := E.wf.2.2.2.1 b mem
      refine .inr ⟨?_, .inr ⟨b, mem, kind, same⟩⟩
      subst same
      have here := E.resident declared (r := ownedEventReference _ b) (List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨mem, by rcases kind with kind | kind | kind <;> simp [home, kind]⟩)))
      exact identity_id l b.payload ▸ here
    · exact .inl ((p.pins start k).mpr spare)
  · rintro (pin | ⟨_, copy | ⟨b, mem, kind, rfl⟩⟩)
    · obtain ⟨u, now, _⟩ := E.spare start ((p.pins start k).mp pin)
      simp [now]
    · obtain ⟨n, declared, copy⟩ := List.mem_flatMap.mp copy
      obtain ⟨u, now, _⟩ := E.copies start declared copy
      simp [now]
    · rcases kind with kind | kind | kind
      · obtain ⟨u, now, _⟩ := during.comes b mem (.inr kind)
        exact fun none' => by rw [show content final b.payload = some u from now] at none'; cases none'
      · obtain ⟨u, now, _⟩ := during.comes b mem (.inl kind)
        exact fun none' => by rw [show content final b.payload = some u from now] at none'; cases none'
      · rcases (during.begins b mem).timer kind with token | later
        · obtain ⟨t, was, is⟩ := runImage_tokens made token
          obtain ⟨e, stored, rfl⟩ := Option.map_eq_some_iff.mp
            (show (Start.packets l.x b.payload).map (fun e => factsOf e.descriptor) = some t from was)
          obtain ⟨own, id, _⟩ := start.entry stored
          have spare := (p.spare_iff start own).mpr (p.token_loose (image_packet own) is)
          rw [id] at spare
          obtain ⟨u, now, _⟩ := E.spare start spare
          simp [now]
        · obtain ⟨u, now, _⟩ := during.carries b mem ⟨kind, later⟩
          exact fun none' => by rw [show content final b.payload = some u from now] at none'; cases none'

include E p start in
/-- **The CE bit of a stored packet is the bit that the model lists.** -/
theorem bit {k : Nat} {u : Content} (now : content final k = some u) :
    k ∈ bits l.setting.image after.pending (l.setting.image.nodes.flatMap fun n => (after.localState n).marked) ↔
      u.2.ecn_marked = true := by
  obtain ⟨_, _, sound, _, _, _, _, during⟩ := E.keeps
  have alike {v : Content} (v' : content final k = some v) : v = u := Option.some.inj (v'.symm.trans now)
  simp only [bits, markedPayloads, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map]
  constructor
  · rintro ((⟨n, declared, mark⟩ | ⟨pin, mark⟩) | ⟨b, ⟨mem, mark⟩, rfl⟩)
    · obtain ⟨v, at', is⟩ := E.copies start declared ((sound.marks n declared).2 k mark).1
      rw [← alike at', ← is]; exact List.contains_iff_mem.mpr mark
    · obtain ⟨v, at', is⟩ := E.spare start ((p.pins start k).mp (List.mem_flatMap.mpr pin))
      rw [← alike at', is]; exact mark
    · rcases (during.valid b mem mark).2 with ⟨kind, _⟩ | kind | kind
      · obtain ⟨v, at', _, is⟩ := during.comes b mem (.inr kind)
        rw [← alike at', ← is]; exact mark
      · obtain ⟨v, at', _, is⟩ := during.comes b mem (.inl kind)
        rw [← alike at', ← is]; exact mark
      · obtain ⟨_, n, declared, home, _⟩ := E.wf.2.2.2.1 b mem
        obtain ⟨busy, is⟩ := sound.serving b mem kind n declared home.symm
        obtain ⟨v, at', bit⟩ := E.serves start declared busy
        rw [← alike at', ← bit, ← is]; exact mark
  · intro mark
    rcases during.rests.ends k (by rw [show l.setting.facts.content final k = some u from now]; simp) with
      ⟨n, declared, waits⟩ | ⟨b, mem, comes | books, rfl⟩ | spare
    · obtain ⟨v, at', is⟩ := E.waits declared waits
      exact .inl (.inl ⟨n, declared, List.contains_iff_mem.mp (by rw [is, alike at']; exact mark)⟩)
    · obtain ⟨v, at', _, is⟩ := during.comes b mem comes
      exact .inr ⟨b, ⟨mem, by rw [is, alike at']; exact mark⟩, rfl⟩
    · obtain ⟨v, at', _, bare⟩ := during.carries b mem books
      have bare : v.2.ecn_marked = false := bare.1
      rw [alike at', mark] at bare; cases bare
    · obtain ⟨v, at', is⟩ := E.spare start spare
      exact .inl (.inr ⟨List.mem_flatMap.mp ((p.pins start k).mpr spare), by rw [← is, alike at']; exact mark⟩)

end Ended

/-- What the model has of a packet: its id, flow, size, kind and CE bit. The other fields of the header are not here. -/
def shown (d : Packet) : PacketDescriptor := (identityOf d).toDescriptor d.ecn_marked

open Classical in
/-- **The packets that a later run needs are the packets that the model lists**, at the end of a run that
    starts in the state that `new` returns. `resumable_packets` returns the packets of the store and the
    sent TCP segments that are not in the store. Both sides have the same ids in the same order, and each
    packet has the same flow, size, kind and CE bit. The theorem does not compare the other fields of a
    header (`shown`). `made` says that no arm makes a timer token. -/
theorem Passed.residents [Ord M] {l : Launch HeapT M A Y} {mode : scalar.ObservationMode} (p : Passed l.im via)
    (start : Starts l.im mode l.x) (made : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .rocePacingTimer)
    {body : Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (run : Execution l.c l.d l.setting.image body l.setting.shape q before l.x y last final l.log frames after) {T : Type}
    {sort : core.ops.function.FnOnce T (alloc.vec.Vec scalar.ResidentPacket) (alloc.vec.Vec scalar.ResidentPacket)} {env : T}
    (orders : StoreProof.Orders StoreProof.payloadOf sort env) {out : alloc.vec.Vec Packet}
    (lists : scalar.resumable_packets sort final.packets final.tcp_sent_segments env = ok out) :
    out.val.map shown = (projectRunResult l.setting.image after).residentPackets := by
  have E := Ended.of_run (r := l.setting) run
  obtain ⟨real, _, _, _, _, _, _, during⟩ := E.keeps
  obtain ⟨increasing, all⟩ := Resumed.resumable real.store orders lists
  have once : HostArm.SentOnce final := during.rests.logs.1
  have segments := named_spread once during.still E.agree (p.owned start) (fun _ _ => rfl) ((p.accepted start p.single).arenas .host)
  refine Listing.sorted_ext ?_ gathered_sorted fun d => ?_
  · exact List.pairwise_map.mpr (List.pairwise_map.mp increasing)
  change _ ↔ d ∈ gatherResidents _ _ _ _ _ _
  rw [mem_gathered (fun _ => rfl) (identity_id l) (fun q mem => by
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨n, declared, inside⟩ := List.mem_flatMap.mp inside
    exact ((E.wf.2.2.2.2.1 n declared).2.2 e inside).2.2), segments]
  have value : (((StoreProof.storeMap StoreProof.payloadOf final.packets d.id).map (·.descriptor)).or
      (Resumed.named (Resumed.segments final.tcp_sent_segments.entries) d.id)).map shown = (if Ended.Lists l.setting.image after d.id then
        some ((l.setting.image.packetIdentity d.id).toDescriptor
          ((bits l.setting.image after.pending (l.setting.image.nodes.flatMap fun n => (after.localState n).marked)).contains d.id))
      else ((Resumed.named (Resumed.segments final.tcp_sent_segments.entries) d.id).map identityOf).map (·.toDescriptor false)) := by
    cases here : StoreProof.storeMap StoreProof.payloadOf final.packets d.id with
    | some r =>
      have stored : SwitchArm.packets final d.id = some (StoreProof.entryOf r) := by
        simp [StoreProof.specOf, StoreProof.storeView_eq, here]
      have now := E.live p start stored
      have identity := (runImage_listed (sides := l.sides) (values := l.setting.values) (im := l.im) (x₀ := l.x)).packet
        (during.identified (show l.setting.facts.identity final d.id = some (factsOf r.descriptor) by
          change (SwitchArm.packets final d.id).map _ = _; rw [stored]; rfl))
      have mark := E.bit p start now
      rw [ite_eq_left ((E.kept p start made d.id).mp (by simp [now]))]
      have id : r.descriptor.id.val = d.id := SwitchArm.stored_id real.store stored
      have same : (bits l.setting.image after.pending (l.setting.image.nodes.flatMap fun n => (after.localState n).marked)).contains d.id =
          r.descriptor.ecn_marked := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem]; exact mark
      rw [same]
      simp only [Option.map_some, Option.some_or, Option.some.injEq]
      exact (congrArg (·.toDescriptor r.descriptor.ecn_marked) (identity.trans (by rw [← id]))).symm
    | none =>
      have gone : content final d.id = none := by
        simp [content, StoreProof.specOf, StoreProof.storeView_eq, here]
      rw [ite_eq_right fun lists => (E.kept p start made d.id).mpr lists gone, Option.map_map]
      simp only [Option.map_none, Option.none_or]
      refine Option.map_congr fun s found => ?_
      obtain ⟨e, own, inside⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
      obtain ⟨seg, there, rfl⟩ := List.mem_map.mp inside
      simp [shown, (once.own e (List.mem_reverse.mp own) seg (List.mem_reverse.mp there)).2]
  rw [← value, List.mem_map]
  constructor
  · rintro ⟨q, mem, rfl⟩
    rw [Option.map_eq_some_iff]; exact ⟨q, (all q).mp mem, rfl⟩
  · intro is
    obtain ⟨q, at', rfl⟩ := Option.map_eq_some_iff.mp is
    exact ⟨q, (all q).mpr at', rfl⟩

/-- `Passed.residents` for the run of `first_run` ([Complete.lean](Complete.lean)) and of `first_swift_run`
    ([SwiftComplete.lean](SwiftComplete.lean)). `run` is what they conclude. -/
theorem Screened.residents [Ord M] {HPCC SPRAY : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image}
    {x : State} {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} (p : Screened HPCC SPRAY im) (start : Starts im mode x)
    {body : Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)} :
    let r := (first HPCC SPRAY c d sides im x log).setting
    ∀ (_ : Execution c d r.image body r.shape q before x y last final log frames after) {T : Type}
      {sort : core.ops.function.FnOnce T (alloc.vec.Vec scalar.ResidentPacket) (alloc.vec.Vec scalar.ResidentPacket)} {env : T}
      (_ : StoreProof.Orders StoreProof.payloadOf sort env) {out : alloc.vec.Vec Packet}
      (_ : scalar.resumable_packets sort final.packets final.tcp_sent_segments env = ok out),
      out.val.map shown = (projectRunResult r.image after).residentPackets :=
  fun run _ _ _ orders _ lists =>
    Passed.residents (l := first HPCC SPRAY c d sides im x log) p.toPassed start (Launch.unmade rfl) run orders lists

end DispatchProof.Start
