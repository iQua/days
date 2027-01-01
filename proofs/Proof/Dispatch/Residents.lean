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

open private locate from Proof.Dispatch.CutSource in
/-- The log of a run shows the header of each packet that the run cuts. -/
theorem cutSource_seen {H M X : Type} {header : X → Nat → Prop} {marks : Mark} {x : X} {log : List (Visit H M X)} {p : Nat} {source : CutSource}
    (found : cutSource header marks x log p = some source) : ∃ z ∈ x :: log.map Visit.shown, header z p := by
  by_contra none'
  push_neg at none'
  have quiet : ∀ (vs done : List (Visit H M X)), (∀ v ∈ vs, ¬header v.shown p) → locate header marks p done vs = none := by
    intro vs
    induction vs with
    | nil => intro _ _; rfl
    | cons v vs ih =>
      intro done all
      rw [locate, ite_eq_right (all v List.mem_cons_self)]
      exact ih _ fun w mem => all w (List.mem_cons_of_mem _ mem)
  rw [cutSource, ite_eq_right (none' x List.mem_cons_self),
    quiet log [] fun v mem => none' _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))] at found
  cases found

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
theorem identity_id (l : Launch HeapT M A Y) (k : Nat) : (l.setting.image.packetIdentity k).id = k := runImage_id k

/-- Each LP of the image has its own state. -/
theorem Passed.owned [Ord M] (p : Passed l.im via) (start : Starts l.im mode l.x)
    (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) : ExactStateOwnership l.setting.image :=
  DispatchProof.Projects.owned (p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start whole (log := l.log)).toProjects
    p.exact.1 p.exact.2

namespace Ended

variable (E : Ended l.setting final after) (p : Passed l.im via) (start : Starts l.im mode l.x)
  (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed)

include E start in
/-- A packet that goes nowhere is still in the store, with the CE bit of the image. -/
theorem spare {k : Nat} (spare : Spare l.setting.image l.setting.facts l.x k) :
    ∃ u, content final k = some u ∧ u.2.ecn_marked = l.setting.image.initialCE k := by
  obtain ⟨_, _, _, _, _, _, _, during⟩ := E.keeps
  obtain ⟨u, was, bit⟩ := start.spare_bit spare
  exact ⟨u, ((during.rests.idle k spare).1.trans was :), bit⟩

include E in
/-- **No pacing timer has a TCP attempt**: it carries a token, or a packet of a compute stage, or a notice. -/
theorem untimed : ∀ b ∈ after.pending, b.kind = .pacingTimer → l.setting.image.tcpAttempt b.payload = none := by
  intro b mem kind
  obtain ⟨_, _, _, _, _, _, _, during⟩ := E.keeps
  by_contra some'
  obtain ⟨n, found⟩ := Option.ne_none_iff_exists'.mp some'
  obtain ⟨t, known, data, edge⟩ := runImage_attempted found
  have named : (l.setting.image.packetIdentity b.payload).kind = .data :=
    (congrArg PacketIdentity.kind ((runImage_listed (sides := l.sides) (values := l.setting.values) (im := l.im) (x₀ := l.x)).packet known)).trans data
  obtain ⟨u, now, _, _, later⟩ := during.carries b mem ⟨kind, .inl named⟩
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp (show (SwitchArm.packets final b.payload).bind _ = some u from now)
  split at is <;> cases is
  have same := during.known b.payload _ (show l.setting.facts.identity final b.payload = some ((factsOf e.descriptor).original l.im) by
    change (SwitchArm.packets final b.payload).map _ = _; rw [stored]; rfl)
  obtain rfl := Option.some.inj (same.symm.trans known)
  apply edge
  rcases later with k | k <;> change e.descriptor.kind = _ at k <;> simp [Facts.original, factsOf, edgeOf, k, kindOf]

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
  have off : k ∉ PortRow.marked R.ports := by
    intro marked
    exact (List.nodup_append.mp once).2.2 k queued k ((R.committed_eq.symm ▸ PortRow.marks_committed _ marked) : k ∈ R.committed) rfl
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

include E p start whole in
/-- **A packet that has ended is not in the store any more.** -/
theorem live {k : Nat} {e : StoreSpec.Entry Packet} (stored : SwitchArm.packets final k = some e) :
    content final k = some (e.sourceTime, e.descriptor) := by
  cases over : e.resident.terminal with
  | false => simp [content, stored, over]
  | true =>
    obtain ⟨real, _, _, _, _, _, _, during⟩ := E.keeps
    have sends := real.leaves k e stored over
    rw [← real.counted k e stored] at sends
    obtain ⟨kind, R, mem, busy⟩ : ∃ kind, ∃ R ∈ (hostStorage l.setting.values.sent).rows final kind, k ∈ R.committed := by
      rcases Nat.add_pos_iff_pos_or_pos.mp sends with some' | some' <;>
        (obtain ⟨R, mem, is⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp some'); exact ⟨_, R, mem, is⟩)
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp at').1
    have size : ((hostStorage l.setting.values.sent).rows final kind).length = (l.setting.image.stateArena kind).length := by
      rw [(p.accepted start whole p.single).arenas]
      cases kind with
      | host => exact List.length_mapIdx.trans during.still.lengths.1
      | switch => exact List.length_mapIdx.trans during.still.lengths.2
    obtain ⟨n, declared, rfl, rfl, _⟩ := ((p.owned start whole).2 kind i).mp (size ▸ low)
    have here := E.agree n declared
    simp only [arena, List.getElem?_map, at', Option.map_some, Option.some.injEq] at here
    obtain ⟨u, now, _⟩ := E.serves start declared (k := k) (by rw [← here]; exact busy)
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

include E p start whole in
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
    · exact .inl ((p.pins start whole k).mpr spare)
  · rintro (pin | ⟨_, copy | ⟨b, mem, kind, rfl⟩⟩)
    · obtain ⟨u, now, _⟩ := E.spare start ((p.pins start whole k).mp pin)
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
            (show (Start.packets l.x b.payload).map (fun e => (factsOf e.descriptor).original l.im) = some t from was)
          have is : kindOf e.descriptor.kind = .rocePacingTimer := by
            by_cases cut : (factsOf e.descriptor).kind = .roceTrimmed
            · unfold Facts.original at is; rw [ite_eq_left cut] at is; cases is
            · rw [Facts.intact cut] at is; exact is
          obtain ⟨own, id, _⟩ := start.entry stored
          have spare := (p.spare_iff start whole own).mpr (p.token_loose (image_packet own) is)
          rw [id] at spare
          obtain ⟨u, now, _⟩ := E.spare start spare
          simp [now]
        · obtain ⟨u, now, _⟩ := during.carries b mem ⟨kind, later⟩
          exact fun none' => by rw [show content final b.payload = some u from now] at none'; cases none'

include E p start whole in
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
    · obtain ⟨v, at', is⟩ := E.spare start ((p.pins start whole k).mp (List.mem_flatMap.mpr pin))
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
      exact .inl (.inr ⟨List.mem_flatMap.mp ((p.pins start whole k).mpr spare), by rw [← is, alike at']; exact mark⟩)

/-! ### Cut packets -/

theorem _root_.DispatchProof.cut_of_shown {S : StateFamily} {image : SimulationImage S} {i k : Nat} (at' : image.headerAt i k = true) : image.cut k ≠ none := by
  intro none'
  simp [SimulationImage.headerAt, none'] at at'

omit [Ord M] in
include E in
/-- **A packet that the run has cut stays cut.** When no event is due, the log is over, so it has the first header of the packet. -/
theorem settled [Ord M] (stop : l.d.stop.val = l.im.stop_time_ns.val) {k : Nat} (cut : l.setting.image.cut k ≠ none) (stored : SwitchArm.packets final k ≠ none) :
    IsHeader final k := by
  obtain ⟨_, _, _, _, _, _, _, during⟩ := E.keeps
  obtain ⟨done, rest, q, y, old, ts, last, final', split, calls, start', _, _, _, _, _, _, stays, _⟩ := during.here
  have over : rest = [] := by
    cases calls with
    | done => rfl
    | step guard pop =>
      rw [show l.setting.d.stop.val = l.setting.image.stopTimeNs from stop] at guard
      obtain ⟨_, live, _⟩ := selected l.setting.c start'.model start'.size guard pop
      exact absurd live.2.1 (E.quiet _ live.1)
  subst over
  rw [List.append_nil] at split
  have known : l.setting.facts.identity final k ≠ none := by
    change (SwitchArm.packets final k).map _ ≠ none
    simpa using stored
  obtain ⟨c, chosen⟩ := Option.ne_none_iff_exists'.mp cut
  obtain ⟨source, found⟩ : ∃ source, cutSource l.setting.facts.header l.setting.c.marks l.setting.x₀ l.setting.log k = some source := by
    rcases during.cuts.cases_cut chosen with ⟨_, is, _⟩ | ⟨_, _, _, _, is, _⟩ <;> exact ⟨_, is⟩
  obtain ⟨z, mem, header⟩ := cutSource_seen found
  exact stays z (by rw [← split]; exact mem) k header known

include E start in
/-- **The model exports a stored header as a header.** `imported`: the packets that are cut before the start are the stored headers. -/
theorem placed (imported : ∀ q, l.setting.image.cut q = some .imported ↔ IsHeader l.x q) {k : Nat} {u : Content} (now : content final k = some u)
    (header : IsHeader final k) :
    l.setting.image.cut k = some .imported ∨ (∃ n ∈ l.setting.image.nodes, k ∈ (after.localState n).wireCopies ∧ l.setting.image.headerAt n.id k = true) ∨
      ∃ b ∈ after.pending, b.kind = .remoteArrival ∧ b.payload = k ∧ l.setting.image.headerAt b.key.originNode k = true := by
  obtain ⟨_, _, _, _, _, _, _, during⟩ := E.keeps
  rcases during.rests.ends k (by rw [show l.setting.facts.content final k = some u from now]; simp) with
    ⟨n, declared, waits⟩ | ⟨b, mem, comes | books, rfl⟩ | spare
  · exact .inr (.inl ⟨n, declared, List.mem_append_left _ waits, (during.copies.queued n declared k waits).mpr header⟩)
  · have marked := (during.copies.flying b mem comes).mpr header
    rcases comes with kind | kind
    · exact .inr (.inr ⟨b, mem, kind, rfl, marked⟩)
    · -- No other arrival brings a header.
      have valid := during.copies.valid b mem (by rw [kind]; decide)
      unfold EventCopyValid at valid
      cases cut : l.setting.image.cut b.payload with
      | none => exact absurd cut (cut_of_shown marked)
      | some c =>
        cases c with
        | imported => exact .inl rfl
        | arrival port key rest => simp only [cut, marked, ite_true, kind] at valid; simp at valid
  · obtain ⟨v, at', _, bare⟩ := during.carries b mem books
    have bare : v.2.kind = .Data ∨ v.2.kind = .StageNotify := bare.2
    obtain ⟨e, stored, cut⟩ := header
    obtain ⟨e', stored', is⟩ := Option.bind_eq_some_iff.mp (show (SwitchArm.packets final b.payload).bind _ = some v from at')
    obtain rfl := Option.some.inj (stored.symm.trans stored')
    split at is <;> cases is
    rcases bare with kind | kind <;> · rw [show e.descriptor.kind = _ from kind] at cut; cases cut
  · refine .inl ((imported k).mpr ?_)
    obtain ⟨v, was, _⟩ := start.spare_bit spare
    obtain ⟨e, stored, cut⟩ := header
    have same : content final k = content l.x k := (during.rests.idle k spare).1
    rw [was] at same
    obtain ⟨e', stored', is⟩ := Option.bind_eq_some_iff.mp (show (SwitchArm.packets final k).bind _ = some v from same)
    obtain ⟨e₀, stored₀, is₀⟩ := Option.bind_eq_some_iff.mp (show (SwitchArm.packets l.x k).bind _ = some v from was)
    obtain rfl := Option.some.inj (stored.symm.trans stored')
    split at is <;> cases is
    split at is₀
    · cases is₀
    have eq : e₀.descriptor = e.descriptor := congrArg Prod.snd (Option.some.inj is₀)
    exact ⟨e₀, stored₀, by rw [eq]; exact cut⟩

omit [Ord M] in
include E in
/-- The segments that the hosts list are those of the table. -/
theorem listed_segments {s : TcpSegment} (mem : s ∈ l.setting.image.nodes.flatMap fun n => l.setting.image.tcpSegments n (after.localState n)) :
    ∃ e ∈ final.tcp_sent_segments.entries, ∃ d ∈ e.2.entries, s.packet = identityOf d.2 := by
  obtain ⟨n, declared, inside⟩ := List.mem_flatMap.mp mem
  change s ∈ sentAt (after.localState n) at inside
  have here := E.agree n declared
  obtain ⟨id, kind, slot⟩ := n
  cases kind with
  | switch => cases inside
  | host =>
    obtain ⟨r, at', eq⟩ := List.mem_map.mp (List.mem_of_getElem? here)
    obtain ⟨i, h, _, rfl⟩ := List.mem_mapIdx.mp at'
    rw [← eq] at inside
    obtain ⟨e, me, inside⟩ := List.mem_flatMap.mp (show s ∈ List.flatMap _ _ from inside)
    obtain ⟨d, md, rfl⟩ := List.mem_map.mp inside
    exact ⟨e, (List.mem_filter.mp (List.mem_reverse.mp me)).1, d, List.mem_reverse.mp md, rfl⟩

end Ended

/-- What the model has of a packet: its id, flow, size, kind and CE bit. The other fields of the header are not here. -/
def shown (d : Packet) : PacketDescriptor := (identityOf d).toDescriptor d.ecn_marked

/-- The same of the packet that the source sent. A switch may have cut it since. -/
def sentAs (im : Image) (d : Packet) : PacketDescriptor := (originalOf im d).toDescriptor d.ecn_marked

open Classical in
/-- **The packets that a later run needs are the packets that the model lists**, at the end of a run that
    starts in the state that `new` returns. `resumable_packets` returns the packets of the store and the
    sent TCP segments that are not in the store. Both sides have the same ids in the same order, and each
    packet has the same flow, size, kind and CE bit. The theorem does not compare the other fields of a
    header (`shown`). `made` and `whole` say that no arm makes a timer token or a header. `imported`: the packets that are
    cut before the start are the stored headers. -/
theorem Passed.residents [Ord M] {l : Launch HeapT M A Y} {mode : scalar.ObservationMode} (p : Passed l.im via)
    (start : Starts l.im mode l.x) (made : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .rocePacingTimer)
    (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) (stop : l.d.stop.val = l.im.stop_time_ns.val)
    (imported : ∀ q, l.setting.image.cut q = some .imported ↔ IsHeader l.x q)
    {body : Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)}
    (run : Execution l.c l.d l.setting.image body l.setting.shape q before l.x y last final l.log frames after) {T : Type}
    {sort : core.ops.function.FnOnce T (alloc.vec.Vec scalar.ResidentPacket) (alloc.vec.Vec scalar.ResidentPacket)} {env : T}
    (orders : StoreProof.Orders StoreProof.payloadOf sort env) {out : alloc.vec.Vec Packet}
    (lists : scalar.resumable_packets sort final.packets final.tcp_sent_segments env = ok out) :
    out.val.map shown = (projectRunResult l.setting.image after).residentPackets := by
  have E := Ended.of_run (r := l.setting) run
  obtain ⟨real, _, _, _, _, _, ⟨_, copies⟩, during⟩ := E.keeps
  obtain ⟨increasing, all⟩ := Resumed.resumable real.store orders lists
  have once : HostArm.SentOnce final := during.rests.logs.1
  -- No sent segment is a packet that a switch has cut.
  have unmixed : ∀ e ∈ final.tcp_sent_segments.entries, ∀ s ∈ e.2.entries,
      kindOf s.2.kind ≠ .roceTrimmed ∧ l.setting.image.cut s.2.id.val ≠ some .imported := fun e me s ms =>
    ⟨by rw [(once.own e me s ms).2.2]; decide, during.unlisted _ ⟨e, me, s, ms, rfl⟩⟩
  have segments := named_spread once during.still E.agree (p.owned start whole) (fun _ _ => rfl) ((p.accepted start whole p.single).arenas .host)
  -- The two sides before the cuts.
  have gathered : out.val.map (sentAs l.im) = gatherResidents l.setting.image after.pending
      ((l.setting.image.nodes.flatMap after.packetStore).map PacketStoreEntry.descriptor)
      (l.setting.image.nodes.flatMap fun n => (after.localState n).wireCopies)
      (l.setting.image.nodes.flatMap fun n => (after.localState n).marked)
      (l.setting.image.nodes.flatMap fun n => l.setting.image.tcpSegments n (after.localState n)) := ?gathered
  case gathered =>
    refine Listing.sorted_ext ?_ gathered_sorted fun d => ?_
    · exact List.pairwise_map.mpr (List.pairwise_map.mp increasing)
    change _ ↔ d ∈ gatherResidents _ _ _ _ _ _
    rw [mem_gathered E.untimed (identity_id l) (fun q mem => by
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
      obtain ⟨n, declared, inside⟩ := List.mem_flatMap.mp inside
      exact ((E.wf.2.2.2.2.1 n declared).2.2 e inside).2.2) (fun k => (runImage_oracle (valued_whole whole) k).2.2) (fun s mem => by
      obtain ⟨e, me, d, md, is⟩ := E.listed_segments mem
      rw [is]; exact (unmixed e me d md).1), segments]
    have value : (((StoreProof.storeMap StoreProof.payloadOf final.packets d.id).map (·.descriptor)).or
        (Resumed.named (Resumed.segments final.tcp_sent_segments.entries) d.id)).map (sentAs l.im) = (if Ended.Lists l.setting.image after d.id then
          some ((l.setting.image.packetIdentity d.id).toDescriptor
            ((bits l.setting.image after.pending (l.setting.image.nodes.flatMap fun n => (after.localState n).marked)).contains d.id))
        else ((Resumed.named (Resumed.segments final.tcp_sent_segments.entries) d.id).map identityOf).map (·.toDescriptor false)) := by
      cases here : StoreProof.storeMap StoreProof.payloadOf final.packets d.id with
      | some r =>
        have stored : SwitchArm.packets final d.id = some (StoreProof.entryOf r) := by
          simp [StoreProof.specOf, StoreProof.storeView_eq, here]
        have now := E.live p start whole stored
        have identity := (runImage_listed (sides := l.sides) (values := l.setting.values) (im := l.im) (x₀ := l.x)).packet
          (during.identified (show l.setting.facts.identity final d.id = some ((factsOf r.descriptor).original l.im) by
            change (SwitchArm.packets final d.id).map _ = _; rw [stored]; rfl))
        have mark := E.bit p start whole now
        rw [ite_eq_left ((E.kept p start whole made d.id).mp (by simp [now]))]
        have id : r.descriptor.id.val = d.id := SwitchArm.stored_id real.store stored
        have same : (bits l.setting.image after.pending (l.setting.image.nodes.flatMap fun n => (after.localState n).marked)).contains d.id =
            r.descriptor.ecn_marked := by
          rw [Bool.eq_iff_iff, List.contains_iff_mem]; exact mark
        rw [same]
        simp only [Option.map_some, Option.some_or, Option.some.injEq]
        have identity : l.setting.image.packetIdentity d.id = originalOf l.im r.descriptor := by
          unfold originalOf; rw [id]
          exact identity.trans (by simp only [Facts.original_flow]; rfl)
        exact (congrArg (·.toDescriptor r.descriptor.ecn_marked) identity).symm
      | none =>
        have gone : content final d.id = none := by
          simp [content, StoreProof.specOf, StoreProof.storeView_eq, here]
        rw [ite_eq_right fun lists => (E.kept p start whole made d.id).mpr lists gone, Option.map_map]
        simp only [Option.map_none, Option.none_or]
        refine Option.map_congr fun s found => ?_
        obtain ⟨e, own, inside⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
        obtain ⟨seg, there, rfl⟩ := List.mem_map.mp inside
        rw [sentAs, originalOf_intact (unmixed e (List.mem_reverse.mp own) seg (List.mem_reverse.mp there)).1]
        simp [(once.own e (List.mem_reverse.mp own) seg (List.mem_reverse.mp there)).2.1]
    rw [← value, List.mem_map]
    constructor
    · rintro ⟨q, mem, rfl⟩
      rw [Option.map_eq_some_iff]; exact ⟨q, (all q).mp mem, rfl⟩
    · intro is
      obtain ⟨q, at', rfl⟩ := Option.map_eq_some_iff.mp is
      exact ⟨q, (all q).mpr at', rfl⟩
  change _ = residentCopies _ _ (gatherResidents _ _ _ _ _ _)
  rw [← gathered]
  -- What the list has of one packet, with its cut.
  have each : ∀ d ∈ out.val, (∃ e, SwitchArm.packets final d.id.val = some e ∧ e.descriptor = d ∧ content final d.id.val = some (e.sourceTime, d)) ∨
      SwitchArm.packets final d.id.val = none ∧ kindOf d.kind ≠ .roceTrimmed ∧ l.setting.image.cut d.id.val ≠ some .imported := by
    intro d mem
    have at' := (all d).mp mem
    cases here : StoreProof.storeMap StoreProof.payloadOf final.packets d.id.val with
    | some r =>
      have stored : SwitchArm.packets final d.id.val = some (StoreProof.entryOf r) := by simp [StoreProof.specOf, StoreProof.storeView_eq, here]
      simp only [here, Option.map_some, Option.some_or, Option.some.injEq] at at'
      subst at'
      exact .inl ⟨_, stored, rfl, E.live p start whole stored⟩
    | none =>
      simp only [here, Option.map_none, Option.none_or] at at'
      obtain ⟨e, own, inside⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some at')
      obtain ⟨seg, there, rfl⟩ := List.mem_map.mp inside
      exact .inr ⟨by simp [StoreProof.specOf, StoreProof.storeView_eq, here], unmixed e (List.mem_reverse.mp own) seg (List.mem_reverse.mp there)⟩
  have plain : ∀ d : Packet, kindOf d.kind ≠ .roceTrimmed → sentAs l.im d = shown d := fun d off => by
    unfold sentAs shown; rw [originalOf_intact off]
  unfold residentCopies
  cases trims : l.setting.image.trimming with
  | none =>
    refine List.map_congr_left fun d mem => (plain d fun cut => ?_).symm
    rcases each d mem with ⟨e, stored, rfl, _⟩ | ⟨_, off, _⟩
    · refine (during.copies.active e.descriptor.id.val ⟨e, stored, cut⟩).1 ?_
      unfold SimulationImage.cut; rw [trims]; rfl
    · exact off cut
  | some t =>
    have cut_eq : ∀ k, l.setting.image.cut k = t.cut k := fun k => by unfold SimulationImage.cut; rw [trims]; rfl
    dsimp only
    rw [List.map_map]
    refine List.map_congr_left fun d mem => ?_
    simp only [Function.comp_apply]
    have same : (sentAs l.im d).id = d.id.val := rfl
    rw [same]
    -- What the condition says.
    have holds : (t.cut d.id.val == some .imported ||
        (l.setting.image.nodes.flatMap fun n => (after.localState n).wireCopies.filter (l.setting.image.headerAt n.id)).contains d.id.val ||
        (after.pending.filterMap fun e => if (e.kind == .remoteArrival && l.setting.image.headerAt e.key.originNode e.payload) = true then
          some e.payload else none).contains d.id.val) = true ↔
      l.setting.image.cut d.id.val = some .imported ∨
        (∃ n ∈ l.setting.image.nodes, d.id.val ∈ (after.localState n).wireCopies ∧ l.setting.image.headerAt n.id d.id.val = true) ∨
        ∃ b ∈ after.pending, b.kind = .remoteArrival ∧ b.payload = d.id.val ∧ l.setting.image.headerAt b.key.originNode d.id.val = true := by
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_flatMap, List.mem_filter, List.mem_filterMap, cut_eq, beq_iff_eq, or_assoc]
      refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
      · rintro ⟨b, mb, is⟩
        split at is
        · rename_i both
          obtain ⟨kind, marked⟩ := Bool.and_eq_true_iff.mp both
          have is := Option.some.inj is
          exact ⟨b, mb, by simpa using kind, is, is ▸ marked⟩
        · cases is
      · rintro ⟨b, mb, kind, eq, marked⟩
        exact ⟨b, mb, by rw [ite_eq_left (by rw [eq, marked, kind]; rfl), eq]⟩
    rcases each d mem with ⟨e, stored, rfl, now⟩ | ⟨gone, off, first⟩
    · by_cases cut : kindOf e.descriptor.kind = .roceTrimmed
      · rw [ite_eq_left (holds.mpr (E.placed start imported now ⟨e, stored, cut⟩)), copies.header _ e stored cut t trims]
        rfl
      · rw [ite_eq_right fun yes => ?_, plain _ cut]
        have cuts : l.setting.image.cut e.descriptor.id.val ≠ none := by
          rcases holds.mp yes with is | ⟨n, _, _, marked⟩ | ⟨b, _, _, _, marked⟩
          · rw [is]; exact nofun
          · exact cut_of_shown marked
          · exact cut_of_shown marked
        obtain ⟨e', stored', header⟩ := E.settled stop cuts (by rw [stored]; exact nofun)
        obtain rfl := Option.some.inj (stored.symm.trans stored')
        exact cut header
    · have missing : content final d.id.val = none := by unfold content; rw [gone]; rfl
      rw [ite_eq_right fun yes => ?_, plain _ off]
      rcases holds.mp yes with is | ⟨n, declared, held, _⟩ | ⟨b, mb, kind, eq, _⟩
      · exact first is
      · obtain ⟨u, now, _⟩ := E.copies start declared held
        rw [missing] at now; cases now
      · obtain ⟨u, now, _⟩ := during.comes b mb (.inl kind)
        rw [eq, show l.setting.facts.content final d.id.val = none from missing] at now; cases now

/-- `Passed.residents` for the run of `first_run` ([Complete.lean](Complete.lean)) and of `first_swift_run`
    ([SwiftComplete.lean](SwiftComplete.lean)). `run` is what they conclude. -/
theorem Screened.residents [Ord M] {HPCC SPRAY TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image}
    {x : State} {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode} (p : Screened HPCC SPRAY im) (start : Starts im mode x)
    (options : Optioned TRIM im) {t : Tables d (first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (first HPCC SPRAY TRIM c d sides im x log).setting t)
    {body : Body Rows} {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y} {final : State} {frames : List (Frame Rows)} :
    let r := (first HPCC SPRAY TRIM c d sides im x log).setting
    ∀ (_ : Execution c d r.image body r.shape q before x y last final log frames after) {T : Type}
      {sort : core.ops.function.FnOnce T (alloc.vec.Vec scalar.ResidentPacket) (alloc.vec.Vec scalar.ResidentPacket)} {env : T}
      (_ : StoreProof.Orders StoreProof.payloadOf sort env) {out : alloc.vec.Vec Packet}
      (_ : scalar.resumable_packets sort final.packets final.tcp_sent_segments env = ok out),
      out.val.map shown = (projectRunResult r.image after).residentPackets :=
  fun run _ _ _ orders _ lists =>
    Passed.residents (l := first HPCC SPRAY TRIM c d sides im x log) p.toPassed start (Launch.unmade rfl) first_whole (congrArg UScalar.val o.stop)
      (p.loaded options start o) run orders lists

end DispatchProof.Start
