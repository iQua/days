import Proof.Pfc.ValidatedCapture

/-! Exercise the extracted source forecast on the compiled FIFO traffic. -/

namespace PfcControl.Validated.Witness

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control
open RustTime.validate.pfc RustTime.validate.pfc.forecast

def inventory : Forecast.Inventory where
  packets id := initial.filter fun d => d.flow == id
  live id := initial.any fun d => d.id == id
  markable _ := false
  roceAck _ := 0#u64

private def transport : Transport Unit where
  tcp_limit _ g t := tcp_ledger_limit items g.next_emission.status t (inventory.packets g.flow)
  live_tcp _ id := ok (inventory.liveTcp id)
  can_mark _ id := ok (inventory.markable id)
  resident_roce _ id := ok (inventory.residentRoce id)
  reply_size _ f := ok (inventory.roceAck f)

private theorem supplied : Forecast.Supply items transport () inventory :=
  ⟨fun g _ _ h => ⟨_, enumeration (inventory.packets g.flow), h⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

abbrev Bounds := LinkId → Option Admission.Counters

def tracked : List LinkId := [15#u64, 5#u64, 7#u64, 11#u64, 14#u64]

private def zero : Bounds := fun link =>
  if link ∈ tracked then some (class3 0#u64) else none

private def limits : Limits Bounds where
  maximum current link := ok (current link, fun value i => if i = link then value else current i)

private def db : Forecast.Maxima limits where
  row state := state
  lookup := by
    intro s k row back call
    simp [limits] at call
    obtain ⟨rfl, rfl⟩ := call
    exact ⟨rfl, fun _ _ _ => rfl⟩

private def bounded (s : Bounds) : Prop :=
  ∀ row, s 5#u64 = some row → Admission.word row 3 ≤ 1000

private def fresh : PacketPosition := ⟨core.num.Usize.MAX, core.num.Usize.MAX⟩

/-- Include each of the observed 1000-byte source frames on its
unfiltered path. This upper bound complements frames_cover below. -/
private theorem path (route : Slice LinkId) (p : Usize) (hp : p.val < 8)
    (s : Bounds) (cap : bounded s) (i : Usize) :
    ∃ t, include_loop limits s route fresh 1000#u64 p i = ok t ∧ bounded t := by
  rw [include_loop]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse => exact ⟨s, rfl, cap⟩
  case isTrue more =>
    let link := route.val[i.val]
    obtain ⟨next, step, idx⟩ := increment i (by scalar_tac)
    have enters : fresh.can_cross i = ok true := by simp [fresh, PacketPosition.can_cross]
    simp only [enters, bind_ok, ↓reduceIte, Slice.index_usize, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem more, limits, uncurry, step]
    cases row : s link with
    | none =>
      let mid := fun l => if l = link then none else s l
      have kept : bounded mid := by
        intro r value
        simp [mid] at value
        exact cap _ value.2
      simp only [bind_ok]
      exact path route p hp mid kept next
    | some v =>
      let value := v.val[p.val]'(by simpa using hp)
      obtain ⟨a, put, eq⟩ := Protocols.success
        (Aeneas.Std.Array.update_spec v p (core.cmp.impls.OrdU64.max value 1000#u64)
          (by simpa using hp))
      let mid := fun l => if l = link then some a else s l
      have kept : bounded mid := by
        intro r read
        by_cases same : 5#u64 = link
        · simp [mid, same] at read
          have prior := cap v (same.symm ▸ row)
          rw [← read, eq]
          by_cases hit : p.val = 3
          · simp [value, Admission.word, hit, core.cmp.impls.OrdU64.max_val] at prior ⊢
            exact prior
          · simpa [Admission.word, Ne.symm hit] using prior
        · exact cap _ (by simpa [mid, same] using read)
      simp only [Admission.index_slot _ _ hp,
        lift, bind_ok, show v.val[p.val]'(by simpa using hp) = value from rfl, put]
      exact path route p hp mid kept next
termination_by route.val.length - i.val
decreasing_by all_goals omega

private abbrev SourceItem := core.result.Result Forecast.GeneratorEntry Unit

private def stage (rows : List Forecast.GeneratorEntry) : List SourceItem :=
  rows.map core.result.Result.Ok

private def thousand (entry : Forecast.GeneratorEntry) : Prop :=
  entry.1.priority.val < 8 ∧
  sizes transport () entry.1 entry.2.1 entry.2.2 = ok (1000#u64, 0#u64)

private theorem all_sources : ∀ entry ∈ sources, thousand entry := by
  intro entry mem
  simp only [sources, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  all_goals
    refine ⟨by decide, ?_⟩
    simp [sizes, genA, genB, genC, generator, bne_iff_ne]

private theorem produce (s : Bounds) (cap : bounded s) (rows : List Forecast.GeneratorEntry)
    (sized : ∀ entry ∈ rows, thousand entry) :
    ∃ t, frames_loop1 limits transport items s () (stage rows) = ok (.Ok (), t) ∧ bounded t := by
  induction rows generalizing s with
  | nil =>
    rw [frames_loop1]
    exact ⟨s, by simp [stage, items, uncurry], cap⟩
  | cons entry tail ih =>
    obtain ⟨f, g, n⟩ := entry
    obtain ⟨valid, offered⟩ := sized _ (.head _)
    change sizes transport () f g n = ok (1000#u64, 0#u64) at offered
    let c := core.convert.num.FromUsizeU8.from f.priority
    have hp : c.val < 8 := by simpa [c] using valid
    obtain ⟨mid, run, kept⟩ := path f.route.deref c hp s cap 0#usize
    obtain ⟨t, rest, done⟩ := ih mid kept (fun e h => sized e (.tail _ h))
    refine ⟨t, ?_, done⟩
    rw [frames_loop1]
    have placed : «include» limits s (alloc.vec.Vec.deref f.route) fresh f.priority 1000#u64 =
        ok mid := by
      rw [«include»]
      simp only [lift, bind_ok]
      exact run
    simp only [stage, items, List.map_cons, List.head?_cons, List.tail_cons, bind_ok, uncurry,
      offered, bne_iff_ne, ite_eq_left (show 1000#u64 ≠ 0#u64 by decide),
      show PacketPosition.Insts.CoreDefaultDefault.default = ok fresh from rfl, placed,
      ne_eq, not_true_eq_false, ↓reduceIte]
    exact rest

/-- The compiled image has no unscheduled residents. All three
constant sources run through the extracted sizes and route passes. -/
def SourceRun : Prop :=
  Forecast.Supply items transport () inventory ∧
  ∃ t row,
    frames limits transport items items zero () [] (stage sources) = ok (.Ok (), t) ∧
    t ingress.controlled_link = some row ∧
    Admission.word row 3 = 1000 ∧
    ∀ size, Forecast.Possible inventory [] sources ingress.controlled_link 3 size → size ≤ 1000

theorem source_run : SourceRun := by
  have start : zero ingress.controlled_link = some (class3 0#u64) := by
    unfold zero
    rw [ite_eq_left (by decide)]
  have cap : bounded zero := by
    intro row read
    change zero ingress.controlled_link = some row at read
    rw [start, Option.some.injEq] at read
    subst row
    decide
  obtain ⟨t, produced, boundedAfter⟩ := produce zero cap sources all_sources
  have run : frames limits transport items items zero () [] (stage sources) = ok (.Ok (), t) := by
    rw [frames, frames_loop0]
    simp only [items, List.head?_nil, List.tail_nil, uncurry, bind_ok]
    exact produced
  obtain ⟨row, atLink, enough⟩ := Forecast.frames_cover db supplied (p := 3) (by decide)
    (link := ingress.controlled_link) (s := zero) (before := class3 0#u64)
    (staged := sources) (E := Unit) start (enumeration []) (enumeration (stage sources)) run
  have possible : Forecast.Possible inventory [] sources ingress.controlled_link 3 1000 := by
    refine .inr ⟨_, .head _, 0, false, ?_, ?_, rfl, ?_⟩
    · intro x h
      cases h
    · rfl
    · exact .tail _ (.head _)
  have exactSize := Nat.le_antisymm (boundedAfter row atLink) (enough _ possible)
  exact ⟨supplied, t, row, run, atLink, exactSize, fun n h => (enough n h).trans_eq exactSize⟩

end PfcControl.Validated.Witness
