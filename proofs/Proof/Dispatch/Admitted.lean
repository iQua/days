import Proof.Dispatch.Channel
import Proof.Dispatch.Structure

/-! # Admission from the shipped structural validators: proofs

The node-ID check makes every descriptor's ID its position. A successful
header scan checked every initial event: its key exceeds the previous one,
its origin and target are declared, its phase is canonical and its target's
role has a handler. On D1c's projections (`Binding.nodes`, `Startup.same`)
these are five conjuncts of `StaticImageWellFormed` and all of
`InitialEventsRoleCorrect`. The checks of the link and channel tables give
seven more: a link's ID is its position, its endpoints are declared and its rate
is positive, and the four conditions of [Channel.lean](Channel.lean). -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily}

/-- A bound computation that succeeds ran its first step successfully. -/
private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {r : β}
    (h : (m >>= f) = ok r) : ∃ x, m = ok x ∧ f x = ok r := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis => simp at h
  | div => simp at h

private theorem cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp only [UScalarTy.Usize_numBits_eq] at this
  calc x.val < 2 ^ System.Platform.numBits := this
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num)
        (by cases System.Platform.numBits_eq <;> simp_all)

private theorem cast_usize (x : U64) (y : Usize) (h : x.val < y.val) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := y.hBounds
  simp only [UScalarTy.Usize_numBits_eq] at this ⊢
  omega

/-! ## The node table -/

theorem node_ids_loop_dense (nodes : Slice Descriptor) (count : U64)
    (_len : count.val = nodes.val.length) :
    ∀ (n : Nat) (i : Usize), nodes.val.length - i.val = n →
      validate.structure.node_ids_loop nodes count i = ok (.Ok ()) →
      ∀ j (h : j < nodes.val.length), i.val ≤ j → (nodes.val[j]).id.val = j := by
  intro n
  induction n with
  | zero =>
    intro i hn _ j h hj
    omega
  | succ n ih =>
    intro i hn run j h hj
    have lt : i.val < nodes.val.length := by omega
    rw [validate.structure.node_ids_loop] at run
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, lt, ↓reduceIte] at run
    obtain ⟨x, get, xv⟩ := Protocols.success (Slice.index_usize_spec nodes i lt)
    simp only [get, bind_ok, lift] at run
    have c := cast_u64 i
    split at run
    · simp at run
    split at run
    · simp at run
    split at run
    · simp at run
    rename_i below above differ
    have same : x.id.val = i.val := by simpa [c] using differ
    obtain ⟨i1, inc, iv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val = i.val + 1 := by simpa using iv
    simp only [inc, bind_ok] at run
    by_cases at_i : j = i.val
    · subst at_i
      rw [← xv]; exact same
    · exact ih i1 (by omega) run j h (by omega)

/-- A successful node-ID check: every descriptor's ID is its position. -/
theorem node_ids_dense {nodes : Slice Descriptor}
    (ok_ids : validate.structure.node_ids nodes = ok (.Ok ())) :
    ∀ j (h : j < nodes.val.length), (nodes.val[j]).id.val = j := by
  unfold validate.structure.node_ids at ok_ids
  simp only [lift, bind_ok] at ok_ids
  intro j h
  exact node_ids_loop_dense nodes _ (by rw [cast_u64]; rfl) _ 0#usize rfl ok_ids j h (by simp)

theorem unique_of_dense {nodes : List Descriptor}
    (dense : ∀ j (h : j < nodes.length), (nodes[j]).id.val = j) :
    ((nodes.map descriptor).map NodeDescriptor.id).Nodup := by
  have : (nodes.map descriptor).map NodeDescriptor.id = List.range nodes.length := by
    apply List.ext_getElem (by simp)
    intro j h _
    simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, descriptor]
    exact dense j (by simpa using h)
  rw [this]
  exact List.nodup_range

/-! ## One event header -/

theorem le_trait_refines (a b : event.EventKey) :
    core.cmp.PartialOrd.le.trait_default event.EventKey.Insts.CoreCmpPartialOrdEventKey a b =
      ok (decide (key a ≤ key b)) := by
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body, event.EventKey.Insts.CoreCmpPartialOrdEventKey.partial_cmp,
    cmp_refines, bind_tc_ok, bind_ok]
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  have le (x y : DaysExecutor.EventKey) : x ≤ y ↔ x.lexLE y := Iff.rfl
  split_ifs <;>
    simp_all [key, DaysExecutor.EventKey.lexLT, DaysExecutor.EventKey.lexLE] <;> omega

/-- What one successful header check establishes, on the projected types. -/
structure HeaderFacts (nodes : List Descriptor) (events : List Raw) (i : Nat) (e : Raw) : Prop where
  ordered : ∀ (_ : 0 < i) (h : i - 1 < events.length), key (events[i - 1]).key < key e.key
  origin : ∃ n ∈ nodes, n.id = e.key.origin_node
  target : ∃ n ∈ nodes, n.id = e.target ∧ roleSupports (role n.kind) (kind e.kind)
  phase : e.key.phase.val = eventPhase (kind e.kind)

private theorem not_le_lt {a b : DaysExecutor.EventKey} (h : ¬ a ≤ b) : b < a := by
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  have le (x y : DaysExecutor.EventKey) : x ≤ y ↔ x.lexLE y := Iff.rfl
  simp only [lt, le, DaysExecutor.EventKey.lexLT, DaysExecutor.EventKey.lexLE] at *
  omega

/- The checks after the order check, shared by both branches of `header`. -/
set_option hygiene false in
local macro "header_tail" : tactic => `(tactic| (
  obtain ⟨o, ho, passed⟩ := bind_eq_ok passed
  rcases o with _ | origin
  · simp at passed
  simp only at passed
  obtain ⟨t, ht, passed⟩ := bind_eq_ok passed
  rcases t with _ | target
  · simp at passed
  simp only at passed
  obtain ⟨ph, phase, phv⟩ := event_phase_refines x.kind
  rw [phase, bind_ok] at passed
  split at passed
  · simp at passed
  rename_i same_phase
  obtain ⟨handler, hr, passed⟩ := bind_eq_ok passed
  rcases handler with _ | h
  · simp [core.option.Option.is_none] at passed
  obtain ⟨omem, oid⟩ := node_at_some ho
  obtain ⟨tmem, tid⟩ := node_at_some ht
  refine ⟨⟨origin, omem, oid⟩, ⟨target, tmem, tid, (supported_iff _ _).mp ⟨h, hr⟩⟩, ?_⟩
  rw [← phv]
  simpa using same_phase))

theorem header_facts {nodes : Slice Descriptor} {events : Slice Raw} {i : Usize}
    {p : Descriptor × Descriptor}
    (passed : validate.structure.header nodes events i = ok (.Ok p)) :
    ∃ (h : i.val < events.val.length), HeaderFacts nodes.val events.val i.val (events.val[i.val]) := by
  have lt : i.val < events.val.length := by
    by_contra out
    unfold validate.structure.header at passed
    have none : Slice.index_usize events i = fail .arrayOutOfBounds := by
      simp [Slice.index_usize, List.getElem?_eq_none (by omega : events.val.length ≤ i.val)]
    rw [none] at passed
    simp at passed
  refine ⟨lt, ?_⟩
  obtain ⟨x, get, xv⟩ := Protocols.success (Slice.index_usize_spec events i lt)
  rw [← xv]
  unfold validate.structure.header at passed
  rw [get, bind_ok] at passed
  split at passed
  · rename_i pos
    have pos' : 0 < i.val := by simpa using pos
    obtain ⟨j, dec, jv⟩ := Protocols.success (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    have jv' : j.val = i.val - 1 := by have := jv; simp at this; omega
    rw [dec, bind_ok] at passed
    obtain ⟨y, get1, yv⟩ := Protocols.success
      (Slice.index_usize_spec events j (by simp only [Slice.length]; omega))
    rw [get1, bind_ok, le_trait_refines, bind_ok] at passed
    split at passed
    · simp at passed
    rename_i later
    have order : key y.key < key x.key := not_le_lt (by simpa using later)
    suffices tail : (∃ n ∈ nodes.val, n.id = x.key.origin_node) ∧
        (∃ n ∈ nodes.val, n.id = x.target ∧ roleSupports (role n.kind) (kind x.kind)) ∧
        x.key.phase.val = eventPhase (kind x.kind) by
      refine ⟨fun _ h => ?_, tail.1, tail.2.1, tail.2.2⟩
      have : events.val[i.val - 1] = y := by rw [yv]; simp [jv']
      rw [this]; exact order
    header_tail
  · rename_i zero
    have zero' : i.val = 0 := by simp at zero; scalar_tac
    suffices tail : (∃ n ∈ nodes.val, n.id = x.key.origin_node) ∧
        (∃ n ∈ nodes.val, n.id = x.target ∧ roleSupports (role n.kind) (kind x.kind)) ∧
        x.key.phase.val = eventPhase (kind x.kind) by
      exact ⟨fun pos => absurd pos (by omega), tail.1, tail.2.1, tail.2.2⟩
    header_tail

/-! ## The scan -/

theorem scan_loop_headers {E T : Type} (body : core.ops.function.FnMut T
      (Usize × Raw × Descriptor × Descriptor) (core.result.Result Unit E))
    (nodes : Slice Descriptor) (events : Slice Raw) (after : T) :
    ∀ (n : Nat) (i : Usize) (visit : T), events.val.length - i.val = n →
      validate.structure.initial_events_loop body nodes events visit i = ok (.Ok (), after) →
      ∀ j (h : j < events.val.length), i.val ≤ j →
        HeaderFacts nodes.val events.val j (events.val[j]) := by
  intro n
  induction n with
  | zero =>
    intro i visit hn _ j h hj
    omega
  | succ n ih =>
    intro i visit hn run j h hj
    have lt : i.val < events.val.length := by omega
    rw [validate.structure.initial_events_loop] at run
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, lt, ↓reduceIte] at run
    obtain ⟨r, hh, run⟩ := bind_eq_ok run
    rcases r with pair | _
    swap
    · simp at run
    obtain ⟨_, facts⟩ := header_facts hh
    obtain ⟨origin, target⟩ := pair
    obtain ⟨x, get, xv⟩ := Protocols.success (Slice.index_usize_spec events i lt)
    simp only [get, bind_ok] at run
    obtain ⟨out, hc, run⟩ := bind_eq_ok run
    obtain ⟨r1, visit1⟩ := out
    rcases r1 with _ | _
    swap
    · simp at run
    obtain ⟨i1, inc, iv⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val = i.val + 1 := by simpa using iv
    simp only [inc, bind_ok] at run
    by_cases at_i : j = i.val
    · subst at_i; exact facts
    · exact ih i1 visit1 (by omega) run j h (by omega)

theorem Scanned.headers {nodes : Slice Descriptor} {events : Slice Raw} (scan : Scanned nodes events) :
    ∀ j (h : j < events.val.length), HeaderFacts nodes.val events.val j (events.val[j]) :=
  fun j h => scan_loop_headers scan.body nodes events scan.after _ 0#usize scan.visit rfl scan.ran
    j h (by simp)

/-! ## On D1c's projections -/

private theorem chain_pairwise {xs : List DaysExecutor.Event}
    (adjacent : ∀ j (h : j + 1 < xs.length), (xs[j]).key < (xs[j + 1]).key) :
    xs.Pairwise (fun left right => left.key < right.key) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    refine List.Pairwise.cons ?_ (ih fun j h => adjacent (j + 1) (by simp; omega))
    have head : ∀ j (h : j < rest.length), a.key < (rest[j]).key := by
      intro j h
      induction j with
      | zero => exact adjacent 0 (by simp; omega)
      | succ j hj =>
        exact EventKey.lt_trans (hj (by omega)) (adjacent (j + 1) (by simp; omega))
    intro b mem
    obtain ⟨j, h, rfl⟩ := List.getElem_of_mem mem
    exact head j h

theorem headers (marks : Raw → Bool) {d : Driver A X Y} {events : Slice Raw}
    {image : SimulationImage S}
    (nodes : d.nodes.val.map descriptor = image.nodes)
    (same : events.val.map (project marks) = image.initialEvents)
    (valid : Validated d events) : Headers image := by
  have dense := node_ids_dense valid.ids
  have facts := valid.scan.headers
  have declared {id : event.NodeId} (found : ∃ n ∈ d.nodes.val, n.id = id) :
      ∃ n ∈ image.nodes, n.id = id.val := by
    obtain ⟨n, mem, rfl⟩ := found
    exact ⟨descriptor n, nodes ▸ List.mem_map_of_mem mem, rfl⟩
  have each (e : DaysExecutor.Event) (mem : e ∈ image.initialEvents) :
      ∃ j, ∃ h : j < events.val.length, e = project marks (events.val[j]) := by
    rw [← same] at mem
    obtain ⟨r, rmem, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, h, rfl⟩ := List.getElem_of_mem rmem
    exact ⟨j, h, rfl⟩
  have ordered : InitialEventsOrdered image := by
    unfold InitialEventsOrdered
    rw [← same]
    apply chain_pairwise
    intro j h
    have h' : j + 1 < events.val.length := by simpa using h
    have := (facts (j + 1) h').ordered (by omega) (by omega)
    simpa [project, wire] using this
  refine ⟨?_, ?_, ordered, ?_, ?_, ?_⟩
  · unfold UniqueNodeIds
    rw [← nodes]
    exact unique_of_dense dense
  · unfold UniqueEventKeys
    refine List.pairwise_map.mpr (ordered.imp ?_)
    intro a b lt same
    rw [same] at lt
    exact EventKey.lt_irrefl _ lt
  · intro e mem
    obtain ⟨j, h, rfl⟩ := each e mem
    obtain ⟨n, nmem, nid, _⟩ := (facts j h).target
    obtain ⟨m, mmem, mid⟩ := declared ⟨n, nmem, nid⟩
    exact ⟨m, mmem, mid⟩
  · intro e mem
    obtain ⟨j, h, rfl⟩ := each e mem
    exact ⟨(facts j h).phase, declared (facts j h).origin⟩
  · intro e mem
    obtain ⟨j, h, rfl⟩ := each e mem
    obtain ⟨n, nmem, nid, supports⟩ := (facts j h).target
    exact ⟨descriptor n, nodes ▸ List.mem_map_of_mem nmem, by simp [project, wire, descriptor, nid],
      supports⟩

/-! ## The link and channel tables -/

/-- What `Tables` establishes about the image's links and channels. -/
structure Connected (image : SimulationImage S) : Prop where
  unique : UniqueLinkIds image
  rates : PositiveLinkRates image
  endpoints : DeclaredLinkEndpoints image
  routes : UniqueChannelRoutes image
  bounds : PositiveChannelBounds image
  channels : DeclaredChannelEndpoints image
  directed : ChannelsReferenceDirectedLinks image

theorem Tables.facts {d : Driver A X Y} {image : SimulationImage S}
    (nodes : d.nodes.val.map descriptor = image.nodes) (ids : UniqueNodeIds image)
    (t : Tables d image) : Connected image := by
  have dense := link_ids_dense t.ids
  have facts : ∀ l ∈ t.links.val, LinkFacts d.nodes.val l := by
    intro l mem
    obtain ⟨j, h, rfl⟩ := List.getElem_of_mem mem
    have ends := t.ends
    unfold validate.structure.links at ends
    exact links_loop_facts d.nodes t.links _ 0#usize rfl ends j h (by simp)
  have declared {id : event.NodeId} (found : ∃ n ∈ d.nodes.val, n.id = id) :
      ∃ n ∈ image.nodes, n.id = id.val := by
    obtain ⟨n, mem, rfl⟩ := found
    exact ⟨descriptor n, nodes ▸ List.mem_map_of_mem mem, rfl⟩
  have unique : UniqueLinkIds image := by
    unfold UniqueLinkIds
    rw [← t.linked]
    have : (t.links.val.map TimeProof.link).map LinkDescriptor.id = List.range t.links.val.length := by
      apply List.ext_getElem (by simp)
      intro j h _
      simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, TimeProof.link]
      exact dense j (by simpa using h)
    rw [this]
    exact List.nodup_range
  have endpoints : DeclaredLinkEndpoints image := by
    intro l mem
    rw [← t.linked] at mem
    obtain ⟨r, found, rfl⟩ := List.mem_map.mp mem
    exact ⟨declared (facts r found).source, declared (facts r found).target⟩
  have table := t.channels.facts nodes ids t.linked facts
  refine ⟨unique, ?_, endpoints, table.routes ids unique, table.positive, table.declared endpoints,
    table.directed⟩
  intro l mem
  rw [← t.linked] at mem
  obtain ⟨r, found, rfl⟩ := List.mem_map.mp mem
  exact (facts r found).rate

/-- Admission from the shipped validators plus the named residual conjuncts. -/
theorem admitted {c : Containers H M A} {d : Driver A X Y} {image : SimulationImage S}
    {body : Body S} {v : View S X} {q : Queue H M}
    (binding : Binding c d image body v) (startup : Startup c image q)
    (valid : Validated d startup.events) (tables : Tables d image) (rest : Residual image) :
    StaticImageWellFormed image ∧ InitialEventsRoleCorrect image := by
  have h := headers c.marks binding.nodes startup.same valid
  have l := tables.facts binding.nodes h.nodes
  exact ⟨⟨h.nodes, binding.slots, rest.services, h.unique, h.ordered, l.unique, l.routes,
    h.targets, h.canonical, rest.oracle, rest.stores, rest.reserved, l.rates, l.endpoints,
    l.bounds, l.channels, l.directed, rest.marks⟩, h.roles⟩

/-! ## Connection to D1c's `prepare` and `production` and D1d's pinned run -/

section Connect

variable {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {image : SimulationImage S} {body : Body S} {q last : Queue H M} {x final : X} {y : Y}
    {cursor : ∀ {k : NodeKind}, RoleState S k → Nat}

/-- D1c's prepared machine and arena agreement, with the header conjuncts
    and role correctness taken from the shipped validators. -/
theorem prepare_validated (binding : Binding c d image body v) (startup : Startup c image q)
    (valid : Validated d startup.events) (tables : Tables d image) (rest : Residual image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind) :
    InitialMachine image (prepared image fallback) ∧
      Agrees image image.stateArena (prepared image fallback) :=
  let ⟨static, roles⟩ := admitted binding startup valid tables rest
  prepare static roles fallback

/-- D1c's `production` without the `StaticImageWellFormed` and
    `InitialEventsRoleCorrect` premises: they come from `Validated` and `Residual`. -/
theorem production_validated (binding : Binding c d image body v) (startup : Startup c image q)
    (valid : Validated d startup.events) (tables : Tables d image) (rest : Residual image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind)
    (arena : v.arena x = image.stateArena) (start : v.cursor x = image.initialNextOriginSeq)
    (sync : v.valid x (prepared image fallback))
    (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log frames after, InitialMachine image (prepared image fallback) ∧
      Execution c d image body v q (prepared image fallback) x y last final log frames after :=
  let ⟨static, roles⟩ := admitted binding startup valid tables rest
  production binding static roles fallback arena start sync startup memory ran

/-- D1d's pinned production run, with the same two premises derived. -/
theorem production_pinned_validated (binding : Binding c d image body v)
    (link : CursorLinked image v cursor) (startup : Startup c image q)
    (valid : Validated d startup.events) (tables : Tables d image) (rest : Residual image)
    (fallback : (n : NodeDescriptor) → RoleState S n.kind)
    (arena : v.arena x = image.stateArena) (start : v.cursor x = image.initialNextOriginSeq)
    (sync : v.valid x (prepared image fallback))
    (memory : LiveStorage c d q x y last final)
    (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log frames after, InitialMachine image (prepared image fallback) ∧
      Execution c d image (pinned body cursor) v q (prepared image fallback) x y last final
        log frames after :=
  let ⟨static, roles⟩ := admitted binding startup valid tables rest
  production_pinned binding link static roles fallback arena start sync startup memory ran

/-- D1d's `accepted_pinned` with the static and initial-role premises derived. -/
theorem accepted_validated (binding : Binding c d image body v) (startup : Startup c image q)
    (valid : Validated d startup.events) (tables : Tables d image) (rest : Residual image)
    (det : Determinate body) (laws : Laws image body)
    (oob : OutOfBandEmissionsMatch image (graph body))
    (certified : CertifiedBoundSoundness image (graph body))
    (obs : TransitionObservationsUseEventKey (graph body))
    (progress : TransitionEnabledOnReachable image (graph (pinned body cursor))) :
    AcceptedModel image (graph (pinned body cursor)) :=
  let ⟨static, roles⟩ := admitted binding startup valid tables rest
  accepted_pinned static roles det laws oob certified obs progress

end Connect

end DispatchProof
