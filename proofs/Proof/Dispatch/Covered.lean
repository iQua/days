import Proof.Dispatch.Wired

/-! # A declared channel covers the packets of a run

`validate_packets_and_derive_delays` walks each route that packets can take
(`validate::route::delays`). For each hop it notes the delay of the smallest
packet, and, if the traffic is live, that the hop needs a channel.
`validate_channels` then refuses a live hop without a channel, and a channel
slower than the noted delay.

`Noted` states this for each hop of a packet, and `covered` derives `Covered`
from it. `noted` derives `Noted` from a live walk for at most the packet's size.
For an initial packet this is the validator's own walk. For a new packet, the
transport that creates it owes the size: the validator walks the route for the
smallest packet that the flow can still send, if it can send. -/

namespace DispatchProof.Wiring

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof
open Model Completion SwitchArm Route HostArm

/-- A hop: a link and the LP behind it. -/
abbrev Crossing := event.LinkId × event.NodeId

/-- The noted delays and the hops that need a channel, read from a state of the
    walk. `write` notes a hop, and keeps or lowers every other delay. -/
structure Notebook (T : Type) where
  limit : T → Crossing → Option U64
  needed : T → Crossing → Prop

/-- `b` was reached from `a` by noting more hops. -/
def Notebook.Later {T : Type} (n : Notebook T) (a b : T) : Prop :=
  (∀ (r : Crossing) (m : U64), n.limit a r = some m → ∃ m' : U64, n.limit b r = some m' ∧ m'.val ≤ m.val) ∧
    ∀ r, n.needed a r → n.needed b r

/-- What the closure `note` does with a hop: `BTreeMap::entry` with the minimum, and for a live
    hop also a set insert. -/
structure Notebook.Notes {T : Type} (n : Notebook T)
    (put : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit) : Prop where
  put : ∀ {t t' : T} {l : event.LinkId} {u : event.NodeId} {delay : U64} {live : Bool},
    put.call_mut t (l, u, delay, live) = ok ((), t') →
    n.Later t t' ∧ (live = true → n.needed t' (l, u)) ∧ ∃ m : U64, n.limit t' (l, u) = some m ∧ m.val ≤ delay.val

theorem Notebook.Later.refl {T : Type} (n : Notebook T) (a : T) : n.Later a a :=
  ⟨fun _ m eq => ⟨m, eq, Nat.le_refl _⟩, fun _ h => h⟩

theorem Notebook.Later.trans {T : Type} {n : Notebook T} {a b c : T} (one : n.Later a b)
    (two : n.Later b c) : n.Later a c := by
  refine ⟨fun r m eq => ?_, fun r h => two.2 r (one.2 r h)⟩
  obtain ⟨m', eq', le⟩ := one.1 r m eq
  obtain ⟨m'', eq'', le'⟩ := two.1 r m' eq'
  exact ⟨m'', eq'', le'.trans le⟩

/-- The validator skips the source link of a frame already shortened
downstream. All other links still get a delay bound. -/
theorem skip_eq {skip : Option event.NodeId} {source : event.NodeId} {b : Bool}
    (read : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
      event.NodeId.Insts.CoreCmpPartialEqNodeId) skip (some source) = ok b) :
    b = false ↔ skip = some source := by
  cases skip <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] at read ⊢
  all_goals cases b <;> simp_all

/-- A live walk asks for a channel at every reported hop. A skipped
hop is still resolved, but its delay is not charged to the shorter frame. -/
theorem walk_notes {T : Type} {n : Notebook T}
    {put : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit} (notes : n.Notes put)
    {links : Slice image.LinkDescriptor} {path : Slice event.LinkId} {terminal : event.NodeId}
    {bytes : U64} {live bounded : Bool} {skip : Option event.NodeId} (left : Nat) : ∀ {a b : T} {i : Usize} {sum : U64}, path.val.length - i.val = left →
    validate.route.delays_loop put links path terminal bytes live bounded skip a i sum = ok (.Ok (), b) →
    n.Later a b ∧ ∀ step : Usize, i.val ≤ step.val → step.val < path.val.length →
      ∃ l : image.LinkDescriptor, path.val[step.val]? = some l.id ∧ links.val[l.id.val]? = some l ∧
        (skip ≠ some l.source → ∃ (u : event.NodeId) (m : U64),
          validate.route.direct_target links path step terminal = ok u ∧ (live = true → n.needed b (l.id, u)) ∧
          n.limit b (l.id, u) = some m ∧ m.val ≤ linkDelayNs (TimeProof.link l) bytes.val) := by
  induction left with
  | zero =>
    intro a b i sum gap run
    rw [validate.route.delays_loop] at run
    have stop : ¬ i < path.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    cases same run
    exact ⟨.refl n _, fun step le less => by omega⟩
  | succ left ih =>
    intro a b i sum gap run
    rw [validate.route.delays_loop] at run
    have here : i < path.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [here, ↓reduceIte] at run
    obtain ⟨id, read, run⟩ := bound run
    obtain ⟨o, look, run⟩ := bound run
    obtain ⟨l, got, run⟩ := bound run
    rw [expected got] at look
    obtain ⟨at', named⟩ := (link_at_iff look l).mp rfl
    obtain ⟨r, took, run⟩ := bound run
    cases r with
    | Err => simp at run
    | Ok delay =>
    dsimp only at run
    -- With and without the sum of the delays, the walk goes on in the same way.
    obtain ⟨sum', run⟩ : ∃ sum', (do
        let visit ← core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
          event.NodeId.Insts.CoreCmpPartialEqNodeId) skip (some l.source)
        let note1 ← if visit then do
            let ni ← validate.route.direct_target links path i terminal
            let (_, note2) ← put.call_mut a (l.id, ni, delay, live)
            ok note2
          else ok a
        let step1 ← i + 1#usize
        validate.route.delays_loop put links path terminal bytes live bounded skip note1 step1 sum') = ok (.Ok (), b) := by
      split at run
      · obtain ⟨o, _, run⟩ := bound run
        cases o with
        | none => simp at run
        | some sum' => exact ⟨sum', run⟩
      · exact ⟨sum, run⟩
    obtain ⟨visit, test, run⟩ := bound run
    obtain ⟨mid, write, run⟩ := bound run
    obtain ⟨next, add, run⟩ := bound run
    have value := next_step add
    have effects : n.Later a mid ∧ (skip ≠ some l.source →
        ∃ u, validate.route.direct_target links path i terminal = ok u ∧ (live = true → n.needed mid (l.id, u)) ∧
          ∃ m : U64, n.limit mid (l.id, u) = some m ∧ m.val ≤ delay.val) := by
      cases visit with
      | false =>
        cases same write
        exact ⟨.refl n _, fun h => absurd ((skip_eq test).mp rfl) h⟩
      | true =>
        obtain ⟨u, leads, write⟩ := bound write
        obtain ⟨⟨_, _⟩, noted, write⟩ := bound write
        cases same write
        obtain ⟨before, stats⟩ := notes.put noted
        exact ⟨before, fun _ => ⟨u, leads, stats⟩⟩
    obtain ⟨before, report⟩ := effects
    obtain ⟨after, rest⟩ := ih (by omega) run
    refine ⟨before.trans after, fun step from' less => ?_⟩
    rcases Nat.lt_or_ge i.val step.val with later | first
    · exact rest step (by omega) less
    · obtain rfl : i = step := UScalar.eq_of_val_eq (by omega)
      refine ⟨l, by rw [slice_at read, named], by rw [named]; exact at', fun visit => ?_⟩
      obtain ⟨u, leads, need, m, limit, le⟩ := report visit
      obtain ⟨m', limit', le'⟩ := after.1 _ m limit
      have exact' : delay.val = linkDelayNs (TimeProof.link l) bytes.val := by
        have spec := TimeProof.delay_ns_refines l bytes
        unfold TimeProof.Refines at spec
        split_ifs at spec
        · rw [spec] at took; cases same took
        · rw [spec] at took; cases same took
        · rw [spec] at took; cases same took
        · obtain ⟨v, eq, val⟩ := spec
          rw [eq] at took
          cases same took
          exact val
      exact ⟨u, m', leads, fun lives => after.2 _ (need lives), limit',
        (le'.trans le).trans exact'.le⟩

/-! ## The channel of a noted hop -/

section Channels

variable {C B : Type} {claim : core.ops.function.FnMut C (event.LinkId × event.NodeId) Bool}
  {least : core.ops.function.FnMut B (event.LinkId × event.NodeId) (Option (Option U64))}
  {nodes : Slice Descriptor} {links : Slice image.LinkDescriptor}
  {channels : Slice image.RemoteChannel}

/-- An accepted service channel is no slower than the bound of its hop. -/
theorem channel_bounded {c : image.RemoteChannel} {served served' : C} {delays delays' : B}
    (run : validate.channel.channel claim least nodes links c false served delays =
      ok (.Ok (), served', delays')) :
    ∃ r late, least.call_mut delays (c.link, c.target) = ok (r, late) ∧
      ∀ m, r = some (some m) → c.min_delay_ns.val ≤ m.val := by
  unfold validate.channel.channel at run
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => simp at run
  | some l =>
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => simp at run
  | some n =>
  obtain ⟨o, _, run⟩ := bound run
  split at run
  · simp at run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨⟨b, mid⟩, _, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
  obtain ⟨⟨o, late⟩, hop, run⟩ := bound run
  refine ⟨o, late, hop, fun m eq => ?_⟩
  subst eq
  simp only [uncurry] at run
  split at run
  · simp at run
  split at run
  · simp at run
  · rename_i fits
    simpa [UScalar.lt_equiv] using fits

/-- The scan bounds each service channel, and it takes each route from one. -/
theorem check_bounded {O : Type} {outOfBand : core.ops.function.Fn O Usize Bool} {o : O}
    (lanes : Nat → Bool) (reads : ∀ i b, outOfBand.call o i = ok b → b = lanes i.val)
    (once : PfcControl.Validated.SetWrite claim) {limit : Crossing → Option U64}
    (bounds : ∀ b l u r b', least.call_mut b (l, u) = ok (r, b') → ∀ m, limit (l, u) = some m →
      r = some (some m))
    {served' : C} {delays' : B} :
    ∀ (n : Nat) (i : Usize) (served : C) (delays : B), channels.val.length - i.val = n →
      validate.channel.check_loop outOfBand claim least nodes links channels o served delays i =
        ok (.Ok (), served', delays') →
      (∀ j c, i.val ≤ j → channels.val[j]? = some c → lanes j = false →
        ∀ m, limit (c.link, c.target) = some m → c.min_delay_ns.val ≤ m.val) ∧
      ∀ x, once.member served' x → once.member served x ∨
        ∃ (j : Nat) (c : image.RemoteChannel), channels.val[j]? = some c ∧ lanes j = false ∧
          (c.link, c.target) = x := by
  intro n
  induction n with
  | zero =>
    intro i served delays gap run
    rw [validate.channel.check_loop] at run
    have stop : ¬ i < channels.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    simp only [stop, ↓reduceIte] at run
    simp only [ok.injEq, Prod.mk.injEq, true_and] at run
    refine ⟨fun j c le at' => ?_, fun x held => .inl (run.1 ▸ held)⟩
    have := (List.getElem?_eq_some_iff.mp at').1; omega
  | succ n ih =>
    intro i served delays gap run
    have here : i < channels.len := by simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]; omega
    rw [validate.channel.check_loop] at run
    simp only [here, ↓reduceIte] at run
    obtain ⟨lane, reading, run⟩ := bound run
    obtain ⟨c, read, run⟩ := bound run
    obtain ⟨⟨r, mid, late⟩, step, run⟩ := bound run
    cases r with
    | Err => simp at run
    | Ok u =>
    obtain ⟨_, put⟩ := channel_passed (routes := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) step
    obtain ⟨next, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨later, from'⟩ := ih next mid late (by omega) run
    have at' := slice_at read
    obtain rfl := reads i lane reading
    refine ⟨fun j e le atj free m eq => ?_, fun x held => ?_⟩
    · rcases Nat.lt_or_ge i.val j with after | first
      · exact later j e (by omega) atj free m eq
      · obtain rfl : i.val = j := by omega
        obtain rfl : c = e := Option.some.inj (at'.symm.trans atj)
        rw [free] at step
        obtain ⟨r, _, asked, fits⟩ := channel_bounded step
        exact fits m (bounds _ _ _ _ _ asked m eq)
    · rcases from' x held with old | found
      · cases free : lanes i.val with
        | true => rw [free] at put; simp only [↓reduceIte] at put; exact .inl (put ▸ old)
        | false =>
          rw [free] at put; simp only [Bool.false_eq_true, ↓reduceIte] at put
          rcases ((once.fresh _ _ _ put).2 x).mp old with eq | older
          · exact .inr ⟨i.val, c, at', free, eq.symm⟩
          · exact .inl older
      · exact .inr found

end Channels

/-! ## Coverage -/

/-- The channel scan used the notebook: its bound of a noted hop is the noted delay,
    it began with no route taken, and afterwards `validate_channels` found a
    channel for each hop that needs one. -/
structure Used {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {image : SimulationImage S}
    {links : Slice RustTime.image.LinkDescriptor} (t : ChannelTable d image links)
    (limit : Crossing → Option U64) (needed : Crossing → Prop) : Prop where
  bounds : ∀ b l u r b', t.bound.call_mut b (l, u) = ok (r, b') → ∀ m, limit (l, u) = some m →
    r = some (some m)
  empty : ∀ x, ¬t.once.member t.served x
  served : ∀ x, needed x → t.once.member t.served' x

/-- **Each hop of the packet's route is noted**, with at most the delay of `bytes`. The
    validator notes the hops of a fixed route with `delays`, and those of sprayed
    data and replies with `route_hops` in the corresponding direction. With `cut` nothing is said of the link out of the source. -/
def Reported (net : RustTime.image.SimulationImage) (via : Choices) (limit : Crossing → Option U64)
    (needed : Crossing → Prop) (d : RustTime.image.PacketDescriptor) (cut : Prop) (bytes : Nat) : Prop :=
  ∀ f, flowOf net d.flow = some f → ∃ (path : Slice event.LinkId) (terminal : event.NodeId),
    (path.val, terminal) = trip (via d.id) f (forward d.kind) ∧
    ∀ step : Usize, step.val < path.val.length →
      ∃ l : RustTime.image.LinkDescriptor,
        path.val[step.val]? = some l.id ∧ net.links.deref.val[l.id.val]? = some l ∧
        ((cut → l.source ≠ f.source) → ∃ (u : event.NodeId) (m : U64),
          validate.route.direct_target net.links.deref path step terminal = ok u ∧ needed (l.id, u) ∧
          limit (l.id, u) = some m ∧ m.val ≤ linkDelayNs (TimeProof.link l) bytes)

/-- **The hops of a packet with its own length.** A cut copy has no report for the link out of its source, which carried the whole packet. -/
def Noted (net : RustTime.image.SimulationImage) (via : Choices) (limit : Crossing → Option U64)
    (needed : Crossing → Prop) (d : RustTime.image.PacketDescriptor) : Prop :=
  Reported net via limit needed d (kindOf d.kind = .roceTrimmed) d.size_bytes.val

theorem delay_mono (l : RustTime.image.LinkDescriptor) (rate : 0 < l.rate_bps.val) {a b : Nat}
    (le : a ≤ b) : linkDelayNs (TimeProof.link l) a ≤ linkDelayNs (TimeProof.link l) b := by
  unfold linkDelayNs serializationTimeNs
  refine Nat.add_le_add_right ?_ _
  exact (TimeProof.ceil_le _ _ _ rate).mpr
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 le)).trans
      ((TimeProof.ceil_le _ _ _ rate).mp (Nat.le_refl _)))

/-- A report for fewer bytes, and for a packet that may be cut. -/
theorem Reported.more {net : RustTime.image.SimulationImage} {via : Choices} {limit : Crossing → Option U64} {needed : Crossing → Prop}
    {d : RustTime.image.PacketDescriptor} {cut cut' : Prop} {a b : Nat} (rates : ∀ l ∈ net.links.deref.val, 0 < l.rate_bps.val)
    (told : Reported net via limit needed d cut a) (weaker : cut → cut') (le : a ≤ b) : Reported net via limit needed d cut' b := fun f found => by
  obtain ⟨path, terminal, same', facts⟩ := told f found
  refine ⟨path, terminal, same', fun step inside => ?_⟩
  obtain ⟨l, atStep, atLink, called⟩ := facts step inside
  refine ⟨l, atStep, atLink, fun visits => ?_⟩
  obtain ⟨u, m, leads, need, limit, le'⟩ := called fun c => visits (weaker c)
  exact ⟨u, m, leads, need, limit, le'.trans (delay_mono l (rates l (List.mem_of_getElem? atLink)) le)⟩

/-- A live walk of the packet's route for at most `most` bytes notes each hop. With `cut` the walk passes over the link out of the source. -/
theorem noted {net : RustTime.image.SimulationImage} {via : Choices} {T : Type} {n : Notebook T}
    {last : T} {d : RustTime.image.PacketDescriptor} {cut : Bool} {most : Nat}
    (rates : ∀ l ∈ net.links.deref.val, 0 < l.rate_bps.val)
    (walked : ∀ f, flowOf net d.flow = some f →
      ∃ (path : Slice event.LinkId) (terminal : event.NodeId) (bytes : U64) (bounded : Bool)
        (put : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit) (a b : T),
        (path.val, terminal) = trip (via d.id) f (forward d.kind) ∧ bytes.val ≤ most ∧
        n.Notes put ∧ validate.route.delays put net.links.deref path terminal bytes true bounded (if cut then some f.source else none) a = ok (.Ok (), b) ∧
        n.Later b last) :
    Reported net via (n.limit last) (n.needed last) d (cut = true) most := by
  intro f found
  obtain ⟨path, terminal, bytes, _, put, a, b, same', small, notes, run, after⟩ := walked f found
  obtain ⟨_, facts⟩ := walk_notes notes _ rfl run
  refine ⟨path, terminal, same', fun step inside => ?_⟩
  obtain ⟨l, atStep, atLink, called⟩ := facts step (by simp) inside
  refine ⟨l, atStep, atLink, fun visits => ?_⟩
  obtain ⟨u, m, leads, need, limit, le⟩ := called (by
    cases cut with
    | false => simp
    | true => simpa using fun same => visits rfl (UScalar.eq_of_val_eq same.symm))
  obtain ⟨m', limit', le'⟩ := after.1 _ m limit
  exact ⟨u, m', leads, after.2 _ (need rfl), limit',
    (le'.trans le).trans (delay_mono l (rates l (List.mem_of_getElem? atLink)) small)⟩

/-- The accepted links have positive rates. -/
theorem Tabled.rates {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {image : SimulationImage S}
    {net : RustTime.image.SimulationImage} {t : Tables d image} (tabled : Tabled d image net t) :
    ∀ l ∈ net.links.deref.val, 0 < l.rate_bps.val := by
  intro l mem
  obtain ⟨j, h, rfl⟩ := List.getElem_of_mem mem
  have run := t.ends
  rw [tabled.links] at run
  unfold validate.structure.links at run
  exact (links_loop_facts d.nodes _ _ 0#usize rfl run j h (by simp)).rate

/-- **A declared channel covers each packet whose hops are noted.** -/
theorem covered {A X Y : Type} {S : StateFamily} {d : Driver A X Y} {image : SimulationImage S}
    {net : RustTime.image.SimulationImage} {t : Tables d image} {via : Choices} {used : Nat → Prop}
    (tabled : Tabled d image net t) (unique : UniqueNodeIds image) {limit : Crossing → Option U64} {needed : Crossing → Prop}
    (ledger : Used t.channels limit needed)
    (hops : ∀ p : RustTime.image.PacketDescriptor, used p.id.val → Tells image p →
      (image.packetIdentity p.id.val).kind.deliveryLane = some .service →
      (∃ l, Crosses image net p l) → Noted net via limit needed p) :
    Covered image net via used := by
  intro p egress l u known tells path lane crosses
  have dense := link_ids_dense t.ids
  rw [tabled.links] at dense
  have placed {id : event.LinkId} {l : RustTime.image.LinkDescriptor} (found : linkOf net id = some l) :
      net.links.deref.val[id.val]? = some l := by
    obtain ⟨mem, rfl⟩ := link_known found
    obtain ⟨j, h, rfl⟩ := List.getElem_of_mem mem
    rw [dense j h]
    exact List.getElem?_eq_getElem h
  obtain ⟨here, f, found, inside, next⟩ := path_trip path
  obtain ⟨route, terminal, same', facts⟩ := hops p known tells lane ⟨l, crosses⟩ f found
  rw [← same'] at inside next
  dsimp only at inside next
  obtain ⟨step, eq⟩ : ∃ i : Usize, i.val = route.val.idxOf l.id :=
    ⟨UScalar.ofNatCore _ (lt_trans (by simpa using inside) route.len.hBounds), UScalar.ofNatCore_val_eq _⟩
  obtain ⟨e, atStep, atLink, called⟩ := facts step (by rw [eq]; exact inside)
  have idE : e.id = l.id := by
    rw [eq, List.getElem?_eq_getElem inside, List.getElem_idxOf inside] at atStep
    exact (Option.some.inj atStep).symm
  have ours := placed here
  rw [← (link_known here).2] at ours
  obtain rfl : e = l := by
    rw [idE] at atLink
    exact Option.some.inj (atLink.symm.trans ours)
  -- A flow starts at a host, and only a switch sends a cut copy.
  obtain ⟨v, m, leads, need, bounds', le⟩ := called fun cut from' => by
    obtain ⟨⟨h, mem, id, kind⟩, _⟩ := flow_ends (t.channels.notifies.ends f (tabled.flows ▸ (flow_known found).1))
    have host : HasRole image e.source.val .host :=
      ⟨descriptor h, tabled.nodes ▸ List.mem_map_of_mem mem, by rw [from', ← id]; rfl, by simp [descriptor, kind, role]⟩
    exact absurd (Facts.role_unique unique host (crosses.header cut).1) (by simp)
  -- The walk and the engine name the same LP behind the link.
  obtain rfl : v = u := by
    unfold validate.route.direct_target at leads
    obtain ⟨after', add, leads⟩ := bound leads
    have value := next_step add
    dsimp only at leads
    split at leads
    · rename_i more
      obtain ⟨id, read, leads⟩ := bound leads
      obtain ⟨o, look, leads⟩ := bound leads
      obtain ⟨g, got, leads⟩ := bound leads
      rw [expected got] at look
      have at' := slice_at read
      rw [value, eq] at at'
      rw [at'] at next
      obtain ⟨g', found', rfl⟩ := Option.map_eq_some_iff.mp next
      have := ((link_at_iff look g).mp rfl).1
      obtain rfl : g = g' := Option.some.inj (this.symm.trans (placed found'))
      exact (same leads).symm
    · rename_i stop
      have none' : route.val[route.val.idxOf e.id + 1]? = none := by
        rw [List.getElem?_eq_none]
        have : ¬ after'.val < route.val.length := by simpa [UScalar.lt_equiv] using stop
        omega
      rw [none'] at next
      exact (same leads).symm.trans (Option.some.inj next)
  have ran := t.channels.ran
  obtain ⟨bounded, taken⟩ := check_bounded
    (fun i => decide (laneOf t.channels.control t.channels.notify i ≠ .service)) t.channels.lanes
    t.channels.once ledger.bounds _ 0#usize _ _ rfl ran
  obtain ⟨passed, _⟩ := check_passed (routes := fun _ _ => True)
    (fun i => decide (laneOf t.channels.control t.channels.notify i ≠ .service)) t.channels.lanes
    t.channels.once (fun _ _ _ _ _ _ => trivial) _ 0#usize _ _ rfl ran
  obtain ⟨i, c, atC, free, pair⟩ :=
    (taken _ (ledger.served _ need)).resolve_left (ledger.empty _)
  have service : laneOf t.channels.control t.channels.notify i = .service := by simpa using free
  obtain ⟨linkC, targetC⟩ := Prod.mk.inj pair
  obtain ⟨g, atG, _, source⟩ := (passed i c (by simp) atC).1.link
  rw [tabled.links, linkC] at atG
  obtain rfl : g = e := Option.some.inj (atG.symm.trans ours)
  refine ⟨channelAt t.channels.control t.channels.notify i c, ?_, service, congrArg UScalar.val linkC,
    congrArg UScalar.val (source free), congrArg UScalar.val targetC, ?_⟩
  · rw [← t.channels.decoded]
    refine List.mem_of_getElem? (i := i) ?_
    rw [List.getElem?_mapIdx, atC]; rfl
  · have fits := bounded i c (by simp) atC free m (by rw [pair]; exact bounds')
    exact fits.trans le

end DispatchProof.Wiring
