import Proof.Dispatch.StartLanes
import Proof.Dispatch.SwitchFirm
import Proof.Dispatch.Wired

/-! # The link control of the switch ports at the start of a run

`Linking` is what the validator checks of the link control of each switch port, and
`Starts.ported` proves `Ported` from it for each switch row of the image. That each monitor
has its declared channel comes from the lane checks that the validator ran for the control
lanes (`ChannelTable.controls`). That only a FIFO queue with PFC has a class order comes
from `restore_queue`. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec

section Lanes

variable {S : StateFamily} {image : SimulationImage S} {links : Slice RustTime.image.LinkDescriptor}
  {channels : Slice RustTime.image.RemoteChannel} {control : List (Nat × Nat)}

/-- The set of claimed channels keeps the credit monitors apart. -/
theorem Granted.lanes {L P Q D C : Type} {reads : PfcControl.Validated.LinkRead L}
    {sites : PfcControl.Validated.SiteRead P} {ports : CreditProof.GrantRead Q}
    {controllers : PfcControl.Validated.Insert D (event.LinkId × event.NodeId)}
    {lanes : PfcControl.Validated.Insert C Usize} {l : L} {s : P} {u : Q}
    {before after : D} {unused used : C}
    {monitors : List (event.NodeId × RustTime.image.CreditIngressState)}
    (hw : CreditProof.Hardware reads sites ports l s u) (claims : PfcControl.Validated.SetWrite lanes)
    (run : Granted reads sites ports controllers lanes l s u channels before unused monitors after used) :
    monitors.Pairwise (fun a b => a.2.control_channel_index ≠ b.2.control_channel_index) ∧
      ∀ m ∈ monitors, ¬claims.member unused (UScalar.cast .Usize m.2.control_channel_index) := by
  induction run with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨_, _, _, put, _⟩ := CreditProof.lane_accepted hw first
    obtain ⟨new, index⟩ := claims.fresh _ _ _ put
    refine ⟨List.pairwise_cons.mpr ⟨fun x mem same => ?_, ih.1⟩, fun x mem => ?_⟩
    · exact ih.2 x mem ((index _).mpr (.inl (congrArg (UScalar.cast .Usize) same.symm)))
    · rcases List.mem_cons.mp mem with rfl | later
      · exact new
      · exact fun held => ih.2 x later ((index _).mpr (.inr held))

/-- **No two monitors claimed one channel.** -/
theorem Control.apart (ran : Control image links channels control) :
    ran.owners.Pairwise fun a b => a.2.1 ≠ b.2.1 := by
  cases ran with
  | pause hw table placed owners claims switches run =>
    rw [Control.owners, List.pairwise_map]
    exact (PfcControl.Validated.unique_lanes hw owners claims run).1.imp fun apart same =>
      apart.2 (UScalar.eq_of_val_eq same)
  | credit hw table placed owners claims switches run =>
    rw [Control.owners, List.pairwise_map]
    exact (run.lanes hw claims).1.imp fun apart same => apart (UScalar.eq_of_val_eq same)

/-- The lane of a channel that a monitor claimed names the link that the monitor controls. -/
theorem lane_claimed {control : List (Nat × Nat)} {notify : List Nat} (apart : control.Pairwise fun a b => a.1 ≠ b.1)
    {i k : Nat} (mem : (i, k) ∈ control) : laneOf control notify i = .pfc k := by
  have : control.find? (·.1 == i) = some (i, k) := by
    induction control with
    | nil => cases mem
    | cons m rest ih =>
      obtain ⟨first, others⟩ := List.pairwise_cons.mp apart
      rcases List.mem_cons.mp mem with rfl | later
      · simp
      · rw [List.find?_cons_of_neg (by simpa using first _ later)]
        exact ih others later
  simp [laneOf, this]

end Lanes

namespace Start

open Model SwitchArm SwitchReady SwitchArrive Completion

variable {im : Image} {via : Wiring.Choices} {bits : SentBits} {mode : scalar.ObservationMode} {x : State}
  {net : SimulationImage (family (Role HostArm.Kept))} {A Y : Type} {d : Driver A State Y}

/-- The monitors of a port: the channel that returns frames, and the controlled link. -/
def watches (control : Option image.SwitchLinkControl) : List (U32 × event.LinkId) :=
  (pfcOf control).toList.flatMap (fun p => p.ingresses.val.map fun m => (m.control_channel_index, m.controlled_link)) ++
    (creditOf control).toList.flatMap fun c => c.ingresses.val.map fun m => (m.control_channel_index, m.controlled_link)

/-- **What the validator checks of the policy and the monitors of a switch port.** `watched` ties the monitors to
    the lanes of the driver's table: `pauses_watched` and `grants_watched` prove it for the table that
    `monitors::pause` or `monitors::grants` fills. -/
structure Watching (im : Image) (claimed : List (Nat × Nat × Nat)) : Prop where
  policy : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, QueueRole.Admitted q.drop_mark
  watched : ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ s, im.switch_states.val[n.state_slot.val]? = some s →
    ∀ q ∈ s.queues.val, ∀ m ∈ watches q.pfc, (n.id.val, m.1.val, m.2.val) ∈ claimed

/-- **What a run needs of the link control of a switch port.** `plain` and `homed` are proved from returns of
    `image_has_hpcc` and `ports::check` (`Screened.linking`). A run without HPCC has no port with telemetry. -/
structure Linking (HPCC : Bool) (im : Image) (claimed : List (Nat × Nat × Nat)) : Prop extends Watching im claimed where
  plain : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Telemetric HPCC q.pfc
  homed : ∀ n ∈ im.nodes.val, n.kind = .Switch → ∀ s, im.switch_states.val[n.state_slot.val]? = some s →
    ∀ q ∈ s.queues.val, ∃ egress l, q.egress_link = some egress ∧ HostArm.linkOf im egress = some l ∧ l.source = n.id

/-- **What the validator checks of the options of the switch ports**: trimming, the mark at departure and SACK.
    `TRIM` is the flag that the driver takes from the image (`scalar::port_options`). -/
structure Choosing (TRIM : Bool) (im : Image) : Prop where
  /-- Without the flag no port trims, none marks at departure and none has SACK. -/
  plain : TRIM = false → ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, atDeparture q.drop_mark = none ∧ trimOf q.pfc = none ∧
    (tuningOf q).sacks = false
  /-- All ports trim to one size, or none trims (`validate::trim::alike`). -/
  alike : ∃ size : Option U64, ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, (trimOf q.pfc).map (·.config.size_bytes) = size
  /-- The size is positive (`validate::trim::allow`). -/
  positive : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, ∀ p, trimOf q.pfc = some p → 0 < p.config.size_bytes.val
  /-- A port that trims has no WFQ (`validate::trim::allow`). -/
  fifo : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, trimOf q.pfc ≠ none → ∀ w, q.scheduler ≠ .WeightedFairQueue w
  /-- With the flag no port has credits. -/
  uncredited : TRIM = true → ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, creditOf q.pfc = none
  /-- No port with SACK mixes trimming with PFC or telemetry (`validate::sack`). -/
  mix : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Compatible q.pfc

/-- The engine finds a link that stands at its id. -/
theorem link_found {id : event.LinkId} {l : image.LinkDescriptor} (at' : im.links.val[id.val]? = some l) (named : l.id = id) :
    HostArm.linkOf im id = some l := by
  obtain ⟨low, eq⟩ := List.getElem?_eq_some_iff.mp at'
  have run : scalar.indexed_lookup
      scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool
      (alloc.vec.Vec.deref im.links) id id = ok (some l) := by
    have whole : (alloc.vec.Vec.deref im.links).val = im.links.val := slice_val _
    have back : (UScalar.cast .Usize id).val = id.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := (Slice.len (alloc.vec.Vec.deref im.links)).hBounds
      simp only [UScalarTy.Usize_numBits_eq, Slice.len_val, Slice.length, whole] at this ⊢
      omega
    have inside : UScalar.cast .Usize id < Slice.len (alloc.vec.Vec.deref im.links) := by
      simp only [UScalar.lt_equiv, back, Slice.len_val, Slice.length, whole]; exact low
    have read : Slice.index_usize (alloc.vec.Vec.deref im.links) (UScalar.cast .Usize id) = ok l := by
      unfold Slice.index_usize
      have : (alloc.vec.Vec.deref im.links)[UScalar.cast .Usize id]? = some l := by
        change (alloc.vec.Vec.deref im.links).val[(UScalar.cast .Usize id).val]? = some l
        rw [back, whole]; exact at'
      simp only [this]
    unfold scalar.indexed_lookup
    simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, lift, bind_ok, ↓reduceIte,
      inside, read, scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool,
      scalar.TransitionState.link.closure.Insts.CoreOpsFunctionFnTupleShared2LinkDescriptorBool.call,
      event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, named, decide_true]
  simp only [HostArm.linkOf, run, Result.match.ok]

/-- `restore_queue` asks for a class order only at a FIFO queue with PFC. The queue may carry telemetry too. -/
theorem restore_fifo {packets : Store} {node : event.NodeId} {q : image.SwitchQueueState} {m : U64}
    (run : scalar.restore_queue packets node q = ok (.Ok (m, true))) :
    q.scheduler = .Fifo ∧ ∃ p, pfcOf q.pfc = some p := by
  have kept {T : Type} {inst : core.ops.function.Fn T event.PayloadId (Option U64)} {size : T}
      {left right : Slice event.PayloadId} {build : Bool} : ∀ (n : Nat) {bytes : U64} {i : Usize} {out : U64 × Bool},
      (left.val ++ right.val).length - i.val = n →
      scalar.pfc.order.restore_loop inst node left right size build bytes i = ok (.Ok out) → out.2 = build := by
    intro n
    induction n with
    | zero =>
      intro bytes i out left' run
      rw [scalar.pfc.order.restore_loop.eq_def] at run
      dsimp only at run
      obtain ⟨k, add, run⟩ := bound run
      have total : k.val = (left.val ++ right.val).length := by
        have := UScalar.add_equiv left.len right.len
        rw [add] at this; simpa using this.2.1
      split at run
      · rename_i more
        have := (UScalar.lt_equiv _ _).mp more; omega
      · cases same run; rfl
    | succ n ih =>
      intro bytes i out left' run
      rw [scalar.pfc.order.restore_loop.eq_def] at run
      dsimp only at run
      obtain ⟨k, add, run⟩ := bound run
      split at run
      swap
      · cases same run; rfl
      obtain ⟨id, _, run⟩ := bound run
      obtain ⟨o, _, run⟩ := bound run
      obtain ⟨r, _, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok v =>
      obtain ⟨cf, again, run⟩ := bound run
      cases same again
      dsimp only at run
      obtain ⟨o, _, run⟩ := bound run
      obtain ⟨r, _, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok v =>
      obtain ⟨cf, again, run⟩ := bound run
      cases same again
      dsimp only at run
      obtain ⟨next, step, run⟩ := bound run
      have eq : next.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize
        rw [step] at this; simpa using this.2.1
      exact ih (by omega) run
  unfold scalar.restore_queue at run
  obtain ⟨sets, which, run⟩ := bound run
  obtain ⟨fifo, kind, run⟩ := bound run
  obtain ⟨⟨left, right⟩, _, run⟩ := bound run
  unfold scalar.pfc.order.restore at run
  obtain ⟨build, asked, run⟩ := bound run
  obtain rfl : true = build := kept _ rfl run
  cases sets with
  | none => cases same asked
  | some sets =>
    cases fifo with
    | false => cases same asked
    | true =>
      constructor
      · cases s : q.scheduler <;> rw [s] at kind <;> first | exact absurd (same kind) (by simp) | rfl
      · cases c : q.pfc with
        | none => rw [c] at which; cases same which
        | some control =>
          rw [c] at which
          cases control with
          | Pfc p => exact ⟨p, rfl⟩
          | PfcInt both => exact ⟨both.pfc, rfl⟩
          | Sack port =>
            dsimp only at which
            cases paused : port.pfc with
            | none => rw [paused] at which; cases same which
            | some p => exact ⟨p, paused⟩
          | _ => cases same which

/-- **Only a FIFO queue with PFC has a class order at the start.** -/
theorem Starts.fifo (start : Starts im mode x) {i : Nat} {s : image.SwitchState} {q : image.SwitchQueueState} {o : Order}
    (found : im.switch_states.val[i]? = some s) (lone : s.queues.val = [q])
    (has : orderAt x.switch_pfc_orders i = some o) : q.scheduler = .Fifo ∧ ∃ p, pfcOf q.pfc = some p := by
  obtain ⟨s', q', _, _, _, _, own', port, paused, _⟩ := start.ordered has
  obtain ⟨sizes, copies⟩ := List.forall₂_iff_get.mp start.switches
  obtain ⟨low, eq⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨low', eq'⟩ := List.getElem?_eq_some_iff.mp own'
  have copy := (copies i low low').2
  simp only [List.get_eq_getElem, eq, eq', lone] at copy
  generalize s'.queues.val = qs at copy port
  cases copy with
  | cons first rest =>
    simp at port; subst port
    obtain ⟨fifo, p, is⟩ := restore_fifo paused
    rw [first.1] at fifo is
    refine ⟨fifo, p, ?_⟩
    rw [← is]
    rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

/-- **Each monitor has its declared channel.** -/
theorem Linking.reaches {HPCC : Bool} {t : ChannelTable d net im.links.deref} (linking : Linking HPCC im t.controls.owners)
    (facts : Facts net im.links.deref.val t.channels.val t.control t.notify)
    (ends : ∀ l ∈ im.links.deref.val, (∃ n ∈ net.nodes, n.id = l.source.val) ∧ ∃ n ∈ net.nodes, n.id = l.target.val)
    (channels : t.channels = im.channels.deref) {n : image.NodeDescriptor} (own : n ∈ im.nodes.val) (kind : n.kind = .Switch)
    {s : image.SwitchState} (found : im.switch_states.val[n.state_slot.val]? = some s) {q : image.SwitchQueueState}
    (mem : q ∈ s.queues.val) {m : U32 × event.LinkId} (watch : m ∈ watches q.pfc) :
    Reaches net im n.id.val m.1 m.2 := by
  have claimed := linking.watched n own kind s found q mem m watch
  obtain ⟨listed, _, returns⟩ := t.controls.monitors ends
  obtain ⟨c, back, forward, at', behind, ahead, id, source, target, _⟩ := returns _ claimed
  dsimp only at at' ahead id source
  obtain ⟨arrival, _, peer, declared, same'⟩ := facts.every _ _ at'
  rw [slice_val] at ahead
  refine ⟨c, forward, by rw [channels, slice_val] at at'; exact at', ?link, target.symm, source, ?_,
    ⟨peer, declared, same'.symm⟩, arrival, ?_⟩
  case link => exact link_found ahead (UScalar.eq_of_val_eq id)
  · rw [target]
    exact t.controls.away _ claimed forward (by simpa [slice_val] using ahead)
  · rw [← facts.decoded, List.mem_mapIdx]
    obtain ⟨low, eq⟩ := List.getElem?_eq_some_iff.mp at'
    refine ⟨m.1.val, low, ?_⟩
    have control : t.control.Pairwise fun a b => a.1 ≠ b.1 := by
      rw [← listed, List.pairwise_map]; exact t.controls.apart
    rw [eq, channelAt, lane_claimed control (listed ▸ List.mem_map_of_mem (f := Prod.snd) claimed)]

/-- **Each switch port of the image satisfies `Ported`**, with HPCC on or off. -/
theorem Starts.ported {HPCC TRIM : Bool} (start : Starts im mode x) {t : ChannelTable d net im.links.deref}
    (linking : Linking HPCC im t.controls.owners) (choosing : Choosing TRIM im) (facts : Facts net im.links.deref.val t.channels.val t.control t.notify)
    (ends : ∀ l ∈ im.links.deref.val, (∃ n ∈ net.nodes, n.id = l.source.val) ∧ ∃ n ∈ net.nodes, n.id = l.target.val)
    (channels : t.channels = im.channels.deref)
    (one : OneQueue im) (placed : ∀ i < im.switch_states.val.length, ∃ n ∈ im.nodes.val, n.kind = .Switch ∧ n.state_slot.val = i) :
    ∀ r ∈ imageRows bits im (caches x) .switch, Ported HPCC TRIM net im r.rest := by
  intro r mem
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨s, found, rfl⟩ := DispatchProof.Start.indexed (f := row bits (caches x).bytes (caches x).orders im) at'
  obtain ⟨q, lone⟩ := List.length_eq_one_iff.mp (one s (List.mem_of_getElem? found))
  have inS := List.mem_of_getElem? found
  have inQ : q ∈ s.queues.val := by rw [lone]; exact List.mem_singleton_self q
  obtain ⟨n, own, kind, rfl⟩ := placed i (List.getElem?_eq_some_iff.mp found).1
  have reach := fun {m} => linking.reaches facts ends channels own kind found inQ (m := m)
  obtain ⟨egress, l, out, linked, home⟩ := linking.homed n own kind s found q inQ
  have told : Telemetric HPCC (erase q).pfc := telemetric_unrecorded.mpr (linking.plain s inS q inQ)
  have order : (row bits (caches x).bytes (caches x).orders im n.state_slot.val s).rest.order =
      orderAt x.switch_pfc_orders n.state_slot.val := rfl
  have fifo : (orderAt x.switch_pfc_orders n.state_slot.val).isSome = true → q.scheduler = .Fifo ∧ ∃ p, pfcOf q.pfc = some p :=
    fun is => start.fifo found lone (Option.some_get is).symm
  have queues : ∀ q', (row bits (caches x).bytes (caches x).orders im n.state_slot.val s).rest.queues = [q'] → q' = erase q := by
    intro q' one'
    simp only [row, lone, List.map_cons, List.map_nil, List.cons.injEq, and_true] at one'
    exact one'.symm
  refine ⟨?_, ?_, ?_⟩
  · have mine := fun p => (pfcOf_unrecorded q.pfc).trans (b := pfcOf q.pfc) (c := p)
    have lent := fun c => (creditOf_unrecorded q.pfc).trans (b := creditOf q.pfc) (c := c)
    cases credits : creditOf q.pfc with
    | some credit =>
      have off : TRIM = false := by
        cases TRIM with
        | false => rfl
        | true => exact absurd (credits.symm.trans (choosing.uncredited rfl s inS q inQ)) nofun
      refine .inr ⟨off, fun q' one' => ⟨credit, by rw [queues q' one']; exact lent _ credits, by rw [queues q' one']; exact told, by
      intro egress' l' out' linked' m mem'
      rw [queues q' one'] at out'
      cases out.symm.trans out'
      cases linked.symm.trans linked'
      rw [home]
      exact reach (m := (m.control_channel_index, m.controlled_link)) (by
        simp only [watches, credits, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.mem_append_right _ (List.mem_map_of_mem mem'))⟩⟩
    | none =>
      cases paused : pfcOf q.pfc with
      | none =>
        refine .inl (.inl fun q' one' => ?_)
        rw [queues q' one', order]
        refine ⟨mine _ paused, lent _ credits, ?_⟩
        cases has : orderAt x.switch_pfc_orders n.state_slot.val with
        | none => rfl
        | some o =>
          obtain ⟨_, p, is⟩ := fifo (by rw [has]; rfl)
          rw [is] at paused; cases paused
      | some p =>
        have watched : Monitored net im (row bits (caches x).bytes (caches x).orders im n.state_slot.val s).rest := by
          intro q' p' egress' l' one' which out' linked' m mem'
          rw [queues q' one'] at which out'
          obtain rfl : p = p' := Option.some.inj ((mine _ paused).symm.trans which)
          cases out.symm.trans out'
          cases linked.symm.trans linked'
          rw [home]
          exact reach (m := (m.control_channel_index, m.controlled_link)) (by
            simp only [watches, paused, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact List.mem_append_left _ (List.mem_map_of_mem mem'))
        cases head : servesHead q with
        | true =>
          refine .inl (.inr (.inl ⟨fun q' one' => ?_, watched⟩))
          rw [queues q' one']
          exact ⟨⟨⟨p, mine _ paused⟩, told⟩, head⟩
        | false =>
          refine .inl (.inr (.inr ⟨fun q' one' => ?_, ?_, watched⟩))
          · rw [queues q' one']
            exact ⟨⟨⟨p, mine _ paused⟩, told⟩, head⟩
          · rw [order]
            cases has : orderAt x.switch_pfc_orders n.state_slot.val with
            | none => rfl
            | some o => exact absurd (fifo (by rw [has]; rfl)).1 (fifo_heads head)
  · intro q' one'
    rw [queues q' one', order]
    exact ⟨linking.policy s inS q inQ, told, fun _ is => (fifo is).1⟩
  · intro q' one'
    rw [queues q' one']
    refine fun trims => choosing.fifo s inS q inQ fun none' => trims ?_
    have := congrArg Tuning.trims (tuningOf_erase q)
    simpa [tuningOf, none'] using this

end Start

end DispatchProof
