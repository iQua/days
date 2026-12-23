import Proof.Dispatch.LinkTable

/-! # The accepted channel table: proofs

`Facts` states what each accepted check says about one channel, and the four
image conditions follow from it. `ChannelTable.facts` derives `Facts` from the
successful returns: the scan of `validate::channel::check`, the lane search of
`validate::channel::notify_lanes` and the monitors' `lane` checks. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof

variable {A X Y : Type} {S : StateFamily}

/-! ## The image conditions from per-channel facts -/

private theorem filter_single {α : Type} {p : α → Bool} : ∀ {l : List α} {i : Nat} {x : α},
    l[i]? = some x → p x = true → (∀ j y, l[j]? = some y → p y = true → j = i) → l.filter p = [x]
  | [], _, _, found, _, _ => by simp at found
  | y :: ys, 0, x, found, holds, lone => by
    obtain rfl : y = x := by simpa using found
    rw [List.filter_cons_of_pos holds, List.filter_eq_nil_iff.mpr]
    intro z mem hz
    obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem mem
    have := lone (j + 1) _ (by simp) hz
    omega
  | y :: ys, i + 1, x, found, holds, lone => by
    have skip : p y ≠ true := fun hy => by have := lone 0 y (by simp) hy; omega
    rw [List.filter_cons_of_neg skip]
    exact filter_single (by simpa using found) holds fun j z at' hz => by
      have := lone (j + 1) z (by simpa using at') hz; omega

/-- Channel `j` joins the pair directly: it has the ends of its link. -/
def Joins (links : List image.LinkDescriptor) (channels : List image.RemoteChannel)
    (p : event.NodeId × event.NodeId) (j : Nat) : Prop :=
  ∃ c l, channels[j]? = some c ∧ links[c.link.val]? = some l ∧ l.id = c.link ∧
    c.source = l.source ∧ c.target = l.target ∧ (c.source, c.target) = p

/-- What a monitor's accepted lane check says about channel `m.1`, which returns
    frames for the controlled link `m.2` to its source. -/
def Returns (image : SimulationImage S) (links : List RustTime.image.LinkDescriptor)
    (channels : List RustTime.image.RemoteChannel) (owner : Nat) (m : Nat × Nat) : Prop :=
  ∃ c back forward, channels[m.1]? = some c ∧ links[c.link.val]? = some back ∧
    links[m.2]? = some forward ∧ forward.id.val = m.2 ∧ c.source.val = owner ∧
    c.target = forward.source ∧ HasRole image owner .switch ∧
    SamePhysicalLocation image back.source.val owner ∧
    SamePhysicalLocation image back.target.val c.target.val ∧
    SamePhysicalLocation image forward.target.val owner ∧
    c.min_delay_ns.val = linkDelayNs (TimeProof.link back) 64

/-- The per-channel facts of an accepted table. -/
structure Facts (image : SimulationImage S) (links : List RustTime.image.LinkDescriptor)
    (channels : List RustTime.image.RemoteChannel) (control : List (Nat × Nat))
    (notify : List Nat) : Prop where
  linked : links.map TimeProof.link = image.links
  decoded : channels.mapIdx (channelAt control notify) = image.channels
  /-- Every channel names its link and a declared target, and emits an arrival. -/
  every : ∀ i c, channels[i]? = some c → c.event_kind = .RemoteArrival ∧
    (∃ l, links[c.link.val]? = some l ∧ l.id = c.link ∧
      (laneOf control notify i = .service → c.source = l.source)) ∧
    ∃ n ∈ image.nodes, n.id = c.target.val
  /-- A service channel has a latency, and a link into a host leads to that host. -/
  service : ∀ i c l, channels[i]? = some c → laneOf control notify i = .service →
    links[c.link.val]? = some l → 0 < c.min_delay_ns.val ∧
      (HasRole image l.target.val .host → l.target = c.target)
  unique : ∀ i j c e, i < j → channels[i]? = some c → channels[j]? = some e →
    laneOf control notify i = .service → laneOf control notify j = .service →
    (c.link, c.target) ≠ (e.link, e.target)
  /-- Every claimed channel, with the switch that claimed it. -/
  claimed : ∃ owners : List (Nat × Nat × Nat), owners.map Prod.snd = control ∧
    owners.Pairwise (fun a b => a.1 ≠ b.1 ∨ a.2.2 ≠ b.2.2) ∧
    ∀ o ∈ owners, Returns image links channels o.1 o.2
  /-- Every notify flow joins two hosts, whose only direct channel is its lane. -/
  notifies : (image.notifyFlows.map NotifyFlow.flow).Nodup ∧
    ∀ f ∈ image.notifyFlows, HasRole image f.source .host ∧ HasRole image f.target .host ∧
      f.source ≠ f.target ∧ ∃ p : event.NodeId × event.NodeId, p.1.val = f.source ∧
        p.2.val = f.target ∧ ∃ i ∈ notify, Joins links channels p i ∧
          ∀ j, Joins links channels p j → j = i
  /-- Every notify lane is the only direct channel of some flow's pair. -/
  lanes : ∀ i ∈ notify, ∃ f ∈ image.notifyFlows, ∃ p : event.NodeId × event.NodeId,
    p.1.val = f.source ∧ p.2.val = f.target ∧ Joins links channels p i ∧
      (∀ j, Joins links channels p j → j = i) ∧
      ∀ c, channels[i]? = some c → 0 < c.min_delay_ns.val

namespace Facts

variable {image : SimulationImage S} {links : List RustTime.image.LinkDescriptor}
  {channels : List RustTime.image.RemoteChannel} {control : List (Nat × Nat)} {notify : List Nat}

theorem role_unique (ids : UniqueNodeIds image) {id : Nat} {a b : NodeKind}
    (x : HasRole image id a) (y : HasRole image id b) : a = b := by
  obtain ⟨n, hn, rfl, rfl⟩ := x
  obtain ⟨m, hm, same, rfl⟩ := y
  rw [List.inj_on_of_nodup_map ids hn hm same.symm]

/-- The channels of the image, by position. -/
theorem member (h : Facts image links channels control notify) {ch : DaysExecutor.RemoteChannel}
    (mem : ch ∈ image.channels) :
    ∃ i c, channels[i]? = some c ∧ ch = channelAt control notify i c := by
  rw [← h.decoded, List.mem_mapIdx] at mem
  obtain ⟨i, inside, rfl⟩ := mem
  exact ⟨i, _, List.getElem?_eq_getElem inside, rfl⟩

/-- A lane is what claimed the channel. -/
theorem named (control : List (Nat × Nat)) (notify : List Nat) (i : Nat) : match laneOf control notify i with
    | .pfc k => (i, k) ∈ control
    | .stageNotify => i ∈ notify
    | .service => i ∉ notify := by
  unfold laneOf
  cases found : control.find? (·.1 == i) with
  | some m =>
    have := List.find?_some found
    have at' : m.1 = i := by simpa using this
    subst at'
    exact List.mem_of_find?_eq_some found
  | none => by_cases mem : i ∈ notify <;> simp [mem]

theorem owner (h : Facts image links channels control notify) {i k : Nat}
    (lane : laneOf control notify i = .pfc k) :
    ∃ owner, Returns image links channels owner (i, k) := by
  have mem := named control notify i
  rw [lane] at mem
  obtain ⟨owners, rfl, _, all⟩ := h.claimed
  obtain ⟨o, ho, eq⟩ := List.mem_map.mp mem
  exact ⟨o.1, eq ▸ all o ho⟩

/-- A notify lane has no monitor: a host sends on it, and a switch claims. -/
theorem notified (h : Facts image links channels control notify) (ids : UniqueNodeIds image)
    {i : Nat} (mem : i ∈ notify) : laneOf control notify i = .stageNotify := by
  cases lane : laneOf control notify i with
  | stageNotify => rfl
  | service => have := named control notify i; simp [lane, mem] at this
  | pfc k =>
    obtain ⟨owner, c, _, _, at', _, _, _, source, _, switch, _⟩ := h.owner lane
    obtain ⟨f, hf, p, from', _, ⟨e, _, at'', _, _, _, _, ends⟩, _⟩ := h.lanes i mem
    have : e = c := Option.some.inj (at''.symm.trans at')
    subst this
    have host := (h.notifies.2 f hf).1
    rw [← from', ← ends] at host
    have := role_unique ids (source ▸ switch) host
    simp at this

theorem lane_flow {i : Nat}
    (lane : laneOf control notify i = .stageNotify) : i ∈ notify := by
  have := named control notify i
  rwa [lane] at this

theorem positive (h : Facts image links channels control notify) : PositiveChannelBounds image := by
  intro ch mem
  obtain ⟨i, c, at', rfl⟩ := h.member mem
  change 0 < c.min_delay_ns.val
  cases lane : laneOf control notify i with
  | service =>
    obtain ⟨_, ⟨l, found, _⟩, _⟩ := h.every i c at'
    exact (h.service i c l at' lane found).1
  | stageNotify =>
    obtain ⟨_, _, _, _, _, _, _, least⟩ := h.lanes i (lane_flow lane)
    exact least c at'
  | pfc k =>
    obtain ⟨_, e, back, _, at'', _, _, _, _, _, _, _, _, _, delay⟩ := h.owner lane
    have : e = c := Option.some.inj (at''.symm.trans at')
    subst this
    rw [delay]
    have whole := Nat.div_add_mod (8 * 64 * 1000000000) (TimeProof.link back).rateBps
    unfold linkDelayNs serializationTimeNs ceilDiv
    generalize 8 * 64 * 1000000000 / (TimeProof.link back).rateBps = q at whole ⊢
    split
    · rename_i even
      rcases Nat.eq_zero_or_pos q with none' | some'
      · rw [none', even] at whole; omega
      · omega
    · omega

theorem declared (h : Facts image links channels control notify)
    (ends : DeclaredLinkEndpoints image) : DeclaredChannelEndpoints image := by
  intro ch mem
  obtain ⟨i, c, at', rfl⟩ := h.member mem
  obtain ⟨_, ⟨l, found, _, source⟩, target⟩ := h.every i c at'
  refine ⟨?_, target⟩
  change ∃ n ∈ image.nodes, n.id = c.source.val
  have here : TimeProof.link l ∈ image.links :=
    h.linked ▸ List.mem_map_of_mem (List.mem_of_getElem? found)
  cases lane : laneOf control notify i with
  | service => rw [source lane]; exact (ends _ here).1
  | stageNotify =>
    obtain ⟨f, hf, p, from', _, ⟨e, _, at'', _, _, _, _, pair⟩, _⟩ := h.lanes i (lane_flow lane)
    have : e = c := Option.some.inj (at''.symm.trans at')
    subst this
    obtain ⟨n, hn, id, _⟩ := (h.notifies.2 f hf).1
    exact ⟨n, hn, by rw [id, ← from', ← pair]⟩
  | pfc k =>
    obtain ⟨_, e, _, _, at'', _, _, _, owner, _, ⟨n, hn, id, _⟩, _⟩ := h.owner lane
    have : e = c := Option.some.inj (at''.symm.trans at')
    subst this
    exact ⟨n, hn, id.trans owner.symm⟩

theorem directed (h : Facts image links channels control notify) :
    ChannelsReferenceDirectedLinks image := by
  intro ch mem
  obtain ⟨i, c, at', rfl⟩ := h.member mem
  obtain ⟨kind, ⟨l, found, id, source⟩, _⟩ := h.every i c at'
  have here {l : RustTime.image.LinkDescriptor} {k : Nat} (found : links[k]? = some l) :
      TimeProof.link l ∈ image.links := h.linked ▸ List.mem_map_of_mem (List.mem_of_getElem? found)
  refine ⟨TimeProof.link l, here found, congrArg UScalar.val id, ?_, by
    simp [channelAt, TimeProof.serviceChannel, kind]⟩
  unfold ChannelLinkValid
  change match laneOf control notify i with
    | .service => _ | .pfc k => _ | .stageNotify => _
  cases lane : laneOf control notify i with
  | service => exact congrArg UScalar.val (source lane).symm
  | pfc k =>
    obtain ⟨_, e, back, forward, at'', behind, ahead, number, owner, target, switch, starts, lands,
      watched, delay⟩ := h.owner lane
    have : e = c := Option.some.inj (at''.symm.trans at')
    subst this
    obtain rfl : back = l := Option.some.inj (behind.symm.trans found)
    subst owner
    exact ⟨switch, starts, lands, delay, TimeProof.link forward, here ahead, number,
      congrArg UScalar.val target.symm, watched⟩
  | stageNotify =>
    obtain ⟨f, hf, p, from', to', ⟨e, d, at'', across, _, begins, reaches, pair⟩, lone, least⟩ :=
      h.lanes i (lane_flow lane)
    have : e = c := Option.some.inj (at''.symm.trans at')
    subst this
    obtain rfl : d = l := Option.some.inj (across.symm.trans found)
    obtain ⟨hosts, hostt, apart, _⟩ := h.notifies.2 f hf
    have source' : f.source = e.source.val := by rw [← from', ← pair]
    have target' : f.target = e.target.val := by rw [← to', ← pair]
    rw [source'] at hosts apart
    rw [target'] at hostt apart
    refine ⟨congrArg UScalar.val begins.symm, congrArg UScalar.val reaches.symm, apart, hosts, hostt,
      least e at', ⟨f, hf, source', target'⟩, ?_⟩
    intro other mem service' same
    obtain ⟨j, g, atj, rfl⟩ := h.member mem
    have service' : laneOf control notify j = .service := service'
    have same : g.link = e.link := UScalar.eq_of_val_eq same
    obtain ⟨_, ⟨dj, foundj, _, sourcej⟩, _⟩ := h.every j g atj
    have foundj' := foundj
    rw [same, found] at foundj'
    obtain rfl : d = dj := Option.some.inj foundj'
    have lands := (h.service j g d atj service' foundj).2 (by rw [← reaches]; exact hostt)
    have : j = i := lone j ⟨g, d, atj, foundj, id.trans same.symm, sourcej service', lands.symm, by
      rw [sourcej service', ← lands, ← begins, ← reaches]; exact pair⟩
    rw [this, lane] at service'
    simp at service'

theorem routes (h : Facts image links channels control notify) (ids : UniqueNodeIds image)
    (links' : UniqueLinkIds image) :
    UniqueChannelRoutes image := by
  refine ⟨h.notifies.1, ?_, ?_⟩
  · rw [← h.decoded, List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj less eq
    simp only [List.length_map, List.length_mapIdx] at hi hj
    simp only [List.getElem_map, List.getElem_mapIdx] at eq
    have ati := List.getElem?_eq_getElem hi
    have atj := List.getElem?_eq_getElem hj
    generalize channels[i] = c at eq ati
    generalize channels[j] = e at eq atj
    simp only [channelAt, TimeProof.serviceChannel, Prod.mk.injEq] at eq
    obtain ⟨lanes, ends, target⟩ := eq
    have target := UScalar.eq_of_val_eq target
    cases lane : laneOf control notify i with
    | service =>
      rw [lane] at lanes
      simp only [lane, ← lanes, ↓reduceIte] at ends
      exact h.unique i j c e less ati atj lane lanes.symm
        (Prod.ext (UScalar.eq_of_val_eq ends) target)
    | stageNotify =>
      rw [lane] at lanes
      simp only [lane, ← lanes, reduceCtorEq, ↓reduceIte] at ends
      obtain ⟨_, _, p, _, _, ⟨c', _, at', _, _, _, _, pair⟩, lone, _⟩ := h.lanes i (lane_flow lane)
      obtain rfl : c' = c := Option.some.inj (at'.symm.trans ati)
      obtain ⟨_, _, _, _, _, ⟨e', l, at'', found, id, begins, reaches, _⟩, _⟩ :=
        h.lanes j (lane_flow lanes.symm)
      obtain rfl : e' = e := Option.some.inj (at''.symm.trans atj)
      have := lone j ⟨e', l, atj, found, id, begins, reaches, by
        rw [← pair]; exact Prod.ext (UScalar.eq_of_val_eq ends).symm target.symm⟩
      omega
    | pfc k =>
      rw [lane] at lanes
      simp only [lane, ← lanes, reduceCtorEq, ↓reduceIte] at ends
      have first := named control notify i
      have second := named control notify j
      rw [lane] at first
      rw [← lanes] at second
      obtain ⟨owners, rfl, apart, all⟩ := h.claimed
      obtain ⟨a, ha, eqa⟩ := List.mem_map.mp first
      obtain ⟨b, hb, eqb⟩ := List.mem_map.mp second
      obtain ⟨c', _, _, at', _, _, _, owna, _⟩ := all a ha
      obtain ⟨e', _, _, at'', _, _, _, ownb, _⟩ := all b hb
      rw [eqa] at at'
      rw [eqb] at at''
      obtain rfl : c' = c := Option.some.inj (at'.symm.trans ati)
      obtain rfl : e' = e := Option.some.inj (at''.symm.trans atj)
      have differ : a ≠ b := fun same => by
        have := eqa.symm.trans ((congrArg Prod.snd same).trans eqb)
        simp only [Prod.mk.injEq] at this
        omega
      have both : a.1 = b.1 ∧ a.2.2 = b.2.2 :=
        ⟨by rw [← owna, ← ownb]; exact ends, by rw [eqa, eqb]⟩
      have : Std.Symm fun a b : Nat × Nat × Nat => a.1 ≠ b.1 ∨ a.2.2 ≠ b.2.2 :=
        ⟨fun _ _ h => h.imp Ne.symm Ne.symm⟩
      rcases apart.forall ha hb differ with other | other
      · exact other both.1
      · exact other both.2
  · intro f hf
    obtain ⟨_, _, _, p, source, target, i, mem, ⟨c, l, at', found, id, begins, reaches, pair⟩, lone⟩ :=
      h.notifies.2 f hf
    have held : image.channels[i]? = some (channelAt control notify i c) := by
      rw [← h.decoded, List.getElem?_mapIdx, at']; rfl
    have single := filter_single (p := fun channel : DaysExecutor.RemoteChannel =>
      decide (channel.source = f.source ∧ channel.target = f.target ∧
        ∃ link ∈ image.links, link.id = channel.link ∧ link.source = f.source ∧
          link.physicalTarget = f.target)) held
      (by
        have s : c.source.val = f.source := by rw [← source, ← pair]
        have t : c.target.val = f.target := by rw [← target, ← pair]
        simp only [decide_eq_true_eq]
        exact ⟨s, t, TimeProof.link l, h.linked ▸ List.mem_map_of_mem (List.mem_of_getElem? found),
          congrArg UScalar.val id, (congrArg UScalar.val begins).symm.trans s,
          (congrArg UScalar.val reaches).symm.trans t⟩)
      (by
        intro j y held' holds
        simp only [decide_eq_true_eq] at holds
        obtain ⟨s, t, link, inlinks, number, ls, lt⟩ := holds
        rw [← h.decoded, List.getElem?_mapIdx] at held'
        obtain ⟨e, atj, rfl⟩ := Option.map_eq_some_iff.mp held'
        obtain ⟨_, ⟨l', found', id', _⟩, _⟩ := h.every j e atj
        have : link = TimeProof.link l' := List.inj_on_of_nodup_map links' inlinks
          (h.linked ▸ List.mem_map_of_mem (List.mem_of_getElem? found'))
          (number.trans (congrArg UScalar.val id'.symm))
        subst this
        exact lone j ⟨e, l', atj, found', id', UScalar.eq_of_val_eq (s.trans ls.symm),
          UScalar.eq_of_val_eq (t.trans lt.symm),
          Prod.ext (UScalar.eq_of_val_eq (s.trans source.symm))
            (UScalar.eq_of_val_eq (t.trans target.symm))⟩)
    unfold notifyLaneCandidates
    rw [single]
    simp [channelAt, h.notified ids mem]

end Facts
/-! ## The control lanes -/

/-- Two LPs at one place are one LP, or two ports of one switch. -/
theorem same_place {image : SimulationImage S} {a b : NodeDescriptor} (ha : a ∈ image.nodes)
    (hb : b ∈ image.nodes) (same : placeOf image a = placeOf image b) :
    SamePhysicalLocation image a.id b.id := by
  unfold placeOf at same
  cases ka : a.kind <;> cases kb : b.kind <;> simp only [ka, kb] at same
  · exact .inl (Nat.eq_of_mul_eq_mul_left (by decide) same)
  · omega
  · omega
  · exact .inr ⟨⟨a, ha, rfl, ka⟩, ⟨b, hb, rfl, kb⟩, by omega⟩

/-- The set of claimed pairs and channels keeps the monitors apart. -/
theorem Granted.separate {L P Q D C : Type} {reads : PfcControl.Validated.LinkRead L}
    {sites : PfcControl.Validated.SiteRead P} {ports : CreditProof.GrantRead Q}
    {controllers : PfcControl.Validated.Insert D (event.LinkId × event.NodeId)}
    {lanes : PfcControl.Validated.Insert C Usize} {l : L} {s : P} {u : Q}
    {channels : Slice image.RemoteChannel} {before after : D} {unused used : C}
    {monitors : List (event.NodeId × image.CreditIngressState)}
    (hw : CreditProof.Hardware reads sites ports l s u)
    (owners : PfcControl.Validated.SetWrite controllers)
    (run : Granted reads sites ports controllers lanes l s u channels before unused monitors after used) :
    monitors.Pairwise (fun a b => a.1 ≠ b.1 ∨ a.2.controlled_link ≠ b.2.controlled_link) ∧
    ∀ m ∈ monitors, ¬owners.member before (m.2.controlled_link, m.1) := by
  induction run with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨id, _, put, _⟩ := CreditProof.lane_accepted hw first
    rw [id] at put
    obtain ⟨new, index⟩ := owners.fresh _ _ _ put
    refine ⟨List.pairwise_cons.mpr ⟨fun x mem => ?_, ih.1⟩, fun x mem => ?_⟩
    · by_contra same
      simp only [not_or, not_not] at same
      exact ih.2 x mem ((index _).mpr (.inl (Prod.ext same.2.symm same.1.symm)))
    · rcases List.mem_cons.mp mem with rfl | later
      · exact new
      · exact fun held => ih.2 x later ((index _).mpr (.inr held))

private theorem lane_index (l : U32) : (UScalar.cast .Usize l).val = l.val :=
  PfcControl.Validated.lane_width l

/-- The monitors that claimed the control lanes: the switch, the channel and the
    controlled link of each. -/
def Control.owners {image : SimulationImage S} {links : Slice RustTime.image.LinkDescriptor}
    {channels : Slice RustTime.image.RemoteChannel} {control : List (Nat × Nat)} :
    Control image links channels control → List (Nat × Nat × Nat)
  | .pause (monitors := monitors) .. =>
    monitors.map fun m => (m.1.val, m.2.control_channel_index.val, m.2.controlled_link.val)
  | .credit (monitors := monitors) .. =>
    monitors.map fun m => (m.1.val, m.2.control_channel_index.val, m.2.controlled_link.val)

/-- Each monitor returns frames over its own channel, and no two monitors of one
    switch port control the same link. -/
theorem Control.monitors {image : SimulationImage S} {links : Slice RustTime.image.LinkDescriptor}
    {channels : Slice RustTime.image.RemoteChannel} {control : List (Nat × Nat)}
    (nodes : ∀ l ∈ links.val, (∃ n ∈ image.nodes, n.id = l.source.val) ∧
      ∃ n ∈ image.nodes, n.id = l.target.val)
    (ran : Control image links channels control) :
    ran.owners.map Prod.snd = control ∧
      ran.owners.Pairwise (fun a b => a.1 ≠ b.1 ∨ a.2.2 ≠ b.2.2) ∧
      ∀ o ∈ ran.owners, Returns image links.val channels.val o.1 o.2 := by
  -- The two walks differ only in the record of the monitor.
  have place {hs : Nat → Nat} (placed : ∀ n ∈ image.nodes, hs n.id = placeOf image n) {a b : Nat}
      (ha : ∃ n ∈ image.nodes, n.id = a) (hb : ∃ n ∈ image.nodes, n.id = b) (same : hs a = hs b) :
      SamePhysicalLocation image a b := by
    obtain ⟨n, hn, rfl⟩ := ha
    obtain ⟨m, hm, rfl⟩ := hb
    exact same_place hn hm (by rw [← placed n hn, ← placed m hm, same])
  have found {k : Nat} {l : RustTime.image.LinkDescriptor} (at' : links.val[k]? = some l) :=
    nodes l (List.mem_of_getElem? at')
  have role {a : Nat} (h : HasRole image a .switch) : ∃ n ∈ image.nodes, n.id = a :=
    let ⟨n, hn, id, _⟩ := h; ⟨n, hn, id⟩
  cases ran with
  | @pause _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ monitors hw table placed owners claims switches run =>
    refine ⟨by simp [Control.owners, Function.comp_def], ?_, ?_⟩
    · rw [Control.owners, List.pairwise_map]
      refine (PfcControl.Validated.unique_lanes hw owners claims run).1.imp fun {a b} apart => ?_
      exact apart.1.imp (fun h same => h (UScalar.eq_of_val_eq same))
        (fun h same => h (UScalar.eq_of_val_eq same))
    · intro o mem
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
      have switch := switches m hm
      clear switches mem owners claims
      induction run with
      | nil => simp at hm
      | cons first rest ih =>
        rcases List.mem_cons.mp hm with rfl | later
        case inr => exact ih later
        obtain ⟨id, ahead, _, _, _, c, back, at', behind, _, _, joined⟩ :=
          PfcControl.Validated.lane_accepted hw first
        rw [table] at ahead behind
        obtain ⟨near, starts, lands, _, source, target, _, delay⟩ := of_decide_eq_true joined
        refine ⟨c, back, _, at', behind, ahead, congrArg UScalar.val id, source,
          UScalar.eq_of_val_eq target, switch, place placed (found behind).1 (role switch) starts,
          ?_, place placed (found ahead).2 (role switch) near, delay⟩
        rw [show c.target = _ from UScalar.eq_of_val_eq target]
        exact place placed (found behind).2 (found ahead).1 lands
  | @credit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ monitors hw table placed owners claims switches run =>
    refine ⟨by simp [Control.owners, Function.comp_def], ?_, ?_⟩
    · rw [Control.owners, List.pairwise_map]
      refine (run.separate hw owners).1.imp fun {a b} apart => ?_
      exact apart.imp (fun h same => h (UScalar.eq_of_val_eq same))
        (fun h same => h (UScalar.eq_of_val_eq same))
    · intro o mem
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
      have switch := switches m hm
      clear switches mem owners claims
      induction run with
      | nil => simp at hm
      | cons first rest ih =>
        rcases List.mem_cons.mp hm with rfl | later
        case inr => exact ih later
        obtain ⟨id, ahead, _, _, _, _, _, _, near, c, back, at', behind, _, _, joined⟩ :=
          CreditProof.lane_accepted hw first
        rw [table] at ahead behind
        obtain ⟨source, target, _, starts, lands, delay⟩ := joined
        simp only [CreditProof.laneView] at source target starts lands delay
        refine ⟨c, back, _, at', behind, ahead, congrArg UScalar.val id, source,
          UScalar.eq_of_val_eq target, switch, place placed (found behind).1 (role switch) starts,
          ?_, place placed (found ahead).2 (role switch) near, delay⟩
        rw [show c.target = _ from UScalar.eq_of_val_eq target]
        exact place placed (found behind).2 (found ahead).1 lands

/-- **Each monitor watches the link of another LP.** -/
theorem Control.away {image : SimulationImage S} {links : Slice RustTime.image.LinkDescriptor}
    {channels : Slice RustTime.image.RemoteChannel} {control : List (Nat × Nat)} (ran : Control image links channels control) :
    ∀ o ∈ ran.owners, ∀ l, links.val[o.2.2]? = some l → l.source.val ≠ o.1 := by
  cases ran with
  | pause hw table _ _ _ switches run =>
    intro o mem l at'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
    clear mem switches
    induction run with
    | nil => simp at hm
    | cons first rest ih =>
      rcases List.mem_cons.mp hm with rfl | later
      · exact fun same => PfcControl.Validated.lane_elsewhere hw first (by rw [table]; exact at') (UScalar.eq_of_val_eq same)
      · exact ih later
  | credit hw table _ _ _ switches run =>
    intro o mem l at'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp mem
    clear mem switches
    induction run with
    | nil => simp at hm
    | cons first rest ih =>
      rcases List.mem_cons.mp hm with rfl | later
      · exact fun same => CreditProof.lane_elsewhere hw first (by rw [table]; exact at') (UScalar.eq_of_val_eq same)
      · exact ih later

/-! ## The shipped checks -/

section Checks

open Completion Route

private theorem slot_cast (id : U64) (n : Usize) (inside : id.val < n.val) :
    (UScalar.cast .Usize id).val = id.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := n.hBounds
  simp only [UScalarTy.Usize_numBits_eq] at this ⊢
  omega

theorem slot_back (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp only [UScalarTy.Usize_numBits_eq] at this
  calc x.val < 2 ^ System.Platform.numBits := this
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num)
        (by cases System.Platform.numBits_eq <;> simp_all)

private theorem slice_read {α : Type} {s : Slice α} {i : Usize} {a : α}
    (at' : s.val[i.val]? = some a) : Slice.index_usize s i = ok a :=
  PfcControl.Validated.at_index at'

/-- The table lookup finds a link exactly at the index that its ID names. -/
theorem link_at_iff {links : Slice image.LinkDescriptor} {id : event.LinkId}
    {o : Option image.LinkDescriptor} (run : validate.route.link_at links id = ok o)
    (l : image.LinkDescriptor) : o = some l ↔ links.val[id.val]? = some l ∧ l.id = id := by
  unfold validate.route.link_at at run
  simp only [lift, bind_ok] at run
  by_cases inside : id.val < links.val.length
  · have index := slot_cast id links.len (by simpa using inside)
    have round : UScalar.cast .U64 (UScalar.cast .Usize id) = id :=
      UScalar.eq_of_val_eq (by rw [slot_back, index])
    have here : UScalar.cast .Usize id < links.len := by simpa [UScalar.lt_equiv, index] using inside
    simp only [round, here, ↓reduceIte] at run
    obtain ⟨d, read, run⟩ := bound run
    have at' := slice_at read
    rw [index] at at'
    simp only [event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, bind_ok] at run
    rw [at']
    by_cases named : d.id = id
    · simp only [named, decide_true, ↓reduceIte] at run
      rw [← same run]
      constructor
      · rintro ⟨⟩; exact ⟨rfl, named⟩
      · exact fun h => h.1
    · simp only [named, decide_false, Bool.false_eq_true, ↓reduceIte] at run
      rw [← same run]
      constructor
      · simp
      · rintro ⟨h, eq⟩; exact absurd (Option.some.inj h ▸ eq) named
  · have absent : links.val[id.val]? = none := List.getElem?_eq_none (by omega)
    have : o = none := by
      split at run
      · rename_i round
        have index : (UScalar.cast .Usize id).val = id.val := by
          have := congrArg UScalar.val round
          rwa [slot_back] at this
        split at run
        · rename_i here
          simp only [UScalar.lt_equiv, index, Slice.len_val] at here
          exact absurd here inside
        · exact (same run).symm
      · exact (same run).symm
    simp [this, absent]

theorem is_remote {k : event.EventKind}
    (run : core.cmp.PartialEq.ne.trait_default event.EventKind.Insts.CoreCmpPartialEqEventKind k
      .RemoteArrival = ok false) : k = .RemoteArrival := by
  cases k <;> first
    | rfl
    | (exfalso
       simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        event.EventKind.Insts.CoreCmpPartialEqEventKind.eq] at run
       contradiction)

/-- What `channel` establishes about one channel. `lane` says that a monitor or a
    notify claimed it. -/
structure Passed (nodes : List Descriptor) (links : List image.LinkDescriptor)
    (routes : event.LinkId → event.NodeId → Prop) (c : image.RemoteChannel) (lane : Bool) : Prop where
  kind : c.event_kind = .RemoteArrival
  link : ∃ l, links[c.link.val]? = some l ∧ l.id = c.link ∧ (lane = false → c.source = l.source)
  target : ∃ n ∈ nodes, n.id = c.target
  free : lane = false → 0 < c.min_delay_ns.val ∧ routes c.link c.target

variable {C B : Type} {claim : core.ops.function.FnMut C (event.LinkId × event.NodeId) Bool}
  {least : core.ops.function.FnMut B (event.LinkId × event.NodeId) (Option (Option U64))}
  {nodes : Slice Descriptor} {links : Slice image.LinkDescriptor}
  {channels : Slice image.RemoteChannel} {routes : event.LinkId → event.NodeId → Prop}

theorem channel_passed {c : image.RemoteChannel} {lane : Bool} {served served' : C}
    {delays delays' : B}
    (hops : ∀ b l t x b', least.call_mut b (l, t) = ok (some x, b') → routes l t)
    (run : validate.channel.channel claim least nodes links c lane served delays =
      ok (.Ok (), served', delays')) :
    Passed nodes.val links.val routes c lane ∧
      if lane then served' = served
      else claim.call_mut served (c.link, c.target) = ok (true, served') := by
  unfold validate.channel.channel at run
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | none => simp at run
  | some l =>
  obtain ⟨at', id⟩ := (link_at_iff look l).mp rfl
  cases lane with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨o, seek, run⟩ := bound run
    cases o with
    | none => simp at run
    | some n =>
    obtain ⟨o, _, run⟩ := bound run
    split at run
    · simp at run
    obtain ⟨b, kind, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    exact ⟨⟨is_remote kind, ⟨l, at', id, by simp⟩, ⟨n, node_at_some seek⟩, by simp⟩, by
      simp [run.2.1]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨b, source, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨o, seek, run⟩ := bound run
    cases o with
    | none => simp at run
    | some n =>
    obtain ⟨o, _, run⟩ := bound run
    split at run
    · simp at run
    obtain ⟨b, kind, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨b, mid⟩, new, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    obtain ⟨⟨o, late⟩, hop, run⟩ := bound run
    cases o with
    | none => simp at run
    | some x =>
    split at run
    · simp at run
    rename_i positive
    have fine : 0 < c.min_delay_ns.val := by
      have : c.min_delay_ns.val ≠ 0 := fun h => positive (UScalar.eq_of_val_eq h)
      omega
    have facts : Passed nodes.val links.val routes c false :=
      ⟨is_remote kind, ⟨l, at', id, fun _ => same_node source⟩, ⟨n, node_at_some seek⟩,
        fun _ => ⟨fine, hops _ _ _ _ _ hop⟩⟩
    refine ⟨facts, ?_⟩
    have : mid = served' := by
      cases x with
      | none => simp at run; exact run.1
      | some y => simp only [uncurry] at run; split at run <;> simp at run; exact run.1
    simpa [this] using new

/-- The scan checked every channel, and no two service channels share a route. -/
theorem check_passed {O : Type} {outOfBand : core.ops.function.Fn O Usize Bool} {o : O}
    (lanes : Nat → Bool) (reads : ∀ i b, outOfBand.call o i = ok b → b = lanes i.val)
    (once : PfcControl.Validated.SetWrite claim)
    (hops : ∀ b l t x b', least.call_mut b (l, t) = ok (some x, b') → routes l t)
    {served' : C} {delays' : B} :
    ∀ (n : Nat) (i : Usize) (served : C) (delays : B), channels.val.length - i.val = n →
      validate.channel.check_loop outOfBand claim least nodes links channels o served delays i =
        ok (.Ok (), served', delays') →
      (∀ j c, i.val ≤ j → channels.val[j]? = some c →
        Passed nodes.val links.val routes c (lanes j) ∧
          (lanes j = false → ¬once.member served (c.link, c.target))) ∧
      ∀ j k c e, i.val ≤ j → j < k → channels.val[j]? = some c → channels.val[k]? = some e →
        lanes j = false → lanes k = false → (c.link, c.target) ≠ (e.link, e.target) := by
  intro n
  induction n with
  | zero =>
    intro i served delays gap _
    have out {j : Nat} {c : image.RemoteChannel} (le : i.val ≤ j) (at' : channels.val[j]? = some c) :
        False := by
      have := (List.getElem?_eq_some_iff.mp at').1; omega
    exact ⟨fun j c le at' => (out le at').elim, fun j k c e le _ at' => (out le at').elim⟩
  | succ n ih =>
    intro i served delays gap run
    have inside : i.val < channels.val.length := by omega
    rw [validate.channel.check_loop] at run
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, inside, ↓reduceIte] at run
    obtain ⟨lane, reading, run⟩ := bound run
    obtain ⟨c, read, run⟩ := bound run
    obtain ⟨⟨r, mid, late⟩, step, run⟩ := bound run
    cases r with
    | Err => simp at run
    | Ok u =>
    obtain ⟨facts, put⟩ := channel_passed hops step
    obtain ⟨next, add, run⟩ := bound run
    have value := next_step add
    obtain ⟨later, apart⟩ := ih next mid late (by omega) run
    have at' := slice_at read
    have lane' := reads i lane reading
    subst lane'
    have grown (x) (held : once.member served x) : once.member mid x := by
      cases free : lanes i.val with
      | true => rw [free] at put; simp only [↓reduceIte] at put; rwa [put]
      | false =>
        rw [free] at put; simp only [Bool.false_eq_true, ↓reduceIte] at put
        exact ((once.fresh _ _ _ put).2 x).mpr (.inr held)
    refine ⟨fun j e le atj => ?_, fun j k e f le less atj atk freej freek => ?_⟩
    · rcases Nat.lt_or_ge i.val j with after | eq
      · obtain ⟨p, new⟩ := later j e (by omega) atj
        exact ⟨p, fun free held => new free (grown _ held)⟩
      · obtain rfl : i.val = j := by omega
        obtain rfl : c = e := Option.some.inj (at'.symm.trans atj)
        refine ⟨facts, fun free => ?_⟩
        rw [free] at put; simp only [Bool.false_eq_true, ↓reduceIte] at put
        exact (once.fresh _ _ _ put).1
    · rcases Nat.lt_or_ge i.val j with after | eq
      · exact apart j k e f (by omega) less atj atk freej freek
      · obtain rfl : i.val = j := by omega
        obtain rfl : c = e := Option.some.inj (at'.symm.trans atj)
        intro clash
        rw [freej] at put; simp only [Bool.false_eq_true, ↓reduceIte] at put
        exact (later k f (by omega) atk).2 freek
          (((once.fresh _ _ _ put).2 _).mpr (.inl clash.symm))

/-! ### The notify lanes -/

theorem direct_iff {c : image.RemoteChannel} {b : Bool} (run : validate.channel.direct links c = ok b) :
    b = true ↔ ∃ l, links.val[c.link.val]? = some l ∧ l.id = c.link ∧
      c.source = l.source ∧ c.target = l.target := by
  unfold validate.channel.direct at run
  obtain ⟨o, look, run⟩ := bound run
  have found := link_at_iff look
  cases o with
  | none =>
    rw [← same run]
    constructor
    · simp
    · rintro ⟨l, at', id, _⟩; exact absurd ((found l).mpr ⟨at', id⟩) (by simp)
  | some d =>
    obtain ⟨at', id⟩ := (found d).mp rfl
    simp only [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, bind_ok] at run
    have : b = (decide (c.source = d.source) && decide (c.target = d.target)) := by
      split at run <;> rename_i h <;> rw [← same run] <;> simp_all
    rw [this, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · exact fun ends => ⟨d, at', id, ends⟩
    · rintro ⟨l, atl, _, ends⟩
      obtain rfl : d = l := Option.some.inj (at'.symm.trans atl)
      exact ends

theorem vec_read {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a) :
    v.val[i.val]? = some a := by
  rw [alloc.vec.Vec.index_slice_index] at run
  by_cases inside : i.val < v.val.length
  · obtain ⟨x, get, eq⟩ := Protocols.success (alloc.vec.Vec.index_usize_spec v i inside)
    rw [get] at run
    rw [← same run, eq, List.getElem?_eq_getElem inside]
  · simp [alloc.vec.Vec.index_usize, List.getElem?_eq_none (Nat.le_of_not_lt inside)] at run

theorem vec_write {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α} {back : α → alloc.vec.Vec α}
    (inside : i.val < v.val.length)
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (a, back)) (x : α) :
    (back x).val = v.val.set i.val x := by
  rw [alloc.vec.Vec.index_mut_slice_index] at run
  obtain ⟨⟨y, other⟩, get, _, eq⟩ := Protocols.success (alloc.vec.Vec.index_mut_usize_spec v i inside)
  rw [get] at run
  have := (Prod.mk.inj (same run)).2
  rw [← this, eq]; simp

private theorem position {α : Type} {s : Slice α} {q : Nat} (inside : q < s.val.length) :
    ∃ i : Usize, i.val = q :=
  ⟨UScalar.ofNatCore q (lt_trans (by simpa using inside) s.len.hBounds),
    UScalar.ofNatCore_val_eq _⟩

/-- After `n` channels, each pair's record counts its direct channels exactly up to
    one, and names the only one. -/
def Tally (links : List image.LinkDescriptor) (channels : List image.RemoteChannel)
    (pairs : List (event.NodeId × event.NodeId)) (found : List validate.channel.Found) (n : Nat) :
    Prop :=
  found.length = pairs.length ∧ ∀ (q : Nat) (p : event.NodeId × event.NodeId)
    (f : validate.channel.Found), pairs[q]? = some p → found[q]? = some f →
    (f.count.val = 0 → ∀ j < n, ¬Joins links channels p j) ∧
    (f.count.val = 1 → Joins links channels p f.index.val ∧
      ∀ j < n, Joins links channels p j → j = f.index.val)

theorem search_tally {K : Type} {slot : core.ops.function.Fn K (event.NodeId × event.NodeId) (Option Usize)}
    {k : K} {pairs : Slice (event.NodeId × event.NodeId)} {last : alloc.vec.Vec validate.channel.Found}
    (sorted : ∀ p o, slot.call k p = ok o → ∀ i : Usize, o = some i ↔ pairs.val[i.val]? = some p) :
    ∀ (n : Nat) (i : Usize) (found : alloc.vec.Vec validate.channel.Found),
      channels.val.length - i.val = n → i.val ≤ channels.val.length →
      Tally links.val channels.val pairs.val found.val i.val →
      validate.channel.search_loop slot links channels k found i = ok last →
      Tally links.val channels.val pairs.val last.val channels.val.length := by
  intro n
  induction n with
  | zero =>
    intro i found gap le tally run
    have done : i.val = channels.val.length := by omega
    rw [validate.channel.search_loop] at run
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, done, lt_self_iff_false,
      ↓reduceIte] at run
    rw [← same run, ← done]; exact tally
  | succ n ih =>
    intro i found gap le tally run
    have inside : i.val < channels.val.length := by omega
    rw [validate.channel.search_loop] at run
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, inside, ↓reduceIte] at run
    obtain ⟨c, read, run⟩ := bound run
    obtain ⟨b, ends, run⟩ := bound run
    obtain ⟨found', step, run⟩ := bound run
    obtain ⟨next, add, run⟩ := bound run
    have value := next_step add
    have at' := slice_at read
    have joins (p) : Joins links.val channels.val p i.val ↔ b = true ∧ (c.source, c.target) = p := by
      rw [direct_iff ends]
      constructor
      · rintro ⟨e, l, ate, atl, id, source, target, pair⟩
        obtain rfl : c = e := Option.some.inj (at'.symm.trans ate)
        exact ⟨⟨l, atl, id, source, target⟩, pair⟩
      · rintro ⟨⟨l, atl, id, source, target⟩, pair⟩
        exact ⟨c, l, at', atl, id, source, target, pair⟩
    have extend {p f} (absent : ¬Joins links.val channels.val p i.val)
        (old : (f : validate.channel.Found).count.val = 0 → ∀ j < i.val, ¬Joins links.val channels.val p j)
        (one : f.count.val = 1 → Joins links.val channels.val p f.index.val ∧
          ∀ j < i.val, Joins links.val channels.val p j → j = f.index.val) :
        (f.count.val = 0 → ∀ j < i.val + 1, ¬Joins links.val channels.val p j) ∧
        (f.count.val = 1 → Joins links.val channels.val p f.index.val ∧
          ∀ j < i.val + 1, Joins links.val channels.val p j → j = f.index.val) := by
      refine ⟨fun zero j less held => ?_, fun single => ⟨(one single).1, fun j less held => ?_⟩⟩
      · rcases Nat.lt_or_ge j i.val with before | eq
        · exact old zero j before held
        · obtain rfl : j = i.val := by omega
          exact absent held
      · rcases Nat.lt_or_ge j i.val with before | eq
        · exact (one single).2 j before held
        · obtain rfl : j = i.val := by omega
          exact absurd held absent
    refine ih next found' (by omega) (by omega) ?_ run
    rw [value]
    have skip (none' : ∀ p ∈ pairs.val, ¬Joins links.val channels.val p i.val) :
        Tally links.val channels.val pairs.val found.val (i.val + 1) :=
      ⟨tally.1, fun q p f atp atf => extend (none' p (List.mem_of_getElem? atp))
        (tally.2 q p f atp atf).1 (tally.2 q p f atp atf).2⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at step
      rw [← same step]
      exact skip fun p _ held => by simpa using ((joins p).mp held).1
    | true =>
      simp only [↓reduceIte] at step
      obtain ⟨o, seek, step⟩ := bound step
      have places := sorted _ o seek
      cases o with
      | none =>
        rw [← same step]
        refine skip fun p mem held => ?_
        obtain ⟨q, bound', at''⟩ := List.getElem_of_mem mem
        obtain ⟨at1, eq⟩ := position bound'
        have := (places at1).mpr (by
          rw [eq, ((joins p).mp held).2, ← at'']; simp)
        simp at this
      | some at0 =>
        obtain ⟨f0, readf, step⟩ := bound step
        obtain ⟨count, more, step⟩ := bound step
        obtain ⟨⟨_, back⟩, write, step⟩ := bound step
        have here := (places at0).mp rfl
        have atf0 := vec_read readf
        have within := (List.getElem?_eq_some_iff.mp atf0).1
        have counted := next_step more
        rw [← same step]
        refine ⟨by rw [vec_write within write]; simpa using tally.1, fun q p f atp atf => ?_⟩
        rw [vec_write within write] at atf
        by_cases eq : at0.val = q
        · subst eq
          rw [List.getElem?_set_self within] at atf
          obtain rfl := Option.some.inj atf
          obtain rfl : (c.source, c.target) = p := Option.some.inj (here.symm.trans atp)
          have held := (joins _).mpr ⟨rfl, rfl⟩
          refine ⟨fun zero => by dsimp only at zero; omega, fun single => ⟨held, fun j less other => ?_⟩⟩
          rcases Nat.lt_or_ge j i.val with before | eq
          · exact absurd other ((tally.2 _ _ _ atp atf0).1 (by dsimp only at single; omega) j before)
          · dsimp only; omega
        · rw [List.getElem?_set_ne eq] at atf
          refine extend (fun held => eq ?_) (tally.2 q p f atp atf).1 (tally.2 q p f atp atf).2
          have pair := ((joins p).mp held).2
          obtain ⟨at1, rfl⟩ := position (List.getElem?_eq_some_iff.mp atp).1
          have := (places at1).mpr (by rw [pair]; exact atp)
          exact congrArg UScalar.val (Option.some.inj this)

theorem accept_found {R : Type} {routed : core.ops.function.Fn R (event.LinkId × event.NodeId) Bool}
    {r : R} {found : Slice validate.channel.Found} :
    ∀ (n : Nat) (i : Usize), found.val.length - i.val = n →
      validate.channel.accept_loop routed channels found r i = ok (.Ok ()) →
      ∀ (q : Nat) (f : validate.channel.Found), i.val ≤ q → found.val[q]? = some f →
        f.count.val = 1 ∧ ∃ c : image.RemoteChannel, channels.val[f.index.val]? = some c ∧ 0 < c.min_delay_ns.val := by
  intro n
  induction n with
  | zero =>
    intro i gap _ q f le at'
    have := (List.getElem?_eq_some_iff.mp at').1; omega
  | succ n ih =>
    intro i gap run q f le at'
    have inside : i.val < found.val.length := by omega
    rw [validate.channel.accept_loop] at run
    simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, inside, ↓reduceIte] at run
    obtain ⟨g, read, run⟩ := bound run
    split at run
    · simp at run
    rename_i single
    obtain ⟨c, readc, run⟩ := bound run
    obtain ⟨b, _, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    split at run
    · simp at run
    rename_i positive
    obtain ⟨b, _, run⟩ := bound run
    cases b with
    | true => simp at run
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨next, add, run⟩ := bound run
    have value := next_step add
    rcases Nat.lt_or_ge i.val q with after | eq
    · exact ih next (by omega) run q f (by omega) at'
    · obtain rfl : i.val = q := by omega
      obtain rfl : g = f := Option.some.inj ((slice_at read).symm.trans at')
      refine ⟨by simpa using single, c, slice_at readc, ?_⟩
      have : c.min_delay_ns.val ≠ 0 := fun h => positive (UScalar.eq_of_val_eq h)
      omega

/-- Every host pair has one lane: its only direct channel, with a latency. -/
theorem lanes_found {K R : Type}
    {slot : core.ops.function.Fn K (event.NodeId × event.NodeId) (Option Usize)}
    {routed : core.ops.function.Fn R (event.LinkId × event.NodeId) Bool} {k : K} {r : R}
    {pairs : Slice (event.NodeId × event.NodeId)} {found : alloc.vec.Vec validate.channel.Found}
    (sorted : ∀ p o, slot.call k p = ok o → ∀ i : Usize, o = some i ↔ pairs.val[i.val]? = some p)
    (run : validate.channel.notify_lanes slot routed links channels pairs k r = ok (.Ok found)) :
    found.val.length = pairs.val.length ∧ ∀ (q : Nat)
      (p : event.NodeId × event.NodeId) (f : validate.channel.Found),
      pairs.val[q]? = some p → found.val[q]? = some f →
      Joins links.val channels.val p f.index.val ∧
      (∀ j, Joins links.val channels.val p j → j = f.index.val) ∧
      ∀ c : image.RemoteChannel, channels.val[f.index.val]? = some c → 0 < c.min_delay_ns.val := by
  unfold validate.channel.notify_lanes at run
  obtain ⟨b, empty, run⟩ := bound run
  cases b with
  | true =>
    simp only [↓reduceIte] at run
    have none' : pairs.val = [] := by
      simpa [core.slice.Slice.is_empty] using empty
    have := same run
    simp only [core.result.Result.Ok.injEq] at this
    rw [← this, none']
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨all, find, run⟩ := bound run
    obtain ⟨verdict, taken, run⟩ := bound run
    cases verdict with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq,
      core.result.Result.Ok.injEq] at run
    subst run
    unfold validate.channel.search at find
    obtain ⟨start, made, find⟩ := bound find
    obtain ⟨v, make, eq, _⟩ := Protocols.success (alloc.vec.from_elem_global_spec
      validate.channel.Found.Insts.CoreCloneClone { count := 0#usize, index := 0#usize } pairs.len rfl)
    have made := made.symm.trans make
    obtain rfl := same made
    have tally := search_tally sorted _ 0#usize start rfl (by simp)
      ⟨by rw [eq]; simp, fun q p f _ atf => by
        rw [eq] at atf
        obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? atf)
        simp⟩ find
    refine ⟨tally.1, fun q p f atp atf => ?_⟩
    obtain ⟨single, c, atc, positive⟩ := accept_found _ 0#usize rfl taken q f (by simp) (by simpa [alloc.vec.Vec.deref] using atf)
    obtain ⟨joins, lone⟩ := (tally.2 q p f atp atf).2 single
    refine ⟨joins, fun j held => lone j ?_ held, fun e ate => ?_⟩
    · obtain ⟨e, _, ate, _⟩ := held
      exact (List.getElem?_eq_some_iff.mp ate).1
    · obtain rfl : c = e := Option.some.inj (atc.symm.trans ate)
      exact positive

end Checks

/-! ### Where a packet can go -/

section Hops

open Completion Route

variable {links : Slice image.LinkDescriptor} {nodes : Slice Descriptor}
  {switches : Slice image.SwitchState} {path : Slice event.LinkId} {terminal : event.NodeId}

/-- An accepted step enters the place where the packet then is. -/
theorem hop_lands {step : Usize} {source target : event.NodeId}
    {visited : Slice validate.PhysicalLocation} {place : validate.PhysicalLocation}
    (run : validate.route.hop links nodes switches path step source terminal visited =
      ok (.Ok (place, target))) :
    ∃ id l, path.val[step.val]? = some id ∧ links.val[id.val]? = some l ∧
      validate.route.direct_target links path step terminal = ok target ∧
      Place nodes switches l.target place ∧ Place nodes switches target place := by
  have stands := (hop run).2.2.1
  unfold validate.route.hop at run
  obtain ⟨id, read, run⟩ := bound run
  obtain ⟨o, look, run⟩ := bound run
  obtain ⟨l, got, run⟩ := bound run
  rw [expected got] at look
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => simp at run
  | false =>
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨next, _, run⟩ := bound run
  obtain ⟨aim, leads, run⟩ := bound run
  obtain ⟨spot, lies, run⟩ := bound run
  have : aim = target ∧ spot = place := by
    by_cases last : next = path.len
    · simp only [last, ite_true] at run
      obtain ⟨b, _, run⟩ := bound run
      cases b with
      | true => simp at run
      | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨b, _, run⟩ := bound run
      cases b with
      | true => simp at run
      | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      have := same run
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at this
      exact this.symm
    · simp only [last, ite_false] at run
      obtain ⟨_, _, run⟩ := bound run
      obtain ⟨b, _, run⟩ := bound run
      cases b with
      | true => simp at run
      | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨b, _, run⟩ := bound run
      cases b with
      | true => simp at run
      | false =>
      simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨b, _, run⟩ := bound run
      cases b with
      | false => simp at run
      | true =>
      simp only [ite_true] at run
      have := same run
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at this
      exact this.symm
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨id, l, slice_at read, ((link_at_iff look l).mp rfl).1, leads, lies, stands⟩

/-- An accepted route accepted each of its steps. -/
theorem steps (left : Nat) : ∀ {visited : alloc.vec.Vec validate.PhysicalLocation}
    {source : event.NodeId} {step last : Usize}, path.val.length - step.val = left →
    validate.route.check_loop1 links nodes switches path terminal visited source step =
      ok (none, last) →
    ∀ k : Usize, step.val ≤ k.val → k.val < path.val.length →
      ∃ source visited place target, validate.route.hop links nodes switches path k source terminal
        visited = ok (.Ok (place, target)) := by
  induction left with
  | zero => intro _ _ step _ gap _ k _ _; omega
  | succ left ih =>
    intro visited source step last gap run k le less
    have inside : step.val < path.val.length := by omega
    rw [validate.route.check_loop1] at run
    have here : step < path.len := by simpa [UScalar.lt_equiv] using inside
    simp only [here, ite_true] at run
    obtain ⟨r, moved, run⟩ := bound run
    cases r with
    | Err rule => simp at run
    | Ok pair =>
    obtain ⟨place, target⟩ := pair
    obtain ⟨visited', _, run⟩ := bound run
    obtain ⟨next, add, run⟩ := bound run
    have value := next_step add
    rcases Nat.lt_or_ge step.val k.val with after | eq
    · exact ih (by omega) run k (by omega) less
    · obtain rfl : step = k := UScalar.eq_of_val_eq (by omega)
      exact ⟨_, _, _, _, moved⟩

/-- A link into a host leads to that host alone. -/
theorem Hop.host {l : event.LinkId} {t : event.NodeId} (hop : Hop links nodes switches l t)
    {d : image.LinkDescriptor} (found : links.val[l.val]? = some d)
    (host : ∀ n ∈ nodes.val, n.id = d.target → n.kind = .Host) : d.target = t := by
  cases hop with
  | @routed path start terminal step accepted here leads =>
    unfold validate.route.check at accepted
    obtain ⟨known, _, accepted⟩ := bound accepted
    dsimp only at accepted
    split at accepted
    · simp at accepted
    obtain ⟨_, _, accepted⟩ := bound accepted
    obtain ⟨_, _, accepted⟩ := bound accepted
    obtain ⟨_, _, accepted⟩ := bound accepted
    obtain ⟨⟨broken, last⟩, loop, accepted⟩ := bound accepted
    cases broken with
    | some rule => simp at accepted
    | none =>
    obtain ⟨_, _, place, target, moved⟩ := steps _ (step := 0#usize) rfl loop step (by simp)
      (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨id, e, atp, atl, aims, lies, stands⟩ := hop_lands moved
    obtain rfl : l = id := Option.some.inj (here.symm.trans atp)
    obtain rfl : d = e := Option.some.inj (found.symm.trans atl)
    obtain rfl := same (aims.symm.trans leads)
    have at' {x : event.NodeId} (run : validate.route.location nodes switches x = ok place) :
        ∃ n ∈ nodes.val, n.id = x ∧ (n.kind = .Host → place = .Host x) ∧ (place = .Host x ∨ ∃ p, place = .Switch p) := by
      unfold validate.route.location at run
      obtain ⟨o, look, run⟩ := bound run
      obtain ⟨n, got, run⟩ := bound run
      rw [expected got] at look
      obtain ⟨mem, id⟩ := node_at_some look
      refine ⟨n, mem, id, ?_⟩
      cases kind : n.kind with
      | Host =>
        simp only [kind] at run
        have := (same run).symm
        exact ⟨fun _ => this, .inl this⟩
      | Switch =>
        simp only [kind] at run
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        exact ⟨by simp, .inr ⟨_, (same run).symm⟩⟩
    obtain ⟨n, mem, id, own, _⟩ := at' lies
    obtain ⟨_, _, _, _, other⟩ := at' stands
    have := own (host n mem id)
    rcases other with other | ⟨p, other⟩
    · rw [this] at other; simpa using other
    · rw [this] at other; simp at other
  | @sprayed e found' enters =>
    obtain rfl : d = e := Option.some.inj (found.symm.trans found')
    rcases enters with ends | ⟨n, mem, id, switch⟩
    · exact ends
    · have := host n mem id
      rw [switch] at this; simp at this

end Hops

/-! ### The accepted table -/

section Table

open Completion Route

/-- A flow whose ends were accepted joins two declared hosts. -/
theorem flow_ends {nodes : Slice Descriptor} {f : image.FlowDescriptor}
    (run : validate.channel.ends nodes f = ok (.Ok ())) :
    (∃ n ∈ nodes.val, n.id = f.source ∧ n.kind = .Host) ∧
      ∃ n ∈ nodes.val, n.id = f.target ∧ n.kind = .Host := by
  have hosts {k : model.NodeKind} (run : core.cmp.PartialEq.ne.trait_default
      model.NodeKind.Insts.CoreCmpPartialEqNodeKind k .Host = ok false) : k = .Host := by
    cases k with
    | Host => rfl
    | Switch =>
      exfalso
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq] at run
      contradiction
  unfold validate.channel.ends at run
  obtain ⟨o, seek, run⟩ := bound run
  cases o with
  | none => simp at run
  | some a =>
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | none => simp at run
  | some b =>
  obtain ⟨x, first, run⟩ := bound run
  cases x with
  | true => simp at run
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨x, second, run⟩ := bound run
  cases x with
  | true => simp at run
  | false =>
  obtain ⟨ma, ia⟩ := node_at_some seek
  obtain ⟨mb, ib⟩ := node_at_some look
  exact ⟨⟨a, ma, ia, hosts first⟩, ⟨b, mb, ib, hosts second⟩⟩

theorem flow_apart {f : image.FlowDescriptor} (run : validate.channel.off_fabric f = ok true) :
    f.source ≠ f.target := by
  unfold validate.channel.off_fabric at run
  obtain ⟨b, differ, run⟩ := bound run
  cases b with
  | false => simp at run
  | true =>
  simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    event.NodeId.Insts.CoreCmpPartialEqNodeId, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq,
    core.cmp.impls.PartialEqU64.eq] using differ

theorem ChannelTable.facts {d : Driver A X Y} {image : SimulationImage S}
    {links : Slice RustTime.image.LinkDescriptor}
    (nodes : d.nodes.val.map descriptor = image.nodes) (ids : UniqueNodeIds image)
    (linked : links.val.map TimeProof.link = image.links)
    (ends : ∀ l ∈ links.val, LinkFacts d.nodes.val l) (t : ChannelTable d image links) :
    Facts image links.val t.channels.val t.control t.notify := by
  have declared {id : event.NodeId} (found : ∃ n ∈ d.nodes.val, n.id = id) :
      ∃ n ∈ image.nodes, n.id = id.val := by
    obtain ⟨n, mem, rfl⟩ := found
    exact ⟨descriptor n, nodes ▸ List.mem_map_of_mem mem, rfl⟩
  have host {id : event.NodeId} (found : ∃ n ∈ d.nodes.val, n.id = id ∧ n.kind = .Host) :
      HasRole image id.val .host := by
    obtain ⟨n, mem, rfl, kind⟩ := found
    exact ⟨descriptor n, nodes ▸ List.mem_map_of_mem mem, rfl, by simp [descriptor, kind, role]⟩
  obtain ⟨passed, apart⟩ := check_passed (routes := fun l u => Hop links d.nodes t.switches l u)
    (fun i => decide (laneOf t.control t.notify i ≠ .service)) t.lanes t.once t.hops _ 0#usize _ _ rfl t.ran
  have service {i : Nat} (lane : laneOf t.control t.notify i = .service) :
      (decide (laneOf t.control t.notify i ≠ .service)) = false := by simp [lane]
  -- Each pair's record names its lane, and each lane is some pair's record.
  have w := t.notifies
  obtain ⟨sizes, lanes⟩ := lanes_found w.sorted w.ran
  have pairOf {p} (mem : p ∈ w.pairs.val) : ∃ i ∈ t.notify, Joins links.val t.channels.val p i ∧
      (∀ j, Joins links.val t.channels.val p j → j = i) ∧
      ∀ c, t.channels.val[i]? = some c → 0 < c.min_delay_ns.val := by
    obtain ⟨q, inside, rfl⟩ := List.getElem_of_mem mem
    have inside' : q < w.found.val.length := by omega
    exact ⟨w.found.val[q].index.val, w.named.symm ▸ List.mem_map_of_mem (List.getElem_mem inside'),
      lanes q _ _ (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem inside')⟩
  have flowOf {f} (mem : f ∈ image.notifyFlows) : ∃ r ∈ w.flows.val, w.marked r = true ∧
      r.source.val = f.source ∧ r.target.val = f.target := by
    have := List.mem_map_of_mem (f := fun f : NotifyFlow => (f.flow, f.source, f.target)) mem
    rw [w.decoded] at this
    obtain ⟨r, keep, eq⟩ := List.mem_map.mp this
    obtain ⟨held, mark⟩ := List.mem_filter.mp keep
    simp only [Prod.mk.injEq] at eq
    exact ⟨r, held, mark, eq.2.1, eq.2.2⟩
  refine ⟨linked, t.decoded, fun i c at' => ?_, fun i c l at' lane found => ?_,
    fun i j c e less ati atj lanei lanej => apart i j c e (by simp) less ati atj (service lanei) (service lanej),
    ⟨_, t.controls.monitors fun l mem => ⟨declared (ends l mem).source, declared (ends l mem).target⟩⟩,
    ⟨?_, fun f hf => ?_⟩, fun i hi => ?_⟩
  · obtain ⟨⟨kind, ⟨l, found, id, source⟩, target, _⟩, _⟩ := passed i c (by simp) at'
    exact ⟨kind, ⟨l, found, id, fun lane => source (service lane)⟩, declared target⟩
  · obtain ⟨⟨_, _, _, free⟩, _⟩ := passed i c (by simp) at'
    obtain ⟨positive, hop⟩ := free (service lane)
    refine ⟨positive, fun into => hop.host found fun n mem id => ?_⟩
    have mine : HasRole image l.target.val (role n.kind) :=
      ⟨descriptor n, nodes ▸ List.mem_map_of_mem mem, congrArg UScalar.val id, rfl⟩
    have := Facts.role_unique ids mine into
    cases kind : n.kind <;> simp_all [role]
  · have : image.notifyFlows.map NotifyFlow.flow = (w.flows.val.filter w.marked).map (·.id.val) := by
      have := congrArg (List.map Prod.fst) w.decoded
      simpa [Function.comp_def] using this
    rw [this]
    exact (flow_ids_unique w.ids).sublist (List.filter_sublist.map _)
  · obtain ⟨r, held, mark, source, target⟩ := flowOf hf
    obtain ⟨from', to'⟩ := flow_ends (w.ends r held)
    obtain ⟨i, mem, joins, lone, _⟩ := pairOf ((w.paired _).mpr ⟨r, held, mark, rfl⟩)
    refine ⟨source ▸ host from', target ▸ host to', fun same => ?_, _, source, target, i, mem, joins, lone⟩
    exact flow_apart (w.offFabric r held mark)
      (UScalar.eq_of_val_eq (source.trans (same.trans target.symm)))
  · rw [w.named] at hi
    obtain ⟨g, mem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨q, inside, rfl⟩ := List.getElem_of_mem mem
    have inside' : q < w.pairs.val.length := by omega
    have facts := lanes q _ _ (List.getElem?_eq_getElem inside') (List.getElem?_eq_getElem inside)
    obtain ⟨r, held, mark, pair⟩ := (w.paired _).mp (List.getElem_mem inside')
    have := List.mem_map_of_mem (f := fun f : RustTime.image.FlowDescriptor =>
      (f.id.val, f.source.val, f.target.val)) (List.mem_filter.mpr ⟨held, mark⟩)
    rw [← w.decoded] at this
    obtain ⟨f, hf, eq⟩ := List.mem_map.mp this
    simp only [Prod.mk.injEq] at eq
    exact ⟨f, hf, _, by rw [← pair]; exact eq.2.1.symm, by rw [← pair]; exact eq.2.2.symm, facts⟩

end Table

end DispatchProof
