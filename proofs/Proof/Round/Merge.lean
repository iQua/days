import Proof.Round.Turn

/-! # Merging the messages of a round

A message is no step of the serial engine. `Whole.merge`: a worker merges messages for one of its LPs, and all workers together
are still the same serial state. Fewer messages are on the way. -/

namespace RoundProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof
open DispatchProof.SwitchArm (packets saved)
open DispatchProof.Completion (choiceOf)

variable {m : Mark} {left : Nat → Prop} {pin : Node → Nat → Prop} {o : State × (Node → State)} {g : State} {es : List Event}
  {flight fs rest : List Mail} {x : Node → Seat} {n : Node}

/-- Where the serial engine has the packet of a message. -/
theorem Whole.way (W : Whole m left pin o g es flight x) {f : Mail} (mem : f ∈ flight) : At left g es f.event.payload.val (.way (f.shown m)) :=
  ⟨(W.flies.2 f mem).1, .inl (congrArg kind (W.flies.2 f mem).2.1), rfl⟩

/-- **The LP to which a message goes does not have its packet yet.** So merging it never meets another copy. -/
theorem Whole.absent (W : Whole m left pin o g es flight x) (S : Settled left g es) {f : Mail} (mem : f ∈ flight) (member : n ∈ g.image.nodes.val)
    (own : f.event.target = n.id) : packets (x n).state f.event.payload.val = none := by
  by_contra some'
  obtain ⟨y, here⟩ := Option.ne_none_iff_exists'.mp some'
  have way := W.way mem
  have zero : y.resident.transmitters = 0 := by
    have := W.counts n member f.event.payload.val
    rw [here] at this
    exact this.trans (S.quiet _ way.1 (.inl (congrArg kind (W.flies.2 f mem).2.1)) n member (.inl (congrArg UScalar.val own.symm)))
  obtain ⟨t, is, at'⟩ := W.reason n member _ ⟨y, here, zero⟩
  obtain rfl := S.one _ _ _ is way
  exact at'.2 (List.mem_map_of_mem mem)

/-- The table of path choices has each choice under the number of its packet. -/
theorem picked_key {sp : Sprayer} (inv : ∀ r, sp = some r → StoreProof.StoreInv choiceOf r.packets) {q : Nat} {c : scalar.SprayPacketEntry}
    (h : picked sp q = some c) : c.payload.val = q ∧ sp.isSome := by
  obtain ⟨r, rfl, at'⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨?_, rfl⟩
  have inv := inv r rfl
  cases store : r.packets with
  | Small l => rw [store] at at'; exact (StoreProof.lookup_some at').2
  | Large s => rw [store] at at' inv; exact StoreProof.slabMap_key choiceOf inv at'

/-- What the choices leave. -/
theorem Chosen.view {cs : List scalar.SprayPacketEntry} {l l' : State} (C : Chosen cs l l') (once : (cs.map (·.payload.val)).Nodup) (on : cs ≠ [] → l.spray.isSome)
    (listed : Listed l) : l' = { l with spray := l'.spray } ∧ l'.spray.isSome = l.spray.isSome ∧ Listed l' ∧ memoryAt l'.spray 0 = memoryAt l.spray 0 ∧
      (∀ f, flowed l'.spray f = flowed l.spray f) ∧ (∀ p, Archived l'.spray p → Archived l.spray p) ∧ (∀ c ∈ cs, picked l'.spray c.payload.val = some c) ∧
      ∀ q, q ∉ cs.map (·.payload.val) → picked l'.spray q = picked l.spray q := by
  induction C with
  | nil l => exact ⟨rfl, rfl, listed, rfl, fun _ => rfl, fun _ => id, nofun, fun _ _ => rfl⟩
  | @cons c cs l l₁ l' one more ih =>
    obtain ⟨sp, rfl, some', memory, flows, does⟩ := one
    obtain ⟨inv, log, now⟩ := does listed
    rw [List.map_cons, List.nodup_cons] at once
    have on' := on (List.cons_ne_nil _ _)
    obtain ⟨frame, some₂, inv₂, memory₂, flows₂, log₂, new, old⟩ := ih once.2 (fun _ => some'.trans on') inv
    refine ⟨by rw [frame], some₂.trans some', inv₂, memory₂.trans memory, fun f => (flows₂ f).trans (flows f), fun p hit => log p (log₂ p hit), fun d mem => ?_, fun q out => ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · rw [old _ once.1]; exact (now _).trans (ite_eq_left ⟨rfl, on'⟩)
      · exact new d mem
    · rw [List.map_cons, List.mem_cons, not_or] at out
      rw [old q out.2]; exact (now q).trans (ite_eq_right fun h => out.1 h.1)

/-- What the packets and events leave, if the worker has none of the packets. -/
theorem Enters.view {x y : Seat} (E : Enters m fs x y) (once : (fs.map (·.packet.id.val)).Nodup) (new : ∀ f ∈ fs, packets x.state f.packet.id.val = none)
    (stored : Stored x.state) : y.state = { x.state with packets := y.state.packets } ∧ Stored y.state ∧ (∀ q, saved y.state.packets q = saved x.state.packets q) ∧
      (∀ f ∈ fs, packets y.state f.packet.id.val = some ⟨f.packet, none, ⟨0, false⟩⟩) ∧
      (∀ q, q ∉ fs.map (·.packet.id.val) → packets y.state q = packets x.state q) ∧
      (∀ e, e ∈ y.events ↔ e ∈ fs.map (Mail.shown m) ∨ e ∈ x.events) ∧
      (CanonicalPending x.events → ((fs.map (Mail.shown m)).map Event.key).Nodup → (∀ e ∈ fs.map (Mail.shown m), ∀ e' ∈ x.events, e.key ≠ e'.key) → CanonicalPending y.events) := by
  induction E with
  | nil x => exact ⟨rfl, stored, fun _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, fun e => by simp, fun h _ _ => h⟩
  | @cons f fs x l y one more ih =>
    obtain ⟨ps, rfl, does⟩ := one
    obtain ⟨inv, now, lengths⟩ := does stored
    have now : ∀ q, packets { x.state with packets := ps } q = _ := now
    rw [List.map_cons, List.nodup_cons] at once
    obtain ⟨frame, inv₂, lengths₂, new₂, old, events, order⟩ := ih once.2 (fun h mem => (now _).trans (by
      rw [ite_eq_right]; · exact new h (List.mem_cons_of_mem _ mem)
      exact fun eq => once.1 (List.mem_map.mpr ⟨h, mem, eq.1⟩))) inv
    refine ⟨by rw [frame], inv₂, fun q => (lengths₂ q).trans (lengths q), fun h mem => ?_, fun q out => ?_, fun e => ?_, fun canon keys apart => ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · rw [old _ once.1]; exact (now _).trans (ite_eq_left ⟨rfl, new h List.mem_cons_self⟩)
      · exact new₂ h mem
    · rw [List.map_cons, List.mem_cons, not_or] at out
      rw [old q out.2]; exact (now q).trans (ite_eq_right fun h => out.1 h.1)
    · rw [events, mem_insertEvents_iff]
      simp only [List.map_cons, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · rw [List.map_cons, List.map_cons, List.nodup_cons] at keys
      refine order (canonicalPending_insertEvents _ _ canon (List.pairwise_singleton ..) fun c mem e there => ?_) keys.2 fun e mem e' there => ?_
      · cases List.mem_singleton.mp mem
        exact apart _ List.mem_cons_self e there
      · rcases (mem_insertEvents_iff ..).mp there with h | h
        · cases List.mem_singleton.mp h
          exact fun eq => keys.1 (eq ▸ List.mem_map_of_mem mem)
        · exact apart e (List.mem_cons_of_mem _ mem) e' h

open Classical in
/-- **Merging messages for one LP.** -/
theorem Whole.merge {y : Seat} (W : Whole m left pin o g es (fs ++ rest) x) (S : Settled left g es) (member : n ∈ g.image.nodes.val)
    (ids : ∀ k ∈ g.image.nodes.val, k ≠ n → k.id ≠ n.id) (own : ∀ f ∈ fs, f.event.target = n.id) (merge : Joins m fs (x n) y) :
    Whole m left pin o g es rest (Function.update x n y) := by
  obtain ⟨cs, l, perm, chosen, enters⟩ := merge
  have P := W.part n member
  have inside : ∀ {f}, f ∈ fs → f ∈ fs ++ rest := List.mem_append_left _
  obtain ⟨once, two, three⟩ := List.nodup_append.mp (by have := W.flies.1; rwa [List.map_append] at this)
  have named : ∀ f ∈ fs, f.packet.id.val = f.event.payload.val := fun f mem => by
    obtain ⟨_, _, z, there, eq, _⟩ := W.flies.2 f (inside mem)
    unfold SwitchArm.packets StoreProof.specOf at there
    obtain ⟨r, i, rfl⟩ := Option.map_eq_some_iff.mp there
    rw [← eq]; exact StoreProof.packet_store_ops.keys _ P.store _ r i
  have names : fs.map (·.packet.id.val) = fs.map (·.event.payload.val) := List.map_congr_left named
  have single : (fs.map (·.event.payload.val)).Nodup := by
    refine List.Nodup.map_on (fun f mem f' mem' eq => ?_) (.of_map _ once)
    have := S.one _ _ _ (W.way (inside mem)) (eq ▸ W.way (inside mem'))
    exact List.inj_on_of_nodup_map once mem mem' (Place.way.inj this)
  have lacks : ∀ f ∈ fs, packets (x n).state f.event.payload.val = none := fun f mem => W.absent S (inside mem) member (own f mem)
  have choice : ∀ f ∈ fs, ∀ c, f.choice = some c → c.payload.val = f.event.payload.val ∧ g.spray.isSome := fun f mem c eq => by
    obtain ⟨_, _, z, _, _, _, eq'⟩ := W.flies.2 f (inside mem)
    exact picked_key P.sprays.store (eq'.symm.trans eq)
  have listed : ∀ c, c ∈ cs ↔ ∃ f ∈ fs, f.choice = some c := fun c => by rw [perm.mem_iff, List.mem_filterMap]
  have singles : (cs.map (·.payload.val)).Nodup := by
    rw [(perm.map _).nodup_iff]
    have sub : ((fs.filterMap Mail.choice).map (·.payload.val)).Sublist (fs.map (·.event.payload.val)) := by
      clear * - choice
      induction fs with
      | nil => exact .refl _
      | cons f fs ih =>
        have ih := ih fun f mem => choice f (List.mem_cons_of_mem _ mem)
        cases h : f.choice with
        | none => rw [List.filterMap_cons_none h]; exact ih.cons _
        | some c => rw [List.filterMap_cons_some h, List.map_cons, List.map_cons, (choice f List.mem_cons_self c h).1]; exact ih.cons_cons _
    exact sub.nodup single
  obtain ⟨frame, some', inv, memory, flows, log, new, old⟩ := chosen.view singles (fun some' => by
    obtain ⟨c, mem⟩ := List.exists_mem_of_ne_nil _ some'
    obtain ⟨f, mem, eq⟩ := (listed c).mp mem
    rw [P.sprays.both]; exact (choice f mem c eq).2) P.sprays.lstore
  have packs : packets l = packets (x n).state := by rw [frame]
  obtain ⟨frame₂, inv₂, lengths, enter, stay, events, order⟩ := enters.view (names ▸ single) (fun f mem => by
    change packets l _ = none; rw [packs, named f mem]; exact lacks f mem) (by unfold Stored; rw [frame]; exact P.lstore)
  rw [names] at stay
  change ∀ q, _ → packets y.state q = packets l q at stay
  rw [packs] at stay
  have keep : ∀ q z, packets (x n).state q = some z → packets y.state q = some z := fun q z h => by
    rw [stay q]; · exact h
    intro in'; obtain ⟨f, mem, rfl⟩ := List.mem_map.mp in'
    rw [lacks f mem] at h; cases h
  have cases' : ∀ q, (∃ f ∈ fs, f.event.payload.val = q ∧ packets y.state q = some ⟨f.packet, none, ⟨0, false⟩⟩) ∨
      (∀ f ∈ fs, f.event.payload.val ≠ q) ∧ packets y.state q = packets (x n).state q := fun q => by
    by_cases in' : q ∈ fs.map (·.event.payload.val)
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp in'
      exact .inl ⟨f, mem, rfl, named f mem ▸ enter f mem⟩
    · exact .inr ⟨fun f mem eq => in' (List.mem_map.mpr ⟨f, mem, eq⟩), stay q in'⟩
  have apart (q) (out : ∀ f ∈ fs, f.event.payload.val ≠ q) :
      picked l.spray q = picked (x n).state.spray q := by
    apply old
    intro in'; obtain ⟨c', mem'', eq⟩ := List.mem_map.mp in'
    obtain ⟨f', inside', eq'⟩ := (listed c').mp mem''
    exact out f' inside' ((choice f' inside' c' eq').1.symm.trans eq)
  have fresh (f) (mem' : f ∈ fs) :
      picked l.spray f.event.payload.val = picked g.spray f.event.payload.val := by
    obtain ⟨_, _, _, _, _, _, exact'⟩ := W.flies.2 f (inside mem')
    rw [← exact']
    cases c : f.choice with
    | some c' => rw [← (choice f mem' c' c).1]; exact new c' ((listed c').mpr ⟨f, mem', c⟩)
    | none =>
      rw [old, (P.sprays.same _).absent (lacks f mem')]
      intro in'; obtain ⟨c', mem'', eq⟩ := List.mem_map.mp in'
      obtain ⟨f', inside', eq'⟩ := (listed c').mp mem''
      have := List.inj_on_of_nodup_map single inside' mem' ((choice f' inside' c' eq').1.symm.trans eq)
      rw [this, c] at eq'; cases eq'
  have full : y.state = { (x n).state with packets := y.state.packets, spray := l.spray } := by
    rw [frame₂]; change { l with packets := _ } = _; rw [frame]
  have fewer : ∀ {e}, e ∉ (fs ++ rest).map (Mail.shown m) → e ∉ rest.map (Mail.shown m) := fun out mem => out (by rw [List.map_append]; exact List.mem_append_right _ mem)
  have hereWider : ∀ {k q t}, Here m (pin k) (fs ++ rest) k q t → Here m (pin k) rest k q t := fun {k q t} h => by
    cases t with
    | line => exact h
    | left => exact h
    | way e => exact ⟨h.1, fewer h.2⟩
  refine ⟨fun k mem => ?_, fun k mem host => ?_, fun k mem => ?_, fun k mem => ?_, fun k mem q => ?_, fun k mem q idle => ?_, fun k mem e there brings => ?_, fun k mem q is => ?_, ⟨two, fun f mem => W.flies.2 f (List.mem_append_right _ mem)⟩, ?_, fun k mem q earlier => ?_, W.unowned⟩
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self]
      rw [full]
      refine { P with
        sprays := ⟨some'.trans P.sprays.both, P.sprays.store, inv, P.sprays.lack, fun q => ?_, fun f h => (flows f).trans (P.sprays.flows f h),
          fun q hit => P.sprays.archive q (log q hit), memory.trans P.sprays.memory⟩
        lstore := inv₂
        bare := fun q => (lengths q).trans ((congrArg (saved · q) (show l.packets = (x k).state.packets by rw [frame])).trans (P.bare q))
        held := fun q => ⟨fun z h => ?_, fun w => ?_⟩
        rests := fun q mem => (P.rests q mem).imp fun z h => ⟨keep q z h.1, h.2⟩ }
      · change Tracks g.image q (packets y.state q) (picked l.spray q) (picked g.spray q)
        rcases cases' q with ⟨f, mem', rfl, at'⟩ | ⟨out, same⟩
        · exact .inl (by rw [at', ite_eq_right (by simp), fresh f mem'])
        · rw [same, apart q out]; exact P.sprays.same q
      · change packets y.state q = some z at h
        rcases cases' q with ⟨f, mem', rfl, at'⟩ | ⟨_, same⟩
        · cases at'.symm.trans h
          obtain ⟨_, _, z, there, eq, alive, _⟩ := W.flies.2 f (inside mem')
          exact ⟨z, there, ⟨fun no => absurd rfl no, Nat.zero_le _, fun _ => ⟨eq, alive⟩⟩⟩
        · exact (P.held q).copy z (same.symm.trans h)
      · obtain ⟨a, b, one, two, more⟩ := (P.held q).waits w
        exact ⟨a, b, one, keep q b two, more⟩
    · rw [Function.update_of_ne eq]; exact W.part k mem
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self, full]; exact W.seated k mem host
    · rw [Function.update_of_ne eq]; exact W.seated k mem host
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self, full]; exact W.clean k mem
    · rw [Function.update_of_ne eq]; exact W.clean k mem
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self]
      change ∀ e, e ∈ y.events ↔ _ ∨ e ∈ (x k).events at events
      change CanonicalPending (x k).events → _ at order
      rw [W.events k mem] at events order
      have sub : ∀ e ∈ fs.map (Mail.shown m), e ∈ es := fun e in' => by
        obtain ⟨f, mem, rfl⟩ := List.mem_map.mp in'; exact (W.flies.2 f (inside mem)).1
      refine same_events (order (S.order.filter _) ?_ fun e mem e' mem' eq => ?_) (S.order.filter _) fun e => ?_
      · exact once.map_on fun e mem e' mem' eq => event_eq_of_canonical_key_eq _ S.order (sub e mem) (sub e' mem') eq
      · have inside' := List.mem_filter.mp mem'
        have := event_eq_of_canonical_key_eq _ S.order (sub e mem) inside'.1 eq
        subst this
        have := inside'.2; simp only [decide_eq_true_eq, List.map_append, List.mem_append, not_or] at this
        exact this.2.1 mem
      · rw [events]
        simp only [here, List.mem_filter, decide_eq_true_eq, List.map_append, List.mem_append, not_or]
        constructor
        · rintro (mem | ⟨pending, target, _, out⟩)
          · refine ⟨sub e mem, ?_, fun mem' => three _ mem _ mem' rfl⟩
            obtain ⟨f, inside', rfl⟩ := List.mem_map.mp mem; exact congrArg UScalar.val (own f inside')
          · exact ⟨pending, target, out⟩
        · rintro ⟨pending, target, out⟩
          by_cases mem : e ∈ fs.map (Mail.shown m)
          · exact .inl mem
          · exact .inr ⟨pending, target, mem, out⟩
    · rw [Function.update_of_ne eq, W.events k mem]
      refine List.filter_congr fun e _ => ?_
      simp only [List.map_append, List.mem_append, not_or, decide_eq_decide]
      refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun in' => ?_, h.2⟩⟩
      obtain ⟨f, mem', rfl⟩ := List.mem_map.mp in'
      exact ids k mem eq (UScalar.eq_of_val_eq (h.1.symm.trans (congrArg UScalar.val (own f mem'))))
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self, ← W.counts k mem q]
      rcases cases' q with ⟨f, mem', rfl, at'⟩ | ⟨_, same⟩
      · rw [at', lacks f mem']; rfl
      · rw [same]
    · rw [Function.update_of_ne eq]; exact W.counts k mem q
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self] at idle
      rcases cases' q with ⟨f, mem', rfl, _⟩ | ⟨_, same⟩
      · exact ⟨_, W.way (inside mem'), congrArg UScalar.val (own f mem'), fun in' => three _ (List.mem_map_of_mem mem') _ in' rfl⟩
      · obtain ⟨z, at', zero⟩ := idle
        obtain ⟨t, is, h⟩ := W.reason k mem q ⟨z, same.symm.trans at', zero⟩
        exact ⟨t, is, hereWider h⟩
    · rw [Function.update_of_ne eq] at idle
      obtain ⟨t, is, h⟩ := W.reason k mem q idle
      exact ⟨t, is, hereWider h⟩
  · by_cases eq : k = n
    · subst eq; rw [Function.update_self] at there ⊢
      rcases (events e).mp there with new' | old'
      · obtain ⟨f, mem', rfl⟩ := List.mem_map.mp new'
        have := enter f mem'
        rw [named f mem'] at this
        exact fun no => nomatch this.symm.trans no
      · obtain ⟨z, at'⟩ := Option.ne_none_iff_exists'.mp (W.brought k mem e old' brings)
        exact fun no => nomatch (keep _ z at').symm.trans no
    · rw [Function.update_of_ne eq] at there ⊢; exact W.brought k mem e there brings
  · obtain ⟨one, two, z, at', same⟩ := W.pins k mem q is
    refine ⟨one, two, z, ?_, same⟩
    by_cases eq : k = n
    · subst eq; rw [Function.update_self]; exact keep q z at'
    · rw [Function.update_of_ne eq]; exact at'
  · obtain ⟨all, all', one, two, three, four⟩ := W.books
    refine ⟨all, all', one, two, three, fun k mem => ?_⟩
    by_cases eq : k = n
    · subst eq; rw [Function.update_self]
      exact (four k mem).frame rfl (by rw [full]; rfl)
    · rw [Function.update_of_ne eq]; exact four k mem
  · by_cases eq : k = n
    · subst eq
      rw [Function.update_self, full] at earlier
      change Earlier g.spray l.spray q at earlier
      unfold Earlier at earlier
      rcases cases' q with ⟨f, mem', rfl, _⟩ | ⟨out, _⟩
      · exact (earlier.2 (fresh f mem')).elim
      · rw [apart q out] at earlier
        exact W.earlier k mem q earlier
    · rw [Function.update_of_ne eq] at earlier
      exact W.earlier k mem q earlier

end RoundProof
