import Proof.Local.Access
import Proof.Words
import Proof.Dispatch.Route
import Proof.Dispatch.Target

/-! # The serial engine installs a record, a worker puts it into its outbox

In both calls the record leaves the table of the LP that sends. The call on `g` installs it at the next LP, so it is on its way from
now on. The call on `k` puts it into an outbox. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

/-! ## One more record on its way -/

/-- `F` with the record `r`. -/
def more (F : Moving) (r : hpcc.HpccPacketInt) : Moving := fun p => if p = r.payload.val then some r else F p

/-! ### The port of a record

The place of a record under way is the port at which its packet will leave. The serial engine looks for it when the packet is sent, and the
worker when the record arrives. In between other calls run, and they keep the links of all ports. -/

/-- Without spraying, the route of a packet is that of its flow. -/
theorem route_same {x g : State} {packet : Packet} {t : event.NodeId} (net : x.image = g.image) (plain : g.image.spray = none) :
    scalar.TransitionState.packet_egress_link x packet t = scalar.TransitionState.packet_egress_link g packet t := by
  unfold scalar.TransitionState.packet_egress_link scalar.TransitionState.flow scalar.TransitionState.spray_decoded_path
  simp only [net, plain]

theorem egress_links {v v' : alloc.vec.Vec image.SwitchQueueState} (alike : v'.val.map (·.egress_link) = v.val.map (·.egress_link)) (link : event.LinkId) (i : Usize) :
    Follow (Calls Eq) (scalar.egress_slot_loop (alloc.vec.Vec.deref v) link i) (scalar.egress_slot_loop (alloc.vec.Vec.deref v') link i) := by
  have size : Slice.len (alloc.vec.Vec.deref v') = Slice.len (alloc.vec.Vec.deref v) := by
    have := congrArg List.length alike
    exact UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.deref, Slice.from_val] using this)
  have step (i : Usize) : Follow (Calls fun q y => ∃ l a b c d e f h a' b' c' d' e' f' h', q = ⟨l, a, b, c, d, e, f, h⟩ ∧ y = ⟨l, a', b', c', d', e', f', h'⟩)
      (Slice.index_usize (alloc.vec.Vec.deref v) i) (Slice.index_usize (alloc.vec.Vec.deref v') i) := by
    rintro q x -
    have here : v.val[i.val]? = some q := by simpa [alloc.vec.Vec.deref, Slice.from_val] using slice_get x
    have here' := congrArg (·[i.val]?) alike
    simp only [List.getElem?_map, here, Option.map_some] at here'
    obtain ⟨y, at', eq⟩ := Option.map_eq_some_iff.mp here'
    refine ⟨y, ?_, by rcases q with ⟨_, _, _, _, _, _, _, _⟩; rcases y with ⟨_, _, _, _, _, _, _, _⟩; cases eq; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩⟩
    have : (alloc.vec.Vec.deref v').val[i.val]? = some y := by simpa [alloc.vec.Vec.deref, Slice.from_val] using at'
    unfold Slice.index_usize
    generalize alloc.vec.Vec.deref v' = w at this ⊢
    have : w[i]? = _ := this
    rw [this]
  refine scalar.egress_slot_loop.fixpoint_induct (alloc.vec.Vec.deref v) link (fun f => ∀ i, Follow (Calls Eq) (f i) (scalar.egress_slot_loop (alloc.vec.Vec.deref v') link i)) Follow.loop₁ (fun f ih i => ?_) i
  rw [scalar.egress_slot_loop, size]
  walk

/-- The port `c` of a switch `t` with the port links `ls` at which `packet` leaves it: every state of the run finds this port. A run with HPCC has no spraying. -/
def Outlet (net : image.SimulationImage) (ls : List (Option event.LinkId)) (t : Node) (packet : Packet) (c : Nat) : Prop :=
  net.spray = none → ∃ link, (∀ x : State, x.image = net → scalar.TransitionState.packet_egress_link x packet t.id = ok (.Ok (some link))) ∧
    (∀ v : alloc.vec.Vec image.SwitchQueueState, v.val.map (·.egress_link) = ls → ∃ slot, scalar.egress_slot (alloc.vec.Vec.deref v) link = ok slot ∧ slot.val = c) ∧ c < ls.length

/-- `W'` are the records `W` and the record `r`, which is on its way to `t`. No other record of this packet was on its way to the same table. -/
inductive Posts (net : image.SimulationImage) (W : Way) (t : Node) (packet : Packet) (r : hpcc.HpccPacketInt) : Way → Prop
  | host : t.kind = .Host → W.host (home t).val r.payload.val = none →
      Posts net W t packet r ⟨fun i => if i = (home t).val then more (W.host i) r else W.host i, W.port⟩
  | switch {c} : t.kind = .Switch → Outlet net (W.port (home t).val).links t packet c → W.port (home t).val c r.payload.val = none →
      Posts net W t packet r ⟨W.host, fun i => ⟨fun d => if i = (home t).val ∧ d = c then more (W.port i d) r else W.port i d, (W.port i).links⟩⟩

section away
variable {hs hs' : scalar.HostStore} {i : Usize}

/-- The thin store does not see a record that goes on its way. -/
theorem HostRows.away {F F' : Nat → Moving} {s v : image.HostState} {j b} (H : HostRows F hs hs') (E : HostArm.Entered hs i s j b) (other : ∀ m, m ≠ i.val → F' m = F m)
    (unseen : { v with pfc := thinLink (F' i.val) v.pfc } = { s with pfc := thinLink (F i.val) s.pfc }) (full : Full (F' i.val) (linkRecords v.pfc)) : HostRows F' (b (some (v, j))) hs' := by
  refine ⟨?_, fun m u here => ?_, by rw [H.indices, E.indexed]; obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.index; rw [← eq]; exact (List.set_getElem_self fits).symm, by rw [E.formed, H.tabled]⟩
  · rw [E.stored, H.rows]
    apply List.ext_getElem?
    intro m
    have inside := (List.getElem?_eq_some_iff.mp E.state).1
    by_cases h : i.val = m
    · subst h
      rw [List.getElem?_mapIdx, List.getElem?_mapIdx, List.getElem?_set, ite_eq_left rfl, ite_eq_left inside, E.state]
      exact congrArg some unseen.symm
    · simp [h, other m (Ne.symm h)]
  · rw [E.stored, List.getElem?_set] at here
    split at here
    · rename_i h; subst h
      split at here
      · cases here; exact full
      · cases here
    · rename_i h
      rw [other m (Ne.symm h)]; exact H.full m u here

theorem Queues.away {F F' : PortSet} {v w : alloc.vec.Vec image.SwitchQueueState} {q a : image.SwitchQueueState} {v'} {c : Nat} (Q : Queues F v v') (here : v.val[c]? = some q) (put : w.val = v.val.set c a)
    (other : ∀ m, m ≠ c → F' m = F m) (same' : F'.links = F.links) (unseen : { a with pfc := thinControl (F' c) a.pfc } = { q with pfc := thinControl (F c) q.pfc }) (full : Full (F' c) (portRecords a.pfc)) : Queues F' w v' := by
  refine ⟨?_, by rw [put, same', ← Q.links]; exact set_links here (congrArg (·.egress_link) unseen), fun m u at' => ?_⟩
  · rw [put, Q.rows]
    apply List.ext_getElem?
    intro m
    have inside := (List.getElem?_eq_some_iff.mp here).1
    by_cases h : c = m
    · subst h
      rw [List.getElem?_mapIdx, List.getElem?_mapIdx, List.getElem?_set, ite_eq_left rfl, ite_eq_left inside, here]
      exact congrArg some unseen.symm
    · simp [h, other m (Ne.symm h)]
  · rw [put, List.getElem?_set] at at'
    split at at'
    · rename_i h; subst h
      split at at'
      · cases at'; exact full
      · cases at'
    · rename_i h
      rw [other m (Ne.symm h)]; exact Q.full m u at'

theorem Switches.away {F F' : Nat → PortSet} {v w : alloc.vec.Vec image.SwitchState} {s : image.SwitchState} {v'} {i : Nat} {q} (S : Switches F v v') (here : v.val[i]? = some s) (put : w.val = v.val.set i { s with queues := q })
    (other : ∀ m, m ≠ i → F' m = F m) (Q : ∀ u, Queues (F i) s.queues u → Queues (F' i) q u) : Switches F' w v' := by
  refine ⟨by rw [put]; simp [S.size], fun m x x' at' here' => ?_⟩
  rw [put, List.getElem?_set] at at'
  split at at'
  · rename_i h; subst h
    split at at' <;> cases at'
    obtain ⟨u, rfl, one⟩ := S.rows _ _ _ here here'
    exact ⟨u, rfl, Q u one⟩
  · rename_i h
    rw [other m (Ne.symm h)]; exact S.rows m x x' at' here'

end away

variable {W : Way} {g k g' : State} {n : Node}

/-- A stored record is new, so none for its packet was on its way. -/
theorem none_due {F : Moving} {t t' : Telemetry} {r} (f : Full F t.val) (run : hpcc.live_int_insert t r = ok (true, t')) : F r.payload.val = none := by
  have run := insert_run f.sorted run
  simp only [ite_true] at run
  cases h : F r.payload.val with
  | none => rfl
  | some e => obtain ⟨mem, eq⟩ := f.has _ _ h; exact absurd eq (run.1 _ mem)

/-- **The serial engine installs a record at once.** The record is on its way then, and `k` stays as it is. -/
theorem install_ahead {t : Node} {packet : Packet} {rec : hpcc.HpccPacketInt} (A : Ahead W g k) (whole : g.local_node = none)
    (run : scalar.TransitionState.install_hpcc_int_at g t packet rec = ok (.Ok (), g')) :
    ∃ W', Posts g.image W t packet rec W' ∧ Beside W' g.image g' k := by
  unfold scalar.TransitionState.install_hpcc_int_at at run
  obtain ⟨r, place, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, whole, scalar.state_slot, lift, bind_ok] at place
  cases same place
  obtain ⟨cf, again, run⟩ := bound run
  cases same again
  dsimp only at run
  cases kind : t.kind with
  | Host =>
    rw [kind] at run; dsimp only at run
    obtain ⟨⟨o, back⟩, enter, run⟩ := bound run
    cases o with
    | none => obtain ⟨_, _, run⟩ := bound run; simp at run
    | some pair =>
    obtain ⟨s, i⟩ := pair
    have E := HostArm.entered enter
    have full := A.hosts.full _ _ E.state
    obtain ⟨⟨o, put⟩, lend, run⟩ := bound run
    unfold image.HostState.hpcc_state_mut at lend
    obtain ⟨base, pfc, rfl⟩ := host_link s
    cases pfc with
    | none => cases same lend; simp at run
    | some l =>
    dsimp only at lend
    obtain ⟨z, lend', lend⟩ := bound lend
    obtain ⟨_, _, P⟩ := purse_follow (F := W.host (home t).val) full z lend' trivial
    have done : ∀ {l' : image.HostPfcState} {u v : Telemetry}, hpcc.live_int_insert u rec = ok (true, v) → Full (W.host (home t).val) u.val →
        (∀ F', thin F' v = thin (W.host (home t).val) u → thinPfc F' l' = thinPfc (W.host (home t).val) l) → records l'.extra = v.val →
        g' = { g with hosts := back (some ({ base with pfc := some l' }, i)) } →
        ∃ W', Posts g.image W t packet rec W' ∧ Beside W' g.image g' k := fun {l' u v} insert f thins has eq => by
      subst eq
      obtain ⟨gone, S⟩ := insert_away (F' := more (W.host (home t).val) rec) f insert fun _ => rfl
      refine ⟨_, .host kind (none_due f insert), ⟨?_, A.switches, A.rest⟩, whole, rfl⟩
      refine A.hosts.away E (fun m ne => ite_eq_right ne) ?_ ?_
      · dsimp only; rw [ite_eq_left rfl]
        exact congrArg (fun l => { base with pfc := l }) (congrArg some (thins _ gone))
      · dsimp only [linkRecords]; rw [ite_eq_left rfl, has]; exact S
    cases P with
    | bare => cases same lend; simp at run
    | alone f =>
      cases same lend
      obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
      cases b with
      | false => simp at run
      | true =>
      cases same run
      exact done insert f (fun F' eq => by simp only [thinPfc, thinExtra, thinHpcc, eq]) rfl rfl
    | credit f =>
      cases same lend
      obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
      cases b with
      | false => simp at run
      | true =>
      cases same run
      exact done insert f (fun F' eq => by simp only [thinPfc, thinExtra, thinHpcc, eq]) rfl rfl
  | Switch =>
    rw [kind] at run; dsimp only at run
    obtain ⟨r, route, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok link =>
    obtain ⟨link, rfl⟩ : ∃ e, link = some e := by
      cases link with
      | some e => exact ⟨e, rfl⟩
      | none =>
        obtain ⟨cf, again, run⟩ := bound run
        cases same again
        obtain ⟨_, _, run⟩ := bound run
        obtain ⟨_, search, run⟩ := bound run
        cases same search
        rw [ite_eq_left (le_refl _)] at run
        cases (Prod.mk.inj (same run)).1
    obtain ⟨cf, again, run⟩ := bound run
    cases same again
    dsimp only at run
    obtain ⟨⟨s, back⟩, enter, run⟩ := bound run
    obtain ⟨here, wrote⟩ := mut_get enter
    obtain ⟨c, search, run⟩ := bound run
    split at run
    · simp at run
    rename_i inside
    obtain ⟨⟨q, putQ⟩, enterQ, run⟩ := bound run
    obtain ⟨hereQ, wroteQ⟩ := mut_get enterQ
    obtain ⟨⟨o, put⟩, lend, run⟩ := bound run
    obtain ⟨qs, _, Q⟩ := A.switches.at' here
    have full := (Q.at' hereQ).2
    obtain ⟨_, _, P⟩ := till_follow (F := W.port (home t).val c.val) full _ lend trivial
    have port : Outlet g.image (W.port (home t).val).links t packet c.val := fun plain => by
      refine ⟨link, fun x net => (route_same net plain).trans route, fun v alike => ?_, ?_⟩
      · obtain ⟨_, found, rfl⟩ := egress_links (v := s.queues) (alike.trans Q.links.symm) link 0#usize _ search trivial
        exact ⟨_, found, rfl⟩
      · rw [← Q.links, List.length_map]; exact (List.getElem?_eq_some_iff.mp hereQ).1
    have done : ∀ {a : image.SwitchQueueState} {u v : Telemetry}, hpcc.live_int_insert u rec = ok (true, v) → Full (W.port (home t).val c.val) u.val →
        (∀ F', thin F' v = thin (W.port (home t).val c.val) u → { a with pfc := thinControl F' a.pfc } = { q with pfc := thinControl (W.port (home t).val c.val) q.pfc }) → portRecords a.pfc = v.val →
        g' = { g with switch_states := back { s with queues := putQ a } } →
        ∃ W', Posts g.image W t packet rec W' ∧ Beside W' g.image g' k := fun {a u v} insert f thins has eq => by
      subst eq
      obtain ⟨gone, S⟩ := insert_away (F' := more (W.port (home t).val c.val) rec) f insert fun _ => rfl
      refine ⟨_, .switch (c := c.val) kind port (none_due f insert), ⟨A.hosts, ?_, A.rest⟩, whole, rfl⟩
      refine A.switches.away here (wrote _) (fun m ne => congrArg (PortSet.mk · (W.port m).links) (funext fun d => ite_eq_right fun h => ne h.1)) fun u Q => ?_
      refine Q.away hereQ (wroteQ _) (fun m ne => ite_eq_right fun h => ne h.2) rfl ?_ ?_
      · dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩]; exact thins _ gone
      · dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩, has]; exact S
    cases P with
    | bare => simp at run
    | alone f =>
      obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
      cases b with
      | false => simp at run
      | true =>
      cases same run
      exact done insert f (fun F' eq => by simp only [thinControl, thinInt, eq]) rfl rfl
    | pause f =>
      obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
      cases b with
      | false => simp at run
      | true =>
      cases same run
      exact done insert f (fun F' eq => by simp only [thinControl, thinInt, eq]) rfl rfl
    | credit f =>
      obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
      cases b with
      | false => simp at run
      | true =>
      cases same run
      exact done insert f (fun F' eq => by simp only [thinControl, thinInt, eq]) rfl rfl
    | sack f =>
      obtain ⟨⟨b, v⟩, insert, run⟩ := bound run
      cases b with
      | false => simp at run
      | true =>
      cases same run
      exact done insert f (fun F' eq => by simp only [thinControl, Option.map_some, thinInt, eq]) rfl rfl

/-! ## The outbox -/

/-- What a call puts into the outbox: nothing, or the record of one packet, which is on its way to its target then. -/
inductive Mails (net : image.SimulationImage) (W : Way) : Way → List scalar.hpcc.OutboundHpccInt → Prop
  | none : Mails net W W []
  | one {t : Node} {m : scalar.hpcc.OutboundHpccInt} {W'} : t ∈ net.nodes.val → t.id = m.target → m.record.payload.val = m.packet.id.val → Posts net W t m.packet m.record W' → Mails net W W' [m]

/-- An outbox of its own, for one call. -/
abbrev fresh : alloc.vec.Vec scalar.hpcc.OutboundHpccInt := alloc.vec.Vec.new _

/-- What a call leaves that may send a record: the serial engine has no outbox, and `k` has one with what the call has sent. -/
@[reducible] def Mailed (W : Way) (net : image.SimulationImage) (x y : State × Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)) : Prop :=
  ∃ g' k' W' out, x = (g', .none) ∧ y = (k', some out) ∧ Beside W' net g' k' ∧ Mails net W W' out.val

/-- Each record in the outbox `o` is that of `packet`, and its target is the next LP `s`. -/
def Going (s : core.result.Result event.NodeId scalar.ExecutionError) (packet : Packet) (o : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)) : Prop :=
  ∀ v, o = some v → ∀ m ∈ v.val, s = .Ok m.target ∧ m.packet = packet
theorem Going.fresh {s packet} : Going s packet (some fresh) := by rintro _ ⟨⟩ m h; cases h

@[agree] theorem deliver_follow {t : event.NodeId} {packet rec net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) (named : rec.payload.val = packet.id.val) :
    Follow (Steps fun _ _ x y => Mailed W net x y ∧ Going (.Ok t) packet y.2)
      (scalar.TransitionState.deliver_hpcc_int g t packet rec none) (scalar.TransitionState.deliver_hpcc_int k t packet rec (some fresh)) := by
  subst same'
  rintro ⟨r, x, o⟩ one ⟨a, rfl⟩
  obtain ⟨v, push, _⟩ := Protocols.success (alloc.vec.Vec.push_spec fresh (⟨t, packet, rec⟩ : scalar.hpcc.OutboundHpccInt) (by simp [fresh]; scalar_tac))
  have two : scalar.TransitionState.deliver_hpcc_int k t packet rec (some fresh) = ok (.Ok (), k, some v) := by
    unfold scalar.TransitionState.deliver_hpcc_int; dsimp only
    rw [push]; exact bind_tc_ok _ _
  have is : v.val = [⟨t, packet, rec⟩] := by have := DispatchProof.Route.pushed push; simpa [fresh] using this
  unfold scalar.TransitionState.deliver_hpcc_int at one
  dsimp only at one
  obtain ⟨r, look, x⟩ := bound one
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at x
  | Ok d =>
  obtain ⟨cf, again, x⟩ := bound x
  cases same again
  obtain ⟨⟨r, z⟩, install, x⟩ := bound x
  cases same x
  obtain ⟨W', posts, B⟩ := install_ahead A whole install
  obtain ⟨mem, is'⟩ := DispatchProof.node_lookup (nodes := alloc.vec.Vec.deref g.image.nodes) look
  have mem : d ∈ g.image.nodes.val := by simpa [alloc.vec.Vec.deref, Slice.from_val] using mem
  refine ⟨_, two, _, _, rfl, rfl, ⟨_, _, W', _, rfl, rfl, B, ?_⟩, ?_⟩
  · rw [is]; exact .one mem is' named posts
  · rintro _ ⟨⟩ m h
    rw [is] at h; cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩

end LocalProof
