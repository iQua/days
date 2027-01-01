import Proof.Accept.Readers
import Proof.Dispatch.StartSpray

/-! # The checks of a sprayed image

`validate_spray_image` calls `switch_link` for each entry of a link table, `host_links` for each host, `seated` for each sprayed
flow and `choice` for each packet that is on its way. `Woven`, `Seated` and `Lively` follow from the results of these calls. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (Image Packet imagePath entryOf choices leads heldAt Placing Lively Sprayable sprays_iff found_packet slice_val)
open DispatchProof.Completion (bound same ways usesPaths Charted Decodable endsOf GoBackN)
open HostArm (sprays forward)
open SprayProof (decodedLinks HostsWired FatTreeWired RailWired u32_to_usize_val)
open validate.spray

variable {im : Image} {plan : spray.SprayImage}

/-- **`switch_link` accepted the entry `i` of a link table**, for the switches `a` and `b`. -/
def Linked (im : Image) (table : alloc.vec.Vec event.LinkId) (i a b : Nat) : Prop :=
  ∃ (id : event.LinkId) (x y : U64), table.val[i]? = some id ∧ x.val = a ∧ y.val = b ∧
    switch_link im.nodes.deref im.switch_states.deref im.links.deref id x y = ok (.Ok ())

/-- **The calls of `switch_link`** for the tables of a fat tree, and for those of rails. -/
def FabricTables (im : Image) (f : spray.SprayFabric) : Prop :=
  let a := f.param_a.val
  let b := f.param_b.val
  match f.kind with
  | .FatTree =>
    (∀ e < a, ∀ g < b, Linked im f.link_a (e * b + g) e (a + e / b * b + g)) ∧
    (∀ p < 2 * b, ∀ g < b, ∀ i < b, Linked im f.link_b ((p * b + g) * b + i) (a + p * b + g) (p * b + i)) ∧
    (∀ p < 2 * b, ∀ g < b, ∀ c < b, Linked im f.link_c ((p * b + g) * b + c) (a + p * b + g) (2 * a + g * b + c)) ∧
    ∀ g < b, ∀ c < b, ∀ p < 2 * b, Linked im f.link_d ((g * b + c) * (2 * b) + p) (2 * a + g * b + c) (a + p * b + g)
  | .Rail =>
    (∀ s < a, ∀ p < b, Linked im f.link_a (s * b + p) s (a + p)) ∧ ∀ p < b, ∀ d < a, Linked im f.link_b (p * a + d) (a + p) d

/-- The packet waits, is in service or is on a link. -/
def Underway (im : Image) (q : Packet) : Prop :=
  (∃ d ∈ im.nodes.val, ∃ w, (q.id.val, w) ∈ heldAt im d) ∨ ∃ e ∈ im.initial_events.val, e.kind = .RemoteArrival ∧ e.payload = q.id

/-- The checks of `validate_spray_image` and `validate_live_packet_choices`. -/
structure SprayRows (im : Image) (plan : spray.SprayImage) : Prop where
  tables : FabricTables im plan.fabric
  hosts : ∀ x ∈ im.host_states.val.zipIdx, ∃ slot : Usize, slot.val = x.2 ∧ ∃ n ∈ im.nodes.val, n.kind = .Host ∧ n.state_slot.val = slot.val ∧
      host_links im.nodes.deref im.switch_states.deref im.links.deref plan.fabric slot n.id x.1.egress_link = ok (.Ok ())
  flows : ∃ first, earliest im.initial_events.deref = ok first ∧ ∀ f ∈ plan.flows.val, ∃ empty gbn,
    validate_flow_spray_state plan.config plan.fabric f empty gbn first = ok true
  /-- In the adaptive case we also need the argument taken from the
      route of this very flow in validate_spray_image. -/
  adaptiveRoutes : plan.config.mode = .Adaptive → ∀ f ∈ im.flows.val, ∃ s gbn first,
    entryOf plan f.id = some s ∧
      validate_flow_spray_state plan.config plan.fabric s f.route.val.isEmpty gbn first = ok true
  /-- The check of the row of each Go-back-N pair got its flag. -/
  pairs : ∀ flow, GoBackN im flow → ∃ f empty first, plan.flows.val[(UScalar.cast .Usize flow).val]? = some f ∧
    validate_flow_spray_state plan.config plan.fabric f empty true first = ok true
  seats : ∀ f ∈ im.flows.val, ∀ s, entryOf plan f.id = some s → usesPaths s = true → ∃ a ∈ im.nodes.val, ∃ b ∈ im.nodes.val,
    a.id = f.source ∧ b.id = f.target ∧
      seated plan.fabric s a.state_slot b.state_slot f.route.deref f.reverse_route.deref = ok (.Ok ())
  sorted : packet_choices_sorted plan.packet_choices.deref = ok true
  chosen : ∀ q ∈ im.initial_packets.val, Underway im q → ∃ b, choice plan q = ok (.Ok b)
  listed : ∀ c ∈ plan.packet_choices.val, ∃ q ∈ im.initial_packets.val, q.id = c.payload ∧ Underway im q ∧ choice plan q = ok (.Ok true)

/-! ## The links of the tables -/

theorem switch_found (placing : Placing im) {id : event.NodeId} {s : U64}
    (run : switch_of im.nodes.deref im.switch_states.deref id = ok (some s)) : Completion.placeOf im id = some (.switch s.val) := by
  unfold switch_of at run
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at run
  | some n =>
    obtain ⟨mem, eq⟩ := indexed _ _ _ _ _ look
    rw [slice_val] at mem
    have number : n.id = id := of_decide_eq_true (same eq)
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok] at run
    unfold Completion.placeOf
    rw [← number, placing.at' mem]
    cases kind : n.kind with
    | Host => simp [kind] at run
    | Switch =>
      simp only [kind, lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get] at run
      have cast : (UScalar.cast .Usize n.state_slot : Usize).val = n.state_slot.val := u32_to_usize_val _
      simp only [Slice.getElem?_Usize_eq, slice_val, cast] at run
      cases at' : im.switch_states.val[n.state_slot.val]? with
      | none => simp [at', core.option.Option.map] at run
      | some z =>
        simp only [at', core.option.Option.map, 
          switch_of.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2SwitchStateU64.call_once] at run
        obtain ⟨_, eq, run⟩ := bound run
        cases same eq
        rw [Option.bind_eq_bind, Option.bind_some, kind]
        simp only [at', Option.map_some]
        exact congrArg (fun s : U64 => some (RailSpec.Node.switch s.val)) (Option.some.inj (same run))

theorem is_switch_true {o : Option U64} {s : U64} (run : is_switch o s = ok true) : o = some s := by
  unfold is_switch at run
  cases o with
  | none => simp at run
  | some z => simpa using run

theorem link_found (numbered : validate.structure.link_ids im.links.deref = ok (.Ok ())) {id : event.LinkId} {k : image.LinkDescriptor}
    (run : link_of im.links.deref id = ok (some k)) : im.links.val[id.val]? = some k ∧ k.id = id := by
  unfold link_of at run
  obtain ⟨mem, eq⟩ := indexed _ _ _ _ _ run
  have number : k.id = id := of_decide_eq_true (same eq)
  rw [slice_val] at mem
  obtain ⟨i, inside, at'⟩ := List.getElem_of_mem mem
  have := DispatchProof.link_ids_dense numbered i (by simpa [slice_val] using inside)
  simp only [slice_val, at', number] at this
  exact ⟨by rw [this, List.getElem?_eq_getElem inside, at'], number⟩

/-- The two ends of a link whose ends have the places `a` and `b`. -/
theorem ends_of {id : event.LinkId} {k : image.LinkDescriptor} {a b : RailSpec.Node} (at' : im.links.val[id.val]? = some k) (own : k.id = id)
    (one : Completion.placeOf im k.source = some a) (two : Completion.placeOf im k.target = some b) : endsOf im id = (a, b) := by
  simp [endsOf, at', own, one, two]

theorem Linked.joins (placing : Placing im) (numbered : validate.structure.link_ids im.links.deref = ok (.Ok ()))
    {table : alloc.vec.Vec event.LinkId} {i a b : Nat} (linked : Linked im table i a b) : SprayProof.Joins (endsOf im) table i (.switch a, .switch b) := by
  obtain ⟨id, x, y, at', rfl, rfl, run⟩ := linked
  unfold switch_link at run
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | none => simp at run
  | some k =>
  obtain ⟨here, own⟩ := link_found numbered look
  obtain ⟨p, one, run⟩ := bound run
  obtain ⟨q, two, run⟩ := bound run
  obtain ⟨v, left, run⟩ := bound run
  cases v with
  | false => simp at run
  | true =>
  obtain ⟨w, right, run⟩ := bound run
  cases w with
  | false => simp at run
  | true =>
  cases is_switch_true left
  cases is_switch_true right
  unfold SprayProof.Joins
  rw [at', Option.map_some, ends_of here own (switch_found placing one) (switch_found placing two)]

/-- The two links of a host. -/
theorem host_wired (placing : Placing im) (numbered : validate.structure.link_ids im.links.deref = ok (.Ok ())) {f : spray.SprayFabric}
    {slot : Usize} {n : image.NodeDescriptor} {egress : event.LinkId} (mem : n ∈ im.nodes.val) (host : n.kind = .Host)
    (seat : n.state_slot.val = slot.val)
    (run : host_links im.nodes.deref im.switch_states.deref im.links.deref f slot n.id egress = ok (.Ok ())) :
    ∃ s ∈ f.host_switch.val[slot.val]?, s.val < f.param_a.val ∧ SprayProof.Joins (endsOf im) f.host_uplink slot.val (.host slot.val, .switch s.val) ∧
      SprayProof.Joins (endsOf im) f.host_downlink slot.val (.switch s.val, .host slot.val) := by
  have own : Completion.placeOf im n.id = some (.host slot.val) := by simp [Completion.placeOf, placing.at' mem, host, seat]
  have table {T : Type} {v : alloc.vec.Vec T} {z : T}
      (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v slot = ok z) : v.val[slot.val]? = some z := Start.vec_at read
  unfold host_links at run
  obtain ⟨leaf, one, run⟩ := bound run
  split at run
  · simp at run
  next low =>
  obtain ⟨up, two, run⟩ := bound run
  split at run
  · simp at run
  obtain ⟨o, look, run⟩ := bound run
  cases o with
  | none => simp at run
  | some k =>
  obtain ⟨here, upId⟩ := link_found numbered look
  simp only at run
  split at run
  · simp at run
  next from' =>
  obtain ⟨t, to', run⟩ := bound run
  simp only [lift, bind_ok] at run
  obtain ⟨v, left, run⟩ := bound run
  cases v with
  | false => simp at run
  | true =>
  obtain ⟨down, three, run⟩ := bound run
  obtain ⟨o, look', run⟩ := bound run
  cases o with
  | none => simp at run
  | some j =>
  obtain ⟨here', downId⟩ := link_found numbered look'
  obtain ⟨u, src, run⟩ := bound run
  obtain ⟨w, right, run⟩ := bound run
  cases w with
  | false => simp at run
  | true =>
  simp only [↓reduceIte] at run
  split at run
  · simp at run
  next to'' =>
  cases is_switch_true left
  cases is_switch_true right
  have wide : (core.convert.num.FromU64U32.from leaf).val = leaf.val := by simp
  have first := switch_found placing to'
  have second := switch_found placing src
  rw [wide] at first second
  have source : k.source = n.id := UScalar.eq_of_val_eq (by simpa using from')
  have target : j.target = n.id := UScalar.eq_of_val_eq (by simpa using to'')
  refine ⟨leaf, table one, by simpa using low, ?_, ?_⟩
  · unfold SprayProof.Joins
    rw [table two, Option.map_some, ends_of here upId (source ▸ own) first]
  · unfold SprayProof.Joins
    rw [table three, Option.map_some, ends_of here' downId second (target ▸ own)]

/-- **The tables of an accepted image join the places of the fabric.** -/
theorem SprayRows.joined (rows : SprayRows im plan) (placing : Placing im) (numbered : validate.structure.link_ids im.links.deref = ok (.Ok ()))
    (shape : spray.fabric_shape_valid plan.fabric = ok true) (small' : plan.fabric.param_b.val ≤ 2 ^ 15)
    (size : plan.fabric.host_switch.val.length = im.host_states.val.length) : Completion.Joined im plan.fabric := by
  obtain ⟨up, down, valid, sizes⟩ := SprayProof.fabric_shape_valid_sound _ shape
  refine ⟨⟨up, down, fun h low => ?_⟩, ?_⟩
  · have inside : h < im.host_states.val.length := size ▸ low
    obtain ⟨slot, value, n, mem, host, seat, run⟩ := rows.hosts (_, h) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inside))
    have := host_wired placing numbered mem host seat run
    rwa [value] at this
  · have tables := rows.tables
    have link {table i a b} (l : Linked im table i a b) := l.joins placing numbered
    unfold FabricTables at tables
    cases kind : plan.fabric.kind with
    | FatTree =>
      simp only [kind] at tables sizes valid ⊢
      obtain ⟨one, two, _, a, b, c, d⟩ := sizes
      obtain ⟨A, B, C, D⟩ := tables
      refine ⟨one, two, by
        have := Nat.mul_le_mul small' small'
        change 2 * plan.fabric.param_a.val ≤ 4294967296
        rw [two]
        norm_num at this
        nlinarith, a, b, c, d, fun e he g hg => link (A e he g hg), fun p hp g hg i hi => link (B p hp g hg i hi),
        fun p hp g hg i hi => link (C p hp g hg i hi), fun g hg c hc p hp => link (D g hg c hc p hp)⟩
    | Rail =>
      simp only [kind] at tables sizes ⊢
      obtain ⟨one, two, _, a, b, _, _⟩ := sizes
      exact ⟨one, two, a, b, fun s hs p hp => link (tables.1 s hs p hp), fun p hp d hd => link (tables.2 p hp d hd)⟩

theorem SprayRows.woven (rows : SprayRows im plan) (joined : Completion.Joined im plan.fabric) : Completion.Woven im plan := ⟨joined, rows.flows, rows.pairs⟩

/-! ## The ends of a flow -/

theorem array_at {T : Type} {n : Usize} {a : Array T n} {i : Usize} {x : T} (run : Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at run
  cases h : a.val[i.val]? <;> simp_all

theorem seated_loop_links {route : Slice event.LinkId} {links : Array event.LinkId 6#usize} (n : Nat) : ∀ {i : Usize},
    route.val.length - i.val = n → rank_zero_loop route links i = ok (.Ok ()) →
    ∀ j, i.val ≤ j → j < route.val.length → route.val[j]? = links.val[j]? := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i left run j low high
    rw [rank_zero_loop] at run
    split at run
    · next more =>
      have inside : i.val < route.val.length := by simpa using more
      obtain ⟨x, read, run⟩ := bound run
      obtain ⟨y, read', run⟩ := bound run
      split at run
      · simp at run
      next eq =>
      obtain ⟨k, step, run⟩ := bound run
      have at' := Start.next step
      rcases Nat.lt_or_ge i.val j with later | now
      · exact ih _ (by omega) rfl run j (by omega) high
      · obtain rfl : j = i.val := by omega
        rw [Start.slice_at read, array_at read']
        exact congrArg some (UScalar.eq_of_val_eq (by simpa using eq))
    · next past => exact absurd (Nat.lt_of_le_of_lt low high) (by simpa using past)

/-- The check compares the full list with the decoded path, including its length. -/
theorem rank_zero_links {f : spray.SprayFabric} {a b : U32} {route : Slice event.LinkId}
    (run : rank_zero f a b route = ok (.Ok ())) : ∃ path,
      spray.decode_path_links f (UScalar.cast .Usize a) (UScalar.cast .Usize b) 0#u32 = ok (some path) ∧
      route.val = decodedLinks path := by
  unfold rank_zero at run
  simp only [lift, bind_ok] at run
  obtain ⟨o, decoded, run⟩ := bound run
  cases o with
  | none => simp at run
  | some path =>
  simp only at run
  split at run
  · simp at run
  next size =>
  refine ⟨path, decoded, ?_⟩
  have size : route.val.length = path.len.val := by simpa using size
  refine List.ext_getElem? fun j => ?_
  unfold decodedLinks
  rcases Nat.lt_or_ge j route.val.length with inside | outside
  · rw [List.getElem?_take_of_lt (size ▸ inside)]
    exact seated_loop_links _ (i := 0#usize) rfl run j (by simp) inside
  · rw [List.getElem?_eq_none outside, List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- The checks use the same pair of slots in opposite directions. -/
theorem seated_links {f : spray.SprayFabric} {s : spray.SprayFlowState} {a b : U32} {route reverse : Slice event.LinkId}
    (run : seated f s a b route reverse = ok (.Ok ())) : a = s.src_slot ∧ b = s.dst_slot ∧
      rank_zero f s.src_slot s.dst_slot route = ok (.Ok ()) ∧ rank_zero f s.dst_slot s.src_slot reverse = ok (.Ok ()) := by
  unfold seated at run
  split at run
  · simp at run
  next one =>
  split at run
  · simp at run
  next two =>
  have src : s.src_slot = a := UScalar.eq_of_val_eq (by simpa using one)
  have dst : s.dst_slot = b := UScalar.eq_of_val_eq (by simpa using two)
  subst a b
  obtain ⟨r, first, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
    cases u
    exact ⟨rfl, rfl, first, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using run⟩

/-- `reverse_route` comes from the return value of `seated`, including on a saved image. -/
theorem SprayRows.back (rows : SprayRows im plan) : Start.ReturnRoute im plan := by
  intro f mem s is routed
  obtain ⟨_, _, _, _, _, _, run⟩ := rows.seats f mem s is routed
  obtain ⟨path, decoded, eq⟩ := rank_zero_links (seated_links run).2.2.2
  exact ⟨path, decoded, by simpa [slice_val] using eq⟩

theorem SprayRows.seated (rows : SprayRows im plan) : Start.Seated im plan where
  back := rows.back
  source f mem s is routed := by
    obtain ⟨a, inside, _, _, id, _, run⟩ := rows.seats f mem s is routed
    exact ⟨a, inside, id, (seated_links run).1⟩
  target f mem s is routed := by
    obtain ⟨_, _, b, inside, _, id, run⟩ := rows.seats f mem s is routed
    exact ⟨b, inside, id, (seated_links run).2.1⟩
  first f mem s is routed := by
    obtain ⟨_, _, _, _, _, _, run⟩ := rows.seats f mem s is routed
    obtain ⟨path, decoded, eq⟩ := rank_zero_links (seated_links run).2.2.1
    exact ⟨path, decoded, by simpa [slice_val] using eq⟩

/-! ## The stored choices -/

/-- An entry of the table is a choice of the list. -/
theorem choices_from (l : List spray.SprayPacketChoice) (k : Nat) : ∀ m : StoreSpec.Map scalar.SprayPacketEntry,
    (∀ e, l.foldl (fun m c => m.put c.payload.val ⟨c.payload, c.value⟩) m k = some e →
      m k = some e ∨ ∃ c ∈ l, c.payload.val = k ∧ e = ⟨c.payload, c.value⟩) ∧
    ((m k ≠ none ∨ ∃ c ∈ l, c.payload.val = k) → l.foldl (fun m c => m.put c.payload.val ⟨c.payload, c.value⟩) m k ≠ none) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    intro m
    obtain ⟨from', some'⟩ := ih (m.put c.payload.val ⟨c.payload, c.value⟩)
    refine ⟨fun e is => ?_, fun has => some' ?_⟩
    · rcases from' e is with old | ⟨d, mem, key, eq⟩
      · unfold StoreSpec.Map.put at old
        split at old
        · next key => cases old; exact .inr ⟨c, by simp, key.symm, rfl⟩
        · exact .inl old
      · exact .inr ⟨d, List.mem_cons_of_mem _ mem, key, eq⟩
    · unfold StoreSpec.Map.put
      split
      · exact .inl (by simp)
      next other =>
      rcases has with old | ⟨d, mem, key⟩
      · exact .inl old
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact absurd key.symm other
        · exact .inr ⟨d, mem, key⟩

/-- A choice that `valid_packet_choice` accepted is the number of a path, in the modes that number the paths. -/
theorem valid_low {config : spray.SprayConfig} {m value : U32} (run : valid_packet_choice config m value = ok true)
    (mode : config.mode = .Random ∨ config.mode = .Permute ∨ config.mode = .Adaptive) : value.val < m.val := by
  unfold valid_packet_choice spray.choice_domain at run
  rcases mode with mode | mode | mode <;> simpa [mode] using run

/-- It accepts none in the static mode. -/
theorem valid_moves {config : spray.SprayConfig} {m value : U32} (run : valid_packet_choice config m value = ok true) : config.mode ≠ .Static := by
  intro mode
  unfold valid_packet_choice spray.choice_domain at run
  simp [mode] at run

/-- **An accepted choice of a data packet or reply leads to a path.** -/
theorem choice_leads (charted : Charted plan) (sorted : packet_choices_sorted plan.packet_choices.deref = ok true) {q : Packet} {f : spray.SprayFlowState}
    {b : Bool} (run : choice plan q = ok (.Ok b)) (data : HostArm.needsChoice q.kind = true) (is : entryOf plan q.flow = some f) (routed : usesPaths f = true)
    (seed : U64) : ∃ e path, choices plan.packet_choices.val q.id.val = some e ∧ leads plan seed f e.value (forward q.kind) = ok (some path) := by
  have onward := (HostArm.needs_choice q.kind).trans (congrArg ok data)
  unfold choice at run
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice spray.SprayFlowState) plan.flows.deref (UScalar.cast .Usize q.flow) =
      ok (some f) := by
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, slice_val]
    exact congrArg ok is
  simp only [lift, bind_ok, get, HostArm.routed_read, routed, ↓reduceIte, onward] at run
  obtain ⟨res, look, spec⟩ := SprayProof.lookup_packet_choice_spec plan.packet_choices.deref q.id sorted
  rw [look, bind_ok] at run
  cases res with
  | none => simp at run
  | some value =>
  simp only at run
  have leaves : Decodable plan seed f value := by
    cases row : f.plb with
    | some label => exact charted.labelled (List.mem_of_getElem? is) routed seed value row
    | none =>
    simp only [row, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨src, one, run⟩ := bound run
    obtain ⟨dst, two, run⟩ := bound run
    obtain ⟨m, count, run⟩ := bound run
    obtain ⟨v, valid, run⟩ := bound run
    cases v with
    | false => obtain ⟨_, _, run⟩ := bound run; simp at run
    | true =>
    have counted : ways plan f = ok m := by unfold ways; rw [one, bind_ok, two, bind_ok, count]
    exact charted.leads (List.mem_of_getElem? is) routed seed counted row (valid_moves valid) (valid_low valid)
  obtain ⟨i, inside, key, _⟩ := (spec value).mp rfl
  have table := choices_from plan.packet_choices.val q.id.val StoreSpec.Map.empty
  obtain ⟨e, entry⟩ := Option.ne_none_iff_exists'.mp (table.2 (.inr ⟨_, by simpa [slice_val] using List.getElem_mem inside, congrArg UScalar.val key⟩))
  obtain ⟨c, mem, key', eq⟩ := (table.1 e entry).resolve_left (by simp [StoreSpec.Map.empty])
  obtain ⟨j, inside', at'⟩ := List.getElem_of_mem mem
  have value' : e.value = value := by
    have := (spec c.value).mpr ⟨j, by simpa [slice_val] using inside', by simp [slice_val, at', UScalar.eq_of_val_eq key'], by simp [slice_val, at']⟩
    rw [eq]; exact (Option.some.inj this).symm
  obtain ⟨path, decoded⟩ := leaves (!forward q.kind)
  exact ⟨e, path, entry, by unfold Start.leads; rw [value']; exact decoded⟩

/-- **`choice` finds a choice only for a data packet or reply of a flow with paths** (`packet_needs_spray_choice`). -/
theorem choice_sprays {q : Packet} (has : im.spray = some plan) (run : choice plan q = ok (.Ok true)) : sprays im q = true := by
  unfold choice at run
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice spray.SprayFlowState) plan.flows.deref (UScalar.cast .Usize q.flow) =
      ok (entryOf plan q.flow) := by
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, slice_val]; rfl
  simp only [lift, bind_ok, get] at run
  cases at' : entryOf plan q.flow with
  | none => simp [at'] at run
  | some flow =>
    simp only [at', HostArm.routed_read, bind_ok] at run
    split at run
    · rename_i routed
      obtain ⟨b, needs, run⟩ := bound run
      cases b with
      | false => simp at run
      | true =>
        rw [HostArm.needs_choice] at needs
        exact sprays_iff.mpr ⟨same needs, plan, flow, has, at', routed⟩
    · simp at run

theorem SprayRows.lively (rows : SprayRows im plan) (has : im.spray = some plan) (charted : Charted plan)
    (ids : (im.initial_packets.val.map (·.id.val)).Nodup) : Lively im where
  paths q mem on some' := by
    obtain ⟨data, plan', f, is, at', routed⟩ := sprays_iff.mp some'
    rw [has] at is
    cases is
    obtain ⟨b, run⟩ := rows.chosen q mem on
    obtain ⟨e, path, entry, leads⟩ := choice_leads charted rows.sorted run data at' routed im.seed
    simp [imagePath, has, found_packet ids mem, data, at', routed, entry, leads]
  listed plan' is c mem := by
    rw [has] at is
    cases is
    obtain ⟨q, inside, id, on, run⟩ := rows.listed c mem
    have on' := choice_sprays has run
    exact ⟨q, inside, id, on, HostArm.choice_lane (sprays_iff.mp on').1, on'⟩

/-- **What the validator checks of a spray plan**, if the image has one. -/
def Sprayed (im : Image) : Prop := ∀ plan, im.spray = some plan → SprayRows im plan

theorem Sprayed.off (off : im.spray = none) : Sprayed im := fun plan is => by rw [off] at is; cases is

/-- **The premises about spraying follow from the calls.** -/
theorem Sprayed.sprayable (rows : Sprayed im) (placing : Placing im)
    (numbered : validate.structure.link_ids im.links.deref = ok (.Ok ()))
    (shapes : ∀ plan, im.spray = some plan → spray.fabric_shape_valid plan.fabric = ok true ∧ plan.fabric.param_b.val ≤ 2 ^ 15 ∧
      plan.fabric.host_switch.val.length = im.host_states.val.length)
    (ids : (im.initial_packets.val.map (·.id.val)).Nodup)
    (labelled : ∀ plan, im.spray = some plan → ∀ h ∈ im.host_states.val, ∀ g ∈ h.generators.val, ∀ f,
      plan.flows.val[(UScalar.cast .Usize g.flow).val]? = some f → ∀ row, f.plb = some row →
        (∃ sender, g.kind = .Swift sender) ∨ ∃ handle, g.kind = .Falcon handle) : Sprayable im := by
  have woven : ∀ plan, im.spray = some plan → Completion.Woven im plan := fun plan is =>
    (rows plan is).woven ((rows plan is).joined placing numbered (shapes plan is).1 (shapes plan is).2.1 (shapes plan is).2.2)
  refine ⟨woven, fun plan is => (rows plan is).seated, ?_, labelled⟩
  cases has : im.spray with
  | none => exact .off has
  | some plan => exact (rows plan has).lively has (woven plan has).charted ids

end DispatchProof.Accept
