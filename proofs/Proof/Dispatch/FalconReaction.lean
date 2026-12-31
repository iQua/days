import Proof.Dispatch.FalconTake
import Proof.Dispatch.Arrival

/-! # The borrow, return and card effects of a Falcon feedback event -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {x y z z₁ : Rust} {node : image.NodeDescriptor} {p : image.PacketDescriptor}
  {s : image.HostState} {g : image.FlowGeneratorState} {i : stage_index.HostStageSlot} {a : Raw}
  {position : Usize} {slot : Usize} {spray : Bool} {model : SimulationImage HostRoles}

theorem RootTable.found {table : swift.SwiftScaleTable} (ids : UniqueNodeIds model) (mem : descriptor node ∈ model.nodes)
    (owner : node.id = a.target) (still : Still x.image x)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (gen : s.generators.val[position.val]? = some g)
    (at' : slot.val = node.state_slot.val) (form : tabled z.hosts = tabled x.hosts)
    (read : scalar.HostStore.swift_table z.hosts slot position = ok (some table)) :
    RootTable model.nodes x.image a.target position table := by
  obtain ⟨n, hit⟩ : ∃ n, model.nodes.find? (fun n => n.id = a.target.val) = some n :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, mem, by simp [descriptor, owner]⟩)
  have eq : n = descriptor node := List.inj_on_of_nodup_map ids (List.mem_of_find?_eq_some hit) mem
    (by simpa [descriptor, owner] using List.find?_some hit)
  subst n
  obtain ⟨s₀, src, gens, _⟩ := still.host_at host
  have here := congrArg (·[position.val]?) gens
  simp only [List.getElem?_map, gen, Option.map_some] at here
  obtain ⟨g₀, at₀, _⟩ := Option.map_eq_some_iff.mp here
  exact ⟨_, s₀, g₀, hit, src, at₀, (still.lists.same form).table (by rw [at']; exact src) at₀ read⟩

/-- The endpoint returned by the borrow is the only row written. PLB may
    update the sprayer between that write and the retirement request. -/
private theorem written_reply {x₀ : Rust} {b : Array U64 2#usize}
    {back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust}
    {v : scalar.SourceView} {out : scalar.host.falcon.Replied}
    (pick : TookBits x x₀ node p b) (C : Consumed x₀ z a p)
    (L : Lent z node.state_slot.val p.flow position s i g back)
    (planned : z.spray.isSome = true → z.image.spray.isSome = true)
    (label : LabelledAt spray p.flow out (back (.Ok (some (position, v)))) z₁)
    (run : scalar.host.TransitionState.supersede z₁ node.id out.token out.superseded_ns = ok y) :
    layout y.hosts = layout x.hosts ∧
    states y.hosts = (states x₀.hosts).set node.state_slot.val (written s position v) ∧
    (∃ w, Consumed x w a p ∧ y = { w with
      hosts := y.hosts, superseded_timers := y.superseded_timers, mechanism_transitions := y.mechanism_transitions }) ∧
    y.superseded_timers.val = x.superseded_timers.val ++
      (out.superseded_ns.map fun t => (⟨node.id, out.token, t⟩ : scalar.SupersededTimer)).toList := by
  obtain ⟨w, b', C', L', at'⟩ : ∃ w b', Consumed x₀ w a p ∧ Lent w node.state_slot.val p.flow position s i g b' ∧
      z₁ = b' (.Ok (some (position,v))) := by
    unfold LabelledAt at label
    split at label
    · split at label
      · exact ⟨z, back, C, L, label⟩
      · obtain ⟨choices, C', L', eq⟩ := L.labelled C planned label
        exact ⟨_, _, C', L', eq⟩
    · exact ⟨z, back, C, L, label⟩
  obtain ⟨ts, rfl, asked⟩ := superseded run
  obtain ⟨hs, put, slots, state⟩ := L'.back v
  rw [at', put] at asked ⊢
  have whole := pick.consumed C'
  exact ⟨slots.trans (by rw [C'.hosts]; exact pick.slots), by rw [← C'.hosts]; exact state,
    ⟨_, whole, rfl⟩, by rw [← whole.timers]; exact asked⟩

/-- Remaining local facts about the flow in this state. Only the map and
    timer calculation require the prefix of the run. -/
def ReplyReady (model : SimulationImage HostRoles) (spray : Bool) (x : Rust) (node : image.NodeDescriptor)
    (a : Raw) (p : image.PacketDescriptor) : Prop :=
  ∀ {s g} {position : Usize} {out : Reaction} {ends},
    (states x.hosts)[node.state_slot.val]? = some s → s.generators.val[position.val]? = some g →
    g.flow = p.flow →
    falconHears model.nodes spray (replyIn (bitmapsOf s.swift_receivers) a.payload.val)
      (withoutBitmaps s.swift_receivers) (withoutBitmaps ends) x.image p
      (recordIn (recordsOf s.pfc) p.id.val) s.roce_selective (unrecorded s.pfc) position g a out.bare →
    receiversOf { s with swift_receivers := ends } = receiversOf s →
    (∀ q, q ≠ a.payload.val → replyIn (bitmapsOf ends) q = replyIn (bitmapsOf s.swift_receivers) q) →
    Reacts model s g a out ends

/-- The host handler supplies the shared reaction, including the call after completion. -/
theorem falcon_heard {sentBits : SentBits} {blank children : Children}
    {e : StoreSpec.Entry image.PacketDescriptor} {k : falcon.FalconReplyKind} {header : image.SwiftAckHeader}
    (ids : UniqueNodeIds model) (mem : descriptor node ∈ model.nodes) (host : node.kind = .Host)
    (real : Real (hostStorage sentBits) x) (still : Still x.image x) (owner : node.id = a.target)
    (stored : packets x a.payload.val = some e) (word : Into.FalconSays e.descriptor.kind k header)
    (ready : ReplyReady model spray x node a e.descriptor)
    (run : scalar.host.falcon.TransitionState.host_falcon_reply spray x node a e.descriptor (k,header) blank =
      ok (.Ok (), y, children)) :
    ReactionAt model spray (falconHears model.nodes spray) x y node a blank children := by
  obtain ⟨x₀, bitmap, z, z', result, first, z₁, z₂, w, mid, pick, gone, reply, label, retire, ask, follow⟩ :=
    falcon_reply_call run
  have took := took_bits real.whole host pick
  obtain ⟨hs, rfl⟩ : ∃ hs, x₀ = { x with hosts := hs } := ⟨_, took.fields⟩
  have C := consumed (x := { x with hosts := hs }) real.store gone
  have whole := C.whole.trans real.whole
  have form : tabled z.hosts = tabled x.hosts := by rw [C.hosts]; exact congrArg Prod.snd took.slots
  obtain ⟨traffic, other, pos, slot, table, sv, back, h, tx, g₁, tx', g', t, waited, link, cursor, ends,
    prio, place, slot', roots, look, kind, atTx, note, step, settle, waits, seat, sent, _, put, wrote, token, retired, total, bytes⟩ :=
    FalconProof.replied_ran reply
  obtain ⟨tables, rows⟩ := has_table (form.symm ▸ still.form : (tabled z.hosts).1 = true)
  obtain ⟨sameZ, idx, index, lookup⟩ := Arrival.positioned whole rows place
  subst other
  obtain ⟨s', i, g, L, rfl⟩ := lent_at whole (flow := e.descriptor.flow) (fun i here => by
    rw [table_indices rows, index] at here
    cases here; exact lookup) look
  have backAt := L.state
  rw [C.hosts] at backAt
  obtain ⟨s, here, shape, sameEnds, bits, others, write⟩ := took.host backAt
  generalize s'.swift_receivers = both at shape
  subst s'
  have read : s.generators.val[pos.val]? = some g := L.generator
  have change : PutTx e.descriptor.flow tx tx' both ends := put
  have endEq : withoutBitmaps both = withoutBitmaps s.swift_receivers := sameEnds
  have tableAt : RootTable model.nodes x.image a.target pos table := by
    simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot'
    cases same slot'
    exact RootTable.found ids mem owner still here read (by simp) form roots
  rw [show z.image = x.image from C.net] at settle prio
  let new : Reaction := ⟨⟨g', s.roce_selective, t.tick_ns, t.timer_ns⟩, s.pfc, h.pacing_timer_payload, t.superseded_ns,
    ending result.outcome.completed tx'.control.total_bytes header.t1_ns result.last_bytes⟩
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have listened : falconHears model.nodes spray (replyIn (bitmapsOf s.swift_receivers) a.payload.val)
      (withoutBitmaps s.swift_receivers) (withoutBitmaps ends) x.image e.descriptor
      (recordIn (recordsOf s.pfc) e.descriptor.id.val) s.roce_selective (unrecorded s.pfc) pos g a new.bare := by
    rw [owner] at note
    rw [named] at bits
    refine ⟨k, header, bitmap, h, table, tx, g₁, result.outcome, tx', t, g', result.last_bytes, word, bits,
      kind, tableAt, ?_, note, step, settle, bytes, rfl⟩
    rw [← endEq]; exact change.private_part.2.2
  let v := { SourceTick.view { s with swift_receivers := both } g z.packets with
    generator := g', pfc := link, swift_receivers := ends
    port := { (SourceTick.view s g z.packets).port with next_origin_seq := cursor } }
  subst z'
  obtain ⟨layout, hosts, rest, released⟩ :=
    written_reply (v := v) took C L (fun on => by rw [C.net]; exact still.sprays.symm.trans (C.paths.sprays.symm.trans on)) label retire
  rw [token, retired] at released
  rw [total] at follow
  have feedback : kindOf e.descriptor.kind = .feedback := by
    cases tag : e.descriptor.kind <;> rw [tag] at word <;> cases k <;> first | exact word.elim | rfl
  refine ⟨e, z₂, w, first, mid, s, i, g, pos, new, link, cursor, ends, stored, feedback,
    ⟨here, ?_, L.first, read, listened, .refl _ _, ⟨traffic, waited, prio, ?_, seat⟩,
      ?_, layout, rest, sent, released⟩, ask, follow, ?_⟩
  · rw [← layout_indices took.slots, ← C.hosts]; exact L.index
  · obtain ⟨n, rfl, _⟩ := RoceProof.note_spec note
    exact waits
  · rw [hosts, write]; rfl
  · intro _ flow _ _
    refine ready here read flow listened ?_ ?_
    · have kept := PutTx.receivers (old := { s with swift_receivers := both }) change
      refine kept.trans ?_
      have eq := congrArg (fun m => receiversOf { s with swift_receivers := m }) endEq
      simpa [receiversOf] using eq
    · intro q away
      rw [change.private_part.1]
      exact others q (by rw [named]; exact away)

end DispatchProof.HostArm
