import Proof.Accept.StageRows
import Proof.Accept.CardRows
import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.OnSpec.SourceNumbers

/-! # What the theorems about a run with stages need of the image

The run needs four facts about the stages (`OnSpec.Startable`) and one about the numbers of their packets (`OnSpec.PacketsApart`). This
file proves them from the rows in [StageRows.lean](StageRows.lean). -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (kindOf parents)

variable {im : Image}

/-- No stage holds back a Swift sender (`swift::validate_sender_timers`). -/
theorem Carded.ungated (c : Carded im) {s : image.HostState} (ms : s ∈ im.host_states.val) {i : Nat} {g : image.FlowGeneratorState}
    (at' : s.generators.val[i]? = some g) {q : image.SwiftGenerator} (kind : g.kind = .Swift q) : ¬OnSpec.Dormant s.stages.val i := by
  rintro ⟨stage, there, off⟩
  obtain ⟨record, look⟩ := HostArm.record_search_ends s.roce_selective g.flow
  have turn := c.scheduled s ms i g at' record look
  simp only [Scheduled, kind] at turn
  obtain ⟨_, _, _, _, turn⟩ := turn
  have free := (SwiftProof.validate_sender_timers_sound turn).free
  simp [stageAt, there, gated, off] at free

/-- **No data and no feedback of the image belongs to a queue pair whose stage has not started.** -/
theorem Awake.unsent (a : Awake im) (c : Carded im) : ∀ q ∈ im.initial_packets.val, OnSpec.travels q = true → ∀ s ∈ im.host_states.val,
    ∀ (i : Nat) (g : image.FlowGeneratorState), OnSpec.Dormant s.stages.val i → s.generators.val[i]? = some g → OnSpec.QueuePair g →
      g.flow ≠ q.flow := by
  rintro q mq moves s ms i g ⟨stage, there, off⟩ at' pair flow
  have carries := of_decide_eq_true moves
  unfold OnSpec.Carrying at carries
  have run := a q mq (by cases k : q.kind <;> simp_all [kindOf, HostArm.travels_forward, HostArm.forward, image.PacketKind.is_feedback]) s ms i g _ at' there flow
  unfold validate.senders.awake at run
  rcases pair with ⟨x, kind⟩ | ⟨x, kind⟩ | ⟨x, kind⟩
  · cases k : q.kind <;> simp_all [kindOf, HostArm.travels_forward, HostArm.forward, image.PacketKind.is_feedback]
  · cases k : q.kind <;> simp_all [kindOf, HostArm.travels_forward, HostArm.forward, image.PacketKind.is_feedback]
  · exact c.ungated ms at' kind ⟨stage, there, off⟩

theorem side_listed {side : image.StagePredecessors} (joined : ∀ first n, side = .Join first n → ∃ (len : Usize) (ascending : Bool),
      len.val = (parents im.stage_joins.deref side).length ∧
      (ascending = true ↔ ((parents im.stage_joins.deref side).map (·.val)).Pairwise (· < ·)) ∧ validate.stages.join n len ascending = ok true) :
    (StageProof.count side).val = (parents im.stage_joins.deref side).length ∧ (parents im.stage_joins.deref side).Nodup := by
  have run : StageProof.ParentRun side ((parents im.stage_joins.deref side).map (·.val)) := by
    cases side with
    | None => simp [StageProof.ParentRun, parents, image.StagePredecessors.join_run, Std.Array.empty]
    | One id => rfl
    | Join first n =>
      obtain ⟨len, ascending, size, order, run⟩ := joined first n rfl
      exact ⟨len, ascending, by simpa using size, order, run⟩
  obtain ⟨size, order⟩ := StageProof.parent_run _ _ run
  exact ⟨by simpa using size, (List.pairwise_map.mp order).imp fun {x y} less (is : x = y) => by subst is; exact Nat.lt_irrefl _ less⟩

/-- **The parents of the stages are in order**, and no stage has counted more ends than it waits for. -/
theorem Depending.joined (a : Depending im) (hosts : Slots.Exact .Host im.nodes.val im.host_states.val.length) (sends : Sends im)
    (ids : (im.nodes.val.map (·.id.val)).Nodup) (shaped : Shaped im) :
    OnSpec.Joined im ∧ ∀ s ∈ im.host_states.val, OnSpec.Within s.stages.val := by
  have each {s : image.HostState} (ms : s ∈ im.host_states.val) {i : Nat} {stage : image.CollectiveStage} (there : s.stages.val[i]? = some (some stage)) :
      ((parents im.stage_joins.deref stage.dependencies.local).Nodup ∧ (parents im.stage_joins.deref stage.dependencies.inbound).Nodup) ∧
      (∀ f ∈ parents im.stage_joins.deref stage.dependencies.local, ∃ (q : Nat) (g : image.FlowGeneratorState) (t : image.CollectiveStage),
        s.generators.val[q]? = some g ∧ g.flow = f ∧ s.stages.val[q]? = some (some t)) ∧
      (StageProof.current stage.dependencies).finished ≤ (StageProof.required stage.dependencies).finished := by
    obtain ⟨slot, here⟩ := List.getElem?_of_mem ms
    obtain ⟨g, at'⟩ : ∃ g, s.generators.val[i]? = some g := by
      obtain ⟨S, scan, t, read, run⟩ := shaped s ms
      exact ⟨_, List.getElem?_eq_getElem (StageProof.stage_slot ((StageProof.canonical_table scan _ _ t _ read).mp run) there).1⟩
    obtain ⟨d, md, host, own, _⟩ := Senders.placed hosts sends here at'
    subst own
    obtain ⟨joins, L, read, ls, feed, run⟩ := a d md host s here i g stage at' there
    obtain ⟨size, single⟩ := side_listed (joins stage.dependencies.local (by simp))
    obtain ⟨_, single'⟩ := side_listed (joins stage.dependencies.inbound (by simp))
    obtain ⟨valid, count⟩ := StageProof.local_sum read g.flow d.id _ ls 0#u32 _ feed
      (by rw [List.length_map, ← size, show (0#u32 : U32).val = 0 from rfl, Nat.zero_add]; scalar_tac) run
    refine ⟨⟨single, single'⟩, fun f mem => ?_, ?_⟩
    · obtain ⟨p, found, staged', _, source⟩ := valid _ (List.mem_map_of_mem mem)
      simp only [localRead, Option.map_eq_some_iff] at found
      obtain ⟨⟨g', st⟩, found, rfl⟩ := found
      have flow : g'.flow = f := by simpa using List.find?_some found
      obtain ⟨s', ms', inside⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
      obtain ⟨k, inside⟩ := List.getElem?_of_mem inside
      simp only [staged, List.getElem?_mapIdx, Option.map_eq_some_iff, Prod.mk.injEq] at inside
      obtain ⟨g', at'', rfl, role⟩ := inside
      obtain ⟨slot', here'⟩ := List.getElem?_of_mem ms'
      obtain ⟨d', md', _, own', x, home, label, entry, _⟩ := Senders.placed hosts sends here' at''
      have : sourceOf im g'.flow = some x.source := by simp only [sourceOf, entry, label, ↓reduceIte]
      have source : x.source.val = d.id.val := by simpa [StageProof.localInfo, this] using source
      obtain rfl := List.inj_on_of_nodup_map ids md' md (by rw [← home, source])
      obtain rfl : s' = s := Option.some.inj ((own' ▸ here').symm.trans here)
      cases there' : (s'.stages.val[k]?).join with
      | none => simp [StageProof.localInfo, ← role, there'] at staged'
      | some t => exact ⟨k, g', t, at'', flow, by simpa [Option.join_eq_some_iff] using there'⟩
    · have bits : ((((parents im.stage_joins.deref stage.dependencies.local).map (localRead im)).map fun row => (StageProof.doneBit row).toNat).sum) ≤
          (parents im.stage_joins.deref stage.dependencies.local).length := by
        generalize parents im.stage_joins.deref stage.dependencies.local = l
        induction l with
        | nil => simp
        | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := Bool.toNat_le (StageProof.doneBit (localRead im x)); omega
      have none' : (0#u32 : U32).val = 0 := rfl
      simp only [StageProof.current, StageProof.required]
      omega
  refine ⟨⟨fun s ms p stage there => (each ms there).1, fun s ms p stage there => (each ms there).2.1⟩, fun s ms p stage there => (each ms there).2.2⟩

/-- **No packet is both the input of a source and the timer of a stage**, and no host gives the number of either again. -/
theorem apart_of (numbered : Numbered im) (timed : Timed im) (lanes : Lanes im) (ids : (im.flows.val.map (·.id.val)).Nodup)
    (dense : ∀ (i : Nat) (d : image.NodeDescriptor), im.nodes.val[i]? = some d → d.id.val = i)
    (single : ∀ a ∈ im.initial_events.val, ∀ b ∈ im.initial_events.val, a.kind = .PacingTimer → a.payload.val = b.payload.val →
      b.kind = .PacingTimer ∨ b.kind = .RetransmissionTimeout) : OnSpec.PacketsApart im := by
  intro d md host s here
  have ms := List.mem_of_getElem? here
  have some' : im.nodes.val.length ≠ 0 := fun none' => by rw [List.length_eq_zero_iff.mp none'] at md; cases md
  have below {q : Packet} (mq : q ∈ im.initial_packets.val) (own : d.id.val = q.id.val % im.nodes.val.length) :
      q.id.val / im.nodes.val.length < s.next_payload_seq.val := by
    obtain ⟨f, mf, flow, _, _, _, nodes, owner, n, count, run, issued⟩ := numbered q mq
    obtain ⟨rest, quotient, _⟩ := owner_checked (count ▸ some') run
    have run := issued d md (by rw [own, rest, count])
    unfold validate.pfc.reserve.issued at run
    simp only [host, bind_ok, ↓reduceIte, lift] at run
    obtain ⟨h, read, run⟩ := bound run
    have at' : im.host_states.val[d.state_slot.val]? = some h := by simpa using slice_at read
    cases Option.some.inj (at'.symm.trans here)
    split at run
    · simp at run
    · rw [← count, ← quotient]; have := ‹¬_›; simp only [ge_iff_le, UScalar.le_equiv] at this; omega
  have low : d.id.val < im.nodes.val.length := by
    obtain ⟨j, node⟩ := List.getElem?_of_mem md
    rw [dense j d node]; exact (List.getElem?_eq_some_iff.mp node).1
  refine ⟨fun e me kind home => ?_, fun i g p staged at' waits => ?_⟩
  · obtain ⟨q, mq, id, f, mf, flow, run⟩ := lanes.inputs e me kind
    unfold validate.senders.input at run
    obtain ⟨b, data, run⟩ := bound run
    cases b with
    | false => simp at run
    | true =>
    have source : e.target = f.source := by simpa [event.NodeId.Insts.CoreCmpPartialEqNodeId.eq] using run
    obtain ⟨f', mf', flow', _, _, _, nodes, owner, n, count, run, _⟩ := numbered q mq
    obtain ⟨rest, _, own⟩ := owner_checked (count ▸ some') run
    obtain rfl := List.inj_on_of_nodup_map ids mf mf' (by rw [flow, flow'])
    have own : d.id.val = q.id.val % im.nodes.val.length := by rw [← count, ← rest, own data, ← source, home]
    refine ⟨_, Nat.zero_le _, below mq own, ?_⟩
    rw [← id, own]
    exact (Nat.mod_add_div _ _).symm
  · obtain ⟨some'', g₀, c, at₀, kind⟩ := staged
    cases at₀.symm.trans at'
    simp only [OnSpec.Ungated, not_forall, not_not] at some''
    obtain ⟨stage, there⟩ := some''
    obtain ⟨status, rfl⟩ := waits
    obtain ⟨⟨q, mq, id, _⟩, _, _, count, run⟩ := timed s ms i g stage c at' there kind status
    obtain ⟨e, me, is⟩ := ticks_event count run
    obtain ⟨timer, _, token, _⟩ := is
    refine ⟨fun k above eq => ?_, fun e' me' comes home eq => ?_⟩
    · rw [← id] at eq
      have := below mq (by rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low])
      rw [eq, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero some'), Nat.div_eq_of_lt low] at this
      omega
    · rcases single e me e' me' timer (by rw [token, eq]) with is | is <;> rw [comes] at is <;> cases is

end DispatchProof.Accept
