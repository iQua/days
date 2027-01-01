import Proof.Accept.SackPorts
import Proof.Dispatch.Complete

/-! # What a run needs of the options of the ports

`first_run` and `whole_run` ask for `Optioned` and, in an image that trims, for `Shortened`. `Accepted.optioned` and `Accepted.shortened`
give both for an accepted image. -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start DispatchProof.SwitchArm DispatchProof.Completion
open HostArm (kindOf fixedOf)

variable {HPCC SPRAY SWIFT TRIM : Bool} {im : Image} {last : Notes}

/-! ## The words of Accept and of Dispatch -/

private theorem trims_as (q : image.SwitchQueueState) : (trimOf q.pfc).map (·.config) = Trims.settings q := by
  unfold trimOf Trims.settings
  rcases q.pfc with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl

private theorem departs_as (q : image.SwitchQueueState) : atDeparture q.drop_mark = none ↔ ¬PortRows.Departs q := by
  unfold atDeparture PortRows.Departs
  cases q.drop_mark <;> simp

/-- A port that trims has the settings of the image. -/
private theorem trims_with {config : Option trim.TrimConfig} (all : ∀ s ∈ im.switch_states.val, ∀ q ∈ s.queues.val, Trims.settings q = config)
    {s : image.SwitchState} (ms : s ∈ im.switch_states.val) {q : image.SwitchQueueState} (mq : q ∈ s.queues.val) {p : trim.TrimQueueState}
    (is : trimOf q.pfc = some p) : config = some p.config := by
  rw [← all s ms q mq, ← trims_as, is]; rfl

/-- **The size to which the ports of the image cut** is the one of `trim_config`. -/
theorem Accepted.header (a : Accepted HPCC SPRAY SWIFT TRIM im last) {config : Option trim.TrimConfig}
    (read : image.SimulationImage.trim_config im = ok config) : headerSize im = config.elim 0 (·.size_bytes.val) := by
  obtain ⟨config', read', all⟩ := a.alike
  obtain rfl := Start.same (read.symm.trans read')
  have each : ∀ w ∈ (HostArm.wires im.switch_states.val).flatten, w.2.2.cut = config.map (·.size_bytes) := by
    intro w mem
    obtain ⟨ws, there, inside⟩ := List.mem_flatten.mp mem
    obtain ⟨s, ms, rfl⟩ := List.mem_map.mp there
    obtain ⟨q, mq, rfl⟩ := List.mem_map.mp inside
    change (trimOf q.pfc).map (·.config.size_bytes) = _
    rw [← all s ms q mq, ← trims_as, Option.map_map]
    rfl
  unfold headerSize
  cases config with
  | none =>
    rw [List.findSome?_eq_none_iff.mpr fun w mem => each w mem]
    rfl
  | some c =>
    obtain ⟨s, ms, q, mq, _⟩ := Trims.somewhere read
    cases found : (HostArm.wires im.switch_states.val).flatten.findSome? fun w => w.2.2.cut with
    | none =>
      have own := List.findSome?_eq_none_iff.mp found _ (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ms, List.mem_map_of_mem mq⟩)
      rw [each _ (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ms, List.mem_map_of_mem mq⟩)] at own
      cases own
    | some size =>
      obtain ⟨w, mem, is⟩ := List.exists_of_findSome?_eq_some found
      rw [each w mem] at is
      cases is
      rfl

/-- **The delay of each cut packet is noted**, as `whole_run` asks for it. -/
theorem Accepted.shortened (a : Accepted HPCC SPRAY SWIFT TRIM im last) (trims : 0 < headerSize im) :
    Wiring.Shortened notebook last im (headerSize im) := by
  obtain ⟨config, read, _⟩ := a.alike
  rw [a.header read] at trims ⊢
  cases config with
  | none => exact absurd trims (Nat.lt_irrefl 0)
  | some c => exact a.shortened_by read

/-! ## The options -/

/-- **A selective pair has a RoCE sender.** `serves` accepts an HPCC sender for this table too, but an image with HPCC has no selective
    record (`hpcc::alone`). -/
theorem Accepted.paired_sender (a : Accepted HPCC SPRAY SWIFT TRIM im last) {flow : event.FlowId} (pair : Paired im flow) :
    ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = flow ∧ ∃ r, g.kind = .Roce r := by
  obtain ⟨s, ms, r, is, inside⟩ := pair
  obtain ⟨state, own, rfl⟩ := Option.map_eq_some_iff.mp is
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp inside
  obtain ⟨t, mt, g, mg, flow, serves⟩ := a.kept s ms state own x mx
  refine ⟨t, mt, g, mg, flow, ?_⟩
  rcases serves.kind with roce | ⟨q, hpcc⟩
  · exact roce
  obtain ⟨used, alone⟩ := a.alone
  have own' := alone
  unfold validate.hpcc.alone at own'
  obtain ⟨b, has, _⟩ := Completion.bound own'
  cases b with
  | false => exact absurd hpcc ((hpcc_none has).1 t mt g mg q)
  | true =>
    have none' := List.any_eq_false.mp (alone_checked alone has).1 s ms
    simp [own] at none'

private theorem paired_of {s : image.HostState} (ms : s ∈ im.host_states.val) {flow : event.FlowId} {record : roce_selective.RoceSelectiveSenderState}
    (look : scalar.selective.find_sender s.roce_selective flow = ok (some record)) : Paired im flow := by
  unfold scalar.selective.find_sender at look
  cases is : s.roce_selective with
  | none => rw [is] at look; cases Start.same look
  | some state =>
    simp only [is, SelectiveProof.deref_refines, bind_ok] at look
    obtain ⟨o, search, look⟩ := Completion.bound look
    cases o with
    | none => cases Start.same look
    | some position =>
      obtain ⟨x, at', own⟩ := HostArm.position_flow search
      refine ⟨s, ms, _, by rw [is]; rfl, List.mem_map.mpr ⟨x, List.mem_of_getElem? at', ?_⟩⟩
      exact Start.same own

private theorem cut_kind {q : Packet} (cut : kindOf q.kind = .roceTrimmed) : ∃ h, q.kind = .RoceTrimmed h := by
  cases is : q.kind <;> rw [is] at cut <;> first | exact ⟨_, rfl⟩ | cases cut

private theorem Accepted.choosing (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Choosing TRIM im where
  plain := by
    rintro rfl s ms q mq
    obtain ⟨whole, stays⟩ := a.untuned.1 s ms q mq
    exact ⟨(departs_as q).mpr stays, by simpa [← trims_as] using whole, a.untuned_sacks s ms q mq⟩
  hosts := by
    rintro rfl h mh
    have none := (PortRows.plain ((flags_of a.driven a.unmixed).plain rfl)).2.2.1
    cases table : h.tcp_receivers with
    | Plain => rfl
    | WithSack t => cases (PortRows.hosts_sack none).mpr ⟨h, mh, t, table⟩
  alike := by
    obtain ⟨config, _, all⟩ := a.alike
    exact ⟨config.map (·.size_bytes), fun s ms q mq => by rw [← all s ms q mq, ← trims_as, Option.map_map]; rfl⟩
  positive s ms q mq p is := by
    obtain ⟨config, t⟩ := a.trimmed
    exact (t.admitted (trims_with t.settings ms mq is)).positive
  fifo s ms q mq trims := a.fifo s ms q mq (by simpa [← trims_as] using trims)
  uncredited := by rintro rfl; exact a.uncredited
  mix := a.compatible

private theorem Accepted.cutting (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Cutting im (imagePath im) where
  held d md y my q mq id cut f mf flow := a.cut_held md my mq id cut mf flow
  arrives e me far q mq id cut n mn origin := by
    obtain ⟨h, is⟩ := cut_kind cut
    obtain ⟨s, ms, g, mg, flow, _⟩ := a.cut_placed mq is
    obtain ⟨f, _, mf, own⟩ := a.sent ms mg
    exact (a.cut_arrives me far mq id is mf (own.trans flow) mn origin).1
  sized q mq h is := by
    obtain ⟨s, ms, g, mg, flow, ⟨record, look⟩, r, c, kind, read, inside, place, size, small⟩ := a.cut_placed mq is
    obtain ⟨config, t⟩ := a.trimmed
    obtain rfl := Start.same (read.symm.trans t.read)
    rw [a.header read]
    exact ⟨(t.admitted rfl).positive, flow ▸ paired_of ms look, s, ms, g, mg, flow, r, kind, inside, place, size, small⟩
  own := a.arrivals.local'.own
  crossed := a.arrivals.crossed.between (by
    have ids : (im.flows.val.map (·.id.val)).Nodup := by simpa [slice_val] using flow_ids_unique a.flowIds
    exact List.Nodup.of_map (·.val) (by simpa [List.map_map, Function.comp_def] using ids))

/-- **The options of the ports of an accepted image**, as `first_run` and `whole_run` ask for them. -/
theorem Accepted.optioned (a : Accepted HPCC SPRAY SWIFT TRIM im last) : Optioned TRIM im where
  choosing := a.choosing
  cutting := a.cutting
  selecting cuts := by
    obtain ⟨config, t⟩ := a.trimmed
    rw [a.header t.read] at cuts
    cases config with
    | none => cases cuts
    | some c => exact (t.admitted rfl).selecting
  pairs flow selective := by
    obtain ⟨s, ms, g, mg, own, r, kind⟩ := a.paired_sender (Edges.Paired.of_not selective)
    have sized := a.sized ms mg kind
    exact ⟨s, ms, g, mg, own, r.pacing_timer_payload, r.pacer.mtu_bytes, r.pacer.total_bytes, by simp only [fixedOf, kind], sized.1, sized.2.1⟩
  given q mq onward s ms g mg flow n ends := by
    intro token mtu total fixed
    obtain ⟨r, kind⟩ : ∃ r, g.kind = .Roce r := by
      unfold fixedOf at fixed
      cases is : g.kind <;> rw [is] at fixed <;> first | exact ⟨_, rfl⟩ | cases fixed
    simp only [fixedOf, kind, HostArm.Transport.roce.injEq] at fixed
    obtain ⟨rfl, rfl, rfl⟩ := fixed
    by_cases cut : kindOf q.kind = .roceTrimmed
    · obtain ⟨h, is⟩ := cut_kind cut
      obtain ⟨s', ms', g', mg', flow', ⟨record, look⟩, r', _, kind', _, inside, _⟩ := a.cut_placed mq is
      obtain rfl := a.single s' ms' g' mg' s ms g mg (flow'.trans flow.symm)
      cases kind.symm.trans kind'
      have selective : ¬Edges.Cumulative im g'.flow := by
        obtain ⟨t, mt, records, own, listed⟩ := paired_of ms' look
        exact fun none' => none' t mt records own listed
      have bytes := Edges.attempt_bytes (token := r.pacing_timer_payload) (mtu := r.pacer.mtu_bytes) (total := r.pacer.total_bytes) a.single ms mg
        (by simp only [fixedOf, kind]) selective h.psn.val
      have shape : (factsOf q).original im = ⟨originalBytes im q.flow h.psn.val, q.flow, .data, some (h.psn.val + (originalBytes im q.flow h.psn.val).val), false, false, false⟩ := by
        have := original_header im q h
        rwa [show ({ q with kind := .RoceTrimmed h } : Packet) = q by have own := is; clear * - own; cases q; cases own; rfl] at this
      rw [shape] at ends ⊢
      cases ends
      rw [← flow]
      exact ⟨h.psn.val, inside, rfl, bytes⟩
    · rw [Facts.intact (show (factsOf q).kind ≠ .roceTrimmed from cut)] at ends ⊢
      have ends : edgeOf q = some n := ends
      rcases a.foreign mq onward (by rw [ends]; simp) ms mg flow kind with ⟨h, is⟩ | ⟨h, is⟩
      · obtain ⟨r', kind', start, size⟩ := a.placed mq is ms mg flow
        cases kind.symm.trans kind'
        simp only [edgeOf, is, Option.some.injEq] at ends
        exact ⟨h.psn.val, start, ends.symm, size⟩
      · exact absurd (by rw [is]; rfl) cut

end DispatchProof.Accept
