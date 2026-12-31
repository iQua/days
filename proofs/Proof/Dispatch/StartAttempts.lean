import Proof.Dispatch.StartSwift
import Proof.Dispatch.OnSpec.AttemptClaims

/-! # Timer reservations at the start of the run -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open OnSpec.Attempts
open HostArm (kindOf tokenIn fixedOf pathsOf)

variable {HeapT M A Y : Type} [Ord M] {l : Launch HeapT M A Y} {mode : scalar.ObservationMode}
  {t : Tables l.setting.d l.setting.image}
  (p : Passed l.im (pathsOf l.setting.values.chosen)) (start : Starts l.im mode l.x)
  (o : Decoding l.setting t) (made : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed)

include p start in
/-- Even when a data packet only occurs in the TCP ledger, the run names it by its saved identity. -/
theorem Passed.initial_data (d : Packet) (mem : d ∈ l.im.initial_packets.val) (kind : kindOf d.kind = .data) :
    Data l.setting.image d.flow d.id := by
  by_cases on : d ∈ imported l.im
  · unfold Data
    rw [l.listed.packet (p.identity start on)]
    refine ⟨congrArg UScalar.val (Facts.original_flow _ (factsOf d)), ?_⟩
    change ((factsOf d).original l.im).kind = _
    rw [Facts.original_kind, show (factsOf d).kind = .data from kind]; rfl
  have off : l.setting.values.identity d.id.val = none := by
    by_contra some'
    obtain ⟨u, known⟩ := Option.ne_none_iff_exists'.mp some'
    rcases (identified_iff.mp known).2 with loaded | fresh
    · obtain ⟨e, stored, _⟩ := Option.map_eq_some_iff.mp loaded
      obtain ⟨inside, eq, _⟩ := start.entry stored
      have same := List.inj_on_of_nodup_map p.packets (image_packet inside) mem eq
      exact on (same ▸ inside)
    · exact fresh.1 (.inl ⟨d, mem, rfl⟩)
  have tcp : isTcpData d = true := by
    cases is : isTcpData d with
    | true => rfl
    | false => exact absurd (List.mem_filter.mpr ⟨mem, by simp [is]⟩) on
  obtain ⟨e, at'⟩ : ∃ e, l.im.initial_packets.val.find? (fun q => q.id.val == d.id.val) = some e :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨d, mem, by simp⟩)
  obtain rfl : e = d := List.inj_on_of_nodup_map p.packets (List.mem_of_find?_eq_some at') mem
    (by simpa using List.find?_some at')
  let packet := packetOf l.setting.values.identity e.id.val (savedData l.im e.id.val)
  change packet.flow = _ ∧ packet.kind = _
  simp [packet, packetOf, off, savedData, at', tcp]

include p start made in
theorem Passed.initial_pin {id slot : Nat}
    (declared : (⟨id, .host, slot⟩ : NodeDescriptor) ∈ l.setting.image.nodes)
    {s : image.HostState} (host : l.im.host_states.val[slot]? = some s)
    {g : image.FlowGeneratorState} (gen : g ∈ s.generators.val)
    {token : event.PayloadId} (is : tokenIn (fixedOf g) = some token) :
    Pin l.setting.image id g.flow token := by
  have own : tokenOf g = some token := by
    cases kind : g.kind <;> simp only [tokenIn, fixedOf, kind, reduceCtorEq] at is <;> simpa [tokenOf, kind] using is
  have mem := List.mem_of_getElem? host
  obtain ⟨d, md, eq, flow, kind, _⟩ := p.tokens s mem g gen token own
  have known := (p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start made (log := l.log)).packets d
    (Senders.token_imported md kind)
  rw [originalOf_intact (by rw [kind]; decide), eq] at known
  refine ⟨?_, (congrArg PacketIdentity.flow known).trans (congrArg UScalar.val flow),
    (congrArg PacketIdentity.kind known).trans kind, p.pinned.pairs s mem g gen token is⟩
  change token.val ∈ pinsOf l.im id
  unfold pinsOf
  rw [nodeOf_mem p.ids declared]
  simp only [host, Option.elim_some]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨g, gen, own⟩))

include p start o made in
theorem Passed.missing (reservations : Reservations l.im) {k : event.PayloadId} (missing : Missing l.im k) :
    Absent l.setting k := by
  have h := p.imports (sides := l.sides) (SPRAY := l.SPRAY) (facts := l.fits) start made (log := l.log)
  have owned := DispatchProof.Projects.owned h.toProjects p.exact.1 p.exact.2
  have positions := p.positions h (p.machine start o made).distinct
  have absent : k.val ∉ initialPayloadIds l.setting.image := by
    intro mem
    obtain ⟨d, md, eq⟩ := runImage_named h owned p.one positions p.tokens p.named
      (fun e me s ms => (start.listed e me s ms).imp fun _ h => ⟨h.1, h.2.1⟩) mem
    exact missing.2 d md (UScalar.eq_of_val_eq eq)
  refine ⟨absent, ?_, ?_, ?_⟩
  · intro i init
    have here := init.2.2.2.2.2.2.2.2.1
    constructor
    · obtain ⟨f, reserved⟩ := missing.1
      obtain ⟨owner, declared, host, number, s, row, low⟩ := reservations.allocated reserved
      intro n mem eq
      obtain ⟨d, md, id, at', _, _, count⟩ := h.toProjects.opening (fallback := i.localState) owned p.one mem
      have size : l.setting.image.nodes.length = l.im.nodes.val.length := List.length_map descriptor
      rw [size] at eq
      obtain rfl : d = owner := List.inj_on_of_nodup_map p.ids md declared (id.trans (eq.trans number.symm))
      have same := Option.some.inj ((here _ mem).1.symm.trans at')
      change _ < counters HostArm.payloads (i.localState n)
      rw [same, count, size]
      simpa [nextId, host, row] using low
    · intro n mem on
      apply absent
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, mem, List.mem_append_right _ ?_⟩)
      rw [(here _ mem).1]
      exact List.mem_flatMap.mpr ⟨_, List.mem_singleton_self _, List.mem_append_left _ (List.mem_append_right _ on)⟩
  · change (SwitchArm.packets l.x k.val).map _ = none
    rw [Option.map_eq_none_iff]
    by_contra some'
    obtain ⟨e, stored⟩ := Option.ne_none_iff_exists'.mp some'
    obtain ⟨inside, eq, _⟩ := start.entry stored
    exact missing.2 _ (image_packet inside) (UScalar.eq_of_val_eq eq)
  · rintro ⟨e, me, s, ms, eq⟩
    obtain ⟨d, md, id, _⟩ := start.listed e me s ms
    exact missing.2 d md (id.trans (UScalar.eq_of_val_eq eq))

include p start o made in
theorem Passed.attempts (checked : Reservations l.im) : Basis l.setting where
  checked := checked
  armed := rfl
  ticks := rfl
  pins := p.initial_pin start made
  segments := rfl
  attempts := by
    intro k n found missing
    obtain ⟨t, known, _⟩ := runImage_attempted found
    rcases (identified_iff.mp known).2 with loaded | fresh
    · obtain ⟨e, stored, _⟩ := Option.map_eq_some_iff.mp loaded
      obtain ⟨inside, eq, _⟩ := start.entry stored
      exact missing.2 _ (image_packet inside) (UScalar.eq_of_val_eq eq)
    · obtain ⟨f, reserved⟩ := missing.1
      obtain ⟨owner, declared, host, number, s, row, low⟩ := checked.allocated reserved
      exact fresh.1 (.inr ⟨owner, declared, number, by simpa [nextId, host, row] using low⟩)
  listed := l.listed
  original := p.initial_data start
  absent := p.missing start o made checked

end DispatchProof.Start
