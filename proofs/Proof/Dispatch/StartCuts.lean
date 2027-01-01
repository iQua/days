import Proof.Dispatch.Fitting
import Proof.Dispatch.Lanes
import Proof.Dispatch.Returned
import Proof.Dispatch.RunStart
import Proof.Dispatch.SwiftReady

/-! # The packets that the image has already cut

A checkpoint can hold the header of a packet that a switch has cut before. `Cutting` lists what the validator
checks of such a packet, and of the events that its proof needs. From it follow the three facts about cuts that `Stage.start` asks for:
the model counts the header as cut before the start (`Cutting.loaded`), no packet has passed an LP that lies ahead of it
(`Cutting.history`), and the stored copies are those of the model (`Cutting.frames`). -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model SwitchArm
open HostArm (kindOf forward payloads ChosenRelayed Relayed)

/-- **The checks of the validator for cut packets.** `held` and `arrives` are `trim::held` and `trim::arrives`. `sized` is the row of
    `selective::packet` for a header, with the size to which the ports cut. `own` and `crossed` are rows of `validate_events`:
    only an arrival over a link comes from another LP, and that LP is the one before the target on the way of the packet. -/
structure Cutting (im : Image) (via : Wiring.Choices) : Prop where
  held : ∀ d ∈ im.nodes.val, ∀ y ∈ heldAt im d, ∀ q ∈ im.initial_packets.val, q.id.val = y.1 → kindOf q.kind = .roceTrimmed →
    ∀ f ∈ im.flows.val, f.id = q.flow → d.id ≠ f.source
  arrives : ∀ e ∈ im.initial_events.val, e.kind = .RemoteArrival → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
    kindOf q.kind = .roceTrimmed → ∀ n ∈ im.nodes.val, n.id = e.key.origin_node → n.kind = .Switch
  sized : ∀ q ∈ im.initial_packets.val, ∀ h, q.kind = .RoceTrimmed h → 0 < headerSize im ∧ Paired im q.flow ∧
    ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = q.flow ∧ ∃ r, g.kind = .Roce r ∧
      h.psn.val < r.pacer.total_bytes.val ∧ h.psn.val % r.pacer.mtu_bytes.val = 0 ∧
        q.size_bytes.val = min (headerSize im) (r.pacer.total_bytes.val - h.psn.val) ∧ q.size_bytes.val ≤ r.pacer.mtu_bytes.val
  own : ∀ e ∈ im.initial_events.val, e.kind ≠ .RemoteArrival → e.kind ≠ .RetransmissionTimeout → e.key.origin_node = e.target
  crossed : ∀ e ∈ im.initial_events.val, e.kind = .RemoteArrival → ∀ q ∈ im.initial_packets.val, q.id = e.payload →
    forward q.kind = true → ∀ path terminal, Way im (via q.id) q path terminal →
      ∃ front back, Route.lps im.links.deref path.val terminal = front ++ e.key.origin_node :: e.target :: back

variable {im : Image} {via : Wiring.Choices} {bits : SentBits} {c' : Caches} {net : SimulationImage (family (Role HostArm.Kept))}
  {fallback : (n : NodeDescriptor) → RoleState (family (Role HostArm.Kept)) n.kind} {mode : scalar.ObservationMode} {x : State}

/-- **The size of the attempt that was cut**, and it ended at a packet boundary. -/
theorem Cutting.attempt (cutting : Cutting im via) (single : Edges.Single im) {q : Packet} (mem : q ∈ im.initial_packets.val)
    {h : image.RoceTrimmedHeader} (cut : q.kind = .RoceTrimmed h) :
    q.size_bytes.val = min (headerSize im) (originalBytes im q.flow h.psn.val).val ∧
      HostArm.Edged im q.flow (h.psn.val + (originalBytes im q.flow h.psn.val).val) := by
  obtain ⟨_, ⟨s', ms', r', recorded', flow'⟩, s, ms, g, mg, flow, r, kind, inside, place, length, small⟩ := cutting.sized q mem h cut
  have bytes : (originalBytes im q.flow h.psn.val).val = min r.pacer.mtu_bytes.val (r.pacer.total_bytes.val - h.psn.val) := by
    rw [← flow]
    exact Edges.attempt_bytes single ms mg (token := r.pacing_timer_payload) (by simp only [HostArm.fixedOf, kind]) (fun all => all s' ms' r' recorded' (flow ▸ flow')) _
  refine ⟨by omega, fun s₁ ms₁ g₁ mg₁ flow₁ => ?_⟩
  obtain rfl := single s₁ ms₁ g₁ mg₁ s ms g mg (flow₁.trans flow.symm)
  refine ⟨fun size total grid' => ?_, fun t tcp => by rw [kind] at tcp; cases tcp⟩
  simp only [HostArm.grid, kind, Option.some.injEq, Prod.mk.injEq] at grid'
  obtain ⟨rfl, rfl⟩ := grid'
  exact next_edge (.inr place) bytes inside.le

/-- The routes of an accepted image have only switches behind their first link. -/
theorem Routed.relayed (routed : Routed im) (ids : validate.structure.node_ids im.nodes.deref = ok (.Ok ()))
    (nodes : im.nodes.val.map descriptor = net.nodes) : Relayed net im := by
  intro f mem path listed l inside n declared named
  rw [← nodes] at declared
  obtain ⟨e, own, rfl⟩ := List.mem_map.mp declared
  have := routed.relays ids f (by simpa [slice_val] using mem) path listed l inside e own (UScalar.eq_of_val_eq named)
  simp [descriptor, role, this]

section Facts

variable (cutting : Cutting im via) (stands : Stands im via) (h : Imports bits im c' net) (distinct : ∀ q, (Wiring.courseOf net im via q).Nodup)
  {A X Y : Type} {d : Driver A X Y} {t : Tables d net} (tabled : Wiring.Tabled d net im t) (decoded : Wiring.Decoded net im via)
  (relayed : Relayed net im) (steers : ChosenRelayed net im via) (flows : (im.flows.val.map (·.id.val)).Nodup)
  (packets : (im.initial_packets.val.map (·.id.val)).Nodup)

include cutting stands h tabled decoded relayed steers flows packets in
/-- **Only a switch holds a cut packet.** -/
theorem Cutting.at_switch {n : image.NodeDescriptor} (own : n ∈ im.nodes.val) {q : Packet} (mem : q ∈ im.initial_packets.val)
    (cut : kindOf q.kind = .roceTrimmed) {w : Bool} (holds : (q.id.val, w) ∈ heldAt im n) : n.kind = .Switch := by
  obtain ⟨q', mem', id, path, terminal, step, way, leaves⟩ := stands.held n own _ holds
  cases List.inj_on_of_nodup_map packets mem mem' id.symm
  have inside := held_import stands.raised mem holds
  have lane : (kindOf q.kind).deliveryLane = some .service := by rw [cut]; rfl
  have course := follows (via := via) h flows q inside lane path terminal way (leaving_some leaves)
  have ident := h.packets q inside
  cases kind : n.kind with
  | Switch => rfl
  | Host =>
  exfalso
  have next : ∃ b, Next (Wiring.courseOf net im via) q.id.val n.id.val b := by
    have shape := Placed.leaving (terminal := terminal) leaves
    cases tail : Route.lps im.links.deref (path.val.drop (step.val + 1)) terminal with
    | nil => simp [Route.lps] at tail
    | cons b back =>
      rw [tail] at shape
      exact ⟨b.val, _, back.map (·.val), by rw [course, shape, List.map_append, List.map_cons, List.map_cons]⟩
  obtain ⟨b, next⟩ := next
  have declared : descriptor n ∈ net.nodes := h.nodes ▸ List.mem_map_of_mem own
  have first := relayed.first steers declared (by simp [descriptor, kind]; rfl) (show Next _ _ (descriptor n).id b from next)
  obtain ⟨f, mf, flow, _⟩ := way
  have data : (net.packetIdentity q.id.val).kind = .data := by rw [ident]; exact originalOf_header cut
  rw [Wiring.origin tabled decoded (by simpa [slice_val] using mf) (by rw [ident]; exact (congrArg UScalar.val flow).symm)
    (by rw [data]; rfl), data] at first
  exact cutting.held n own _ holds q mem rfl cut f mf flow (UScalar.eq_of_val_eq (by simpa [descriptor] using first.symm))

variable (positions : Positions im (Wiring.courseOf net im via)) (lanes : Lanes im) (claims : Claims im)
  (quiet : ∀ e ∈ im.initial_events.val, e.kind ≠ .TxReady) (keys : InitialKeysCanonical net) (roles : InitialEventsRoleCorrect net) (ids : UniqueNodeIds net)
  (targets : ∀ e ∈ im.initial_events.val, ∃ n ∈ im.nodes.val, n.id.val = e.target.val)
  (owned : ExactStateOwnership net) (one : OneQueue im)
  (loose : ∀ q ∈ imported im, kindOf q.kind = .roceTrimmed → Loose im q → q.id.val ∈ initialPayloadIds net) (single' : Edges.Single im)

include h keys in
/-- The LP that an event of the image comes from. -/
theorem Imports.sender {e : Raw} (mem : e ∈ im.initial_events.val) : ∃ n ∈ im.nodes.val, n.id = e.key.origin_node := by
  obtain ⟨m, declared, id⟩ := (keys (project (bitOf im) e) (by rw [h.events]; exact List.mem_map_of_mem mem)).2
  rw [← h.nodes] at declared
  obtain ⟨n, own, rfl⟩ := List.mem_map.mp declared
  exact ⟨n, own, UScalar.eq_of_val_eq id⟩

include h one in
/-- The LP holds in the model what it holds in the image. -/
theorem Imports.copies_at {n : NodeDescriptor} (declared : n ∈ net.nodes) {s : RoleState (family (Role HostArm.Kept)) n.kind} (here : stateAt? net n = some s) :
    ∃ e ∈ im.nodes.val, n = descriptor e ∧ ∀ p, p ∈ s.wireCopies ↔ ∃ w, (p, w) ∈ heldAt im e := by
  obtain ⟨e, own, rfl, r, at', rfl⟩ := h.toProjects.state declared here
  refine ⟨e, own, rfl, fun p => ?_⟩
  simp only [(row_at one at').mem_iff]
  simp [RoleState.wireCopies, decode, or_comm]

include cutting stands h tabled decoded relayed steers flows packets positions lanes claims quiet keys targets owned one loose ids in
/-- **The model can count a cut packet of the image as cut before the start.** -/
theorem Cutting.counted {q : Packet} (inside : q ∈ imported im) (cut : kindOf q.kind = .roceTrimmed) :
    CutMap.Imported net q.id.val := by
  have mem := image_packet inside
  have at' {n : image.NodeDescriptor} (own : n ∈ im.nodes.val) {w : Bool} (holds : (q.id.val, w) ∈ heldAt im n) : n.kind = .Switch :=
    cutting.at_switch stands h tabled decoded relayed steers flows packets own mem cut holds
  have same' {q' : Packet} (mem' : q' ∈ im.initial_packets.val) (id : q'.id.val = q.id.val) : q' = q :=
    List.inj_on_of_nodup_map packets mem' mem id
  have switch {n : image.NodeDescriptor} (own : n ∈ im.nodes.val) (kind : n.kind = .Switch) : HasRole net n.id.val .switch :=
    ⟨descriptor n, h.nodes ▸ List.mem_map_of_mem own, rfl, by simp [descriptor, role, kind]⟩
  refine ⟨by rw [h.packets q inside]; exact originalOf_header cut, ?_, ?_, ?_⟩
  · by_cases alone : Loose im q
    · exact loose q inside cut alone
    unfold Loose at alone
    rw [not_and_or] at alone
    push Not at alone
    rcases alone with ⟨n, own, waits⟩ | ⟨e, me, kind, is⟩
    · have declared : descriptor n ∈ net.nodes := h.nodes ▸ List.mem_map_of_mem own
      obtain ⟨s, here⟩ := declared_state owned declared
      obtain ⟨n', own', eq, holds⟩ := h.copies_at one declared here
      have : n = n' := by
        refine List.inj_on_of_nodup_map (f := fun n : image.NodeDescriptor => n.id.val) ?_ own own' (congrArg NodeDescriptor.id eq)
        have := ids; unfold UniqueNodeIds at this
        rw [← h.nodes, List.map_map] at this
        exact this
      subst this
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, declared, List.mem_append_right _ ?_⟩)
      rw [here]
      exact List.mem_flatMap.mpr ⟨s, by simp, List.mem_append_left _ ((holds _).mpr ⟨true, waits⟩)⟩
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨project (bitOf im) e, List.mem_filter.mpr ⟨?_, ?_⟩, is⟩)
      · rw [h.events]; exact List.mem_map_of_mem me
      · rcases kind with kind | kind | ⟨kind, _⟩ <;> simp [project, wire, kind, EventProof.kind]
  · intro b pending is real
    rw [h.events] at pending
    obtain ⟨e, me, rfl⟩ := List.mem_map.mp pending
    have id : q.id = e.payload := UScalar.eq_of_val_eq is.symm
    cases kind : e.kind with
    | TxReady => exact absurd kind (quiet e me)
    | RetransmissionTimeout => exact absurd (by simp [project, wire, kind, EventProof.kind]) real
    | PacketArrival =>
      obtain ⟨q', mem', id', _, _, _, check⟩ := lanes.inputs e me kind
      cases same' mem' (congrArg UScalar.val (id'.trans id.symm))
      exact absurd (Check.input check).1 (by rw [cut]; decide)
    | PacingTimer =>
      obtain ⟨q', mem', id', token | ⟨_, plain⟩⟩ := claims e me kind
      · cases same' mem' (congrArg UScalar.val (id'.trans id.symm))
        exact absurd token (by rw [cut]; decide)
      · cases same' mem' (congrArg UScalar.val (id'.trans id.symm))
        rcases plain with k | k <;> rw [k] at cut <;> cases cut
    | RemoteArrival =>
      obtain ⟨n, own, origin⟩ := h.sender keys me
      have kind' := cutting.arrives e me kind q mem id cut n own origin
      refine ⟨?_, .inl (by simp [project, wire, kind, EventProof.kind])⟩
      have := switch own kind'
      rwa [origin] at this
    | TxComplete =>
      obtain ⟨n, own, target⟩ := targets e me
      have kind' := at' own (w := false) (by rw [id]; exact positions.serving e me kind n own target)
      refine ⟨?_, .inr (by simp [project, wire, kind, EventProof.kind])⟩
      have := switch own kind'
      rw [target, ← cutting.own e me (by rw [kind]; decide) (by rw [kind]; decide)] at this
      exact this
  · intro m declared s here holds
    obtain ⟨n, own, rfl, same''⟩ := h.copies_at one declared here
    obtain ⟨w, holds⟩ := (same'' _).mp holds
    simp [descriptor, role, at' own holds]

/-! ## The first state -/

variable {source : Nat → Option CutSource} (start : Starts im mode x) (cuts : CutMap net (Wiring.courseOf net im via) source)
  (first : ∀ p, source p = some .imported ↔ IsHeader x p) (size : ∀ t, net.trimming = some t → t.sizeBytes = headerSize im)
  (trims : 0 < headerSize im → net.trimming ≠ none)

/-- A stored header is a cut packet of the image. -/
theorem Starts.header (start : Starts im mode x) {p : Nat} : IsHeader x p ↔ ∃ q ∈ imported im, q.id.val = p ∧ kindOf q.kind = .roceTrimmed := by
  constructor
  · rintro ⟨e, stored, cut⟩
    exact ⟨e.descriptor, (start.entry stored).1, (start.entry stored).2.1, cut⟩
  · rintro ⟨q, inside, rfl, cut⟩
    obtain ⟨e, stored, rfl⟩ := start.stored inside
    exact ⟨e, stored, cut⟩

include cutting stands h tabled decoded relayed steers flows packets positions lanes claims quiet keys targets owned one loose ids start cuts first trims in
/-- **The packets that are cut before the start are the stored headers.** -/
theorem Cutting.loaded (p : Nat) : net.cut p = some .imported ↔ IsHeader x p := by
  constructor
  · intro cut
    rcases cuts.cases_cut cut with ⟨_, is, _⟩ | ⟨_, _, _, is, _⟩
    · exact (first p).mp is
    · cases is
  · intro header
    obtain ⟨q, inside, rfl, cut⟩ := start.header.mp header
    obtain ⟨c, kind⟩ : ∃ c, q.kind = .RoceTrimmed c := by cases k : q.kind <;> rw [k] at cut <;> first | exact ⟨_, rfl⟩ | cases cut
    exact cuts.imported (trims (cutting.sized q (image_packet inside) c kind).1) ((first _).mpr header)
      (cutting.counted stands h tabled decoded relayed steers flows packets positions lanes claims quiet keys ids targets owned one loose inside cut)

include cutting stands h tabled decoded relayed steers flows packets positions lanes claims quiet keys targets owned one loose ids start cuts first trims size single' in
/-- **The stored copies of the start are those of the model.** -/
theorem Cutting.frames (oracle : DescriptorOracleWellFormed net) : InitialFrames im net := by
  refine .of_entries h.copies oracle fun q inside => ?_
  have loaded := cutting.loaded stands h tabled decoded relayed steers flows packets positions lanes claims quiet keys ids targets owned one loose start cuts first trims q.id.val
  have ident := h.packets q inside
  by_cases cut : kindOf q.kind = .roceTrimmed
  · have is := loaded.mpr (start.header.mpr ⟨q, inside, rfl, cut⟩)
    obtain ⟨c, kind⟩ : ∃ c, q.kind = .RoceTrimmed c := by cases k : q.kind <;> rw [k] at cut <;> first | exact ⟨_, rfl⟩ | cases cut
    have length := (cutting.attempt single' (image_packet inside) kind).1
    unfold SimulationImage.cut at is
    cases setting : net.trimming with
    | none => simp [setting] at is
    | some t =>
      rw [setting, Option.bind_some] at is
      simp only [initialCopy, setting, is, beq_self_eq_true, ite_true, ident, PacketIdentity.header, size t setting]
      simp [originalOf, copyOf, factsOf, Facts.original, kind, kindOf, edgeOf, length]
  · have whole : net.cut q.id.val ≠ some .imported := fun is => by
      obtain ⟨q', inside', id, cut'⟩ := start.header.mp (loaded.mp is)
      cases List.inj_on_of_nodup_map packets (image_packet inside') (image_packet inside) id
      exact cut cut'
    have plain : initialCopy net q.id.val = net.packetIdentity q.id.val := by
      unfold initialCopy
      unfold SimulationImage.cut at whole
      cases setting : net.trimming with
      | none => rfl
      | some t =>
        rw [setting, Option.bind_some] at whole
        simp [whole]
    rw [plain, ident, originalOf_intact cut]; rfl

include cutting stands h distinct flows positions keys in
/-- **Each pending packet in transmission has its arrival and its completion from one LP.** -/
theorem Cutting.flight {T1 : Type} {siblings : core.ops.function.Fn T1 (Raw × Raw) Bool} {s1 : T1}
    (single : Placed.Single siblings s1 im.initial_events.val) (pairs : Siblings im via siblings s1) :
    InFlight net (prepared net fallback) := by
  have paired : ∀ b ∈ (prepared net fallback).pending, b.kind = .txComplete →
      ∃ a ∈ (prepared net fallback).pending, PairedWith b a := by
    intro b mem done
    obtain ⟨e, me, rfl⟩ := h.pending mem
    have kind := completes.mp done
    obtain ⟨a, ma, kindA, same⟩ := single.arrives e me kind
    obtain ⟨_, _, _, _, _, _, sent⟩ := pairs e me kind a (single.siblings e me a ma kind kindA same.symm)
    have sent := Placed.one_transmission sent
    refine ⟨project (bitOf im) a, ?_, by simp [project, wire, kindA, EventProof.kind], same, sent.later, ?_⟩
    · change _ ∈ net.initialEvents
      rw [h.events]; exact List.mem_map_of_mem ma
    · exact congrArg UScalar.val ((cutting.own e me (by rw [kind]; decide) (by rw [kind]; decide)).trans sent.origin)
  refine ⟨fun b mem => (keys b mem).1, fun b mem done => ?_,
    fun b mem done => .inl (paired b mem done), fun b mem done _ => .inl (paired b mem done)⟩
  obtain ⟨e, me, rfl⟩ := h.pending mem
  have kind := completes.mp done
  exact congrArg UScalar.val (cutting.own e me (by rw [kind]; decide) (by rw [kind]; decide))

include cutting stands h distinct flows packets roles ids quiet in
/-- **A data packet that comes from a switch is in service there, or on the link behind it.** -/
theorem Cutting.link : ∀ b ∈ net.initialEvents, b.kind ≠ .retransmissionTimeout → (net.packetIdentity b.payload).kind = .data →
    HasRole net b.key.originNode .switch →
      b.kind = .txComplete ∨ b.kind = .remoteArrival ∧ After (Wiring.courseOf net im via) b.payload b.key.originNode b.target := by
  intro b mem real data ⟨m, declared, id, switch⟩
  rw [h.events] at mem
  obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
  have host (own : e.key.origin_node = e.target) (kind : e.kind = .PacketArrival ∨ e.kind = .PacingTimer) : False := by
    obtain ⟨n, declared', target, supports⟩ := roles _ (by rw [h.events]; exact List.mem_map_of_mem me)
    have : m = n := List.inj_on_of_nodup_map ids declared declared' (by rw [id, ← target]; exact congrArg UScalar.val own)
    subst this
    rw [switch] at supports
    rcases kind with kind | kind <;> simp [project, wire, kind, EventProof.kind, roleSupports] at supports
  cases kind : e.kind with
  | TxReady => exact absurd kind (quiet e me)
  | RetransmissionTimeout => exact absurd (by simp [project, wire, kind, EventProof.kind]) real
  | TxComplete => exact .inl (by simp [project, wire, kind, EventProof.kind])
  | PacketArrival => exact (host (cutting.own e me (by rw [kind]; decide) (by rw [kind]; decide)) (.inl kind)).elim
  | PacingTimer => exact (host (cutting.own e me (by rw [kind]; decide) (by rw [kind]; decide)) (.inr kind)).elim
  | RemoteArrival =>
    refine .inr ⟨by simp [project, wire, kind, EventProof.kind], ?_⟩
    change After _ e.payload.val e.key.origin_node.val e.target.val
    change (net.packetIdentity e.payload.val).kind = .data at data
    obtain ⟨q, mq, is, over⟩ := stands.brought e me (.inl kind)
    have inside := placed_import mq (is ▸ brought_placed me (.inl kind))
    rw [← is] at data ⊢
    have ident := h.packets q inside
    have onward : forward q.kind = true := by
      rw [← originalOf_forward im q, ← ident]; exact decide_eq_true data
    have lane : (kindOf q.kind).deliveryLane = some .service := by
      rw [← originalOf_lane im q, ← ident, data]; rfl
    obtain ⟨path, terminal, way, some', _⟩ := over lane
    obtain ⟨front, back, shape⟩ := cutting.crossed e me kind q mq is onward path terminal way
    refine Next.after (distinct _) ⟨front.map (·.val), back.map (·.val), ?_⟩
    rw [follows (via := via) h flows q inside lane path terminal way some', shape]
    simp

end Facts

/-! ## The packets of the start as attempts -/

/-- **Each packet of the start is one of the image**, and its attempt ended at a packet boundary. -/
theorem Cutting.given (cutting : Cutting im via) (single : Edges.Single im) (fit : Fit im) (sequenced : Sequenced im) {q : Packet}
    (mem : q ∈ im.initial_packets.val) : Given im ((factsOf q).original im) := by
  refine ⟨⟨q, mem, rfl⟩, fun n ends => ?_⟩
  rw [Facts.original_flow]
  by_cases cut : kindOf q.kind = .roceTrimmed
  · obtain ⟨c, kind⟩ : ∃ c, q.kind = .RoceTrimmed c := by cases k : q.kind <;> rw [k] at cut <;> first | exact ⟨_, rfl⟩ | cases cut
    have edge := (cutting.attempt single mem kind).2
    simp only [Facts.original, factsOf, kind, kindOf, edgeOf, ite_true, Option.getD_some, Option.some.injEq] at ends
    exact ends ▸ edge
  · rw [Facts.intact (show (factsOf q).kind ≠ .roceTrimmed from cut)] at ends
    exact fit.edged sequenced mem ends

/-- An attempt goes over links exactly if its header does. -/
theorem travels_original {t : SwitchArm.Facts} : (t.original im).travels ↔ t.travels := by
  unfold Facts.travels
  rw [Facts.original_kind]
  split
  · rename_i cut; rw [cut]; exact Iff.rfl
  · rfl

theorem identity_travels {o : Option (StoreSpec.Entry Packet)} (has : ∃ t, o.map (fun e => factsOf e.descriptor) = some t ∧ t.travels) :
    ∃ t, o.map (fun e => (factsOf e.descriptor).original im) = some t ∧ t.travels := by
  obtain ⟨t, is, on⟩ := has
  obtain ⟨e, rfl, rfl⟩ := Option.map_eq_some_iff.mp is
  exact ⟨_, rfl, travels_original.mpr on⟩

end DispatchProof.Start
