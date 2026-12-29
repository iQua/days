import Proof.Dispatch.Covered
import Proof.Dispatch.Edges
import Proof.Dispatch.HostArm
import Proof.Dispatch.SprayPaths
import Proof.Spray.Channels

/-! # The validator's walks cover the packets of a run

`Wiring.covered` needs each hop of a packet's route in the validator's notebook.
Here this comes from what the run says of a stored packet: it is a packet of the
image, or its maker kept its size (`Edges.Fits`). `Walks` lists the walks of
`validate_packets_and_derive_delays` that this uses. -/

namespace DispatchProof.Wiring

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm
open Start (imagePath Offered entryOf sprays_iff)
open SprayProof (decodedLinks pathHops)

/-- **The validator walked the path of the packets of a flow** for at most `bytes` bytes: the path `via` of
    a sprayed packet, else the forward route for data and the reverse route for feedback. -/
def Walked {T : Type} (n : Notebook T) (last : T) (net : RustTime.image.SimulationImage) (via : Option spray.DecodedPath)
    (flow : event.FlowId) (data : Bool) (bytes : Nat) : Prop :=
  ∀ f, flowOf net flow = some f →
    ∃ (path : Slice event.LinkId) (terminal : event.NodeId) (least : U64) (bounded : Bool)
      (put : core.ops.function.FnMut T (event.LinkId × event.NodeId × U64 × Bool) Unit) (a b : T),
      (path.val, terminal) = trip via f data ∧ least.val ≤ bytes ∧ n.Notes put ∧
      validate.route.delays put net.links.deref path terminal least true bounded a = ok (.Ok (), b) ∧ n.Later b last

/-- The flow is sprayed: its data packets choose paths and their answers return along them. -/
def fanned (net : RustTime.image.SimulationImage) (flow : event.FlowId) : Bool :=
  net.spray.any fun plan => (entryOf plan flow).any (·.routed)

theorem sprays_fanned {net : RustTime.image.SimulationImage} {q : RustTime.image.PacketDescriptor} :
    sprays net q = (needsChoice q.kind && fanned net q.flow) := rfl

/-- **The validator noted each hop of all paths of a sprayed flow** for `bytes` bytes. `out'` are the hops that the
    shipped `collect_pair_forward_hops` lists, and `room` says that the list fits into memory. -/
def Fanned {T : Type} (n : Notebook T) (last : T) (net : RustTime.image.SimulationImage) (flow : event.FlowId) (data : Bool) (bytes : Nat) : Prop :=
  ∀ f, flowOf net flow = some f → ∀ plan s, net.spray = some plan → entryOf plan flow = some s →
    ∃ out out' : alloc.vec.Vec (event.LinkId × Option event.LinkId),
      out.length + 3 * plan.fabric.param_b.val * plan.fabric.param_b.val + 2 * plan.fabric.param_b.val + 3 ≤ Usize.max ∧
      spray.collect_pair_forward_hops plan.fabric (fromSlot s data) (toSlot s data) out = ok (true, out') ∧
      ∀ hop ∈ out'.val, ∃ (l : RustTime.image.LinkDescriptor) (u : event.NodeId) (m : U64),
        hop.1 = l.id ∧ net.links.deref.val[l.id.val]? = some l ∧
        (match hop.2 with
          | none => u = (if data then f.target else f.source)
          | some next => ∃ k, net.links.deref.val[next.val]? = some k ∧ k.id = next ∧ u = k.source) ∧
        n.needed last (l.id, u) ∧ n.limit last (l.id, u) = some m ∧ m.val ≤ linkDelayNs (TimeProof.link l) bytes

/-- **The walks of `validate_packets_and_derive_delays`.** It walks the path of each data
    and feedback packet of the image. For each sender that is not done it walks both
    routes, with the least size of a packet and of an answer. For a sprayed flow it notes the
    hops of every path in both directions. A flow with data in the image can also be answered.

    `early` is about a sprayed packet that has not left its source: it has no choice yet, so all paths of its flow are noted. -/
structure Walks {T : Type} (n : Notebook T) (last : T) (net : RustTime.image.SimulationImage) : Prop where
  given : ∀ q ∈ net.initial_packets.val, (factsOf q).travels → (sprays net q = true → imagePath net q.id ≠ none) →
    Walked n last net (imagePath net q.id) q.flow (decide (kindOf q.kind = .data)) q.size_bytes.val
  early : ∀ q ∈ net.initial_packets.val, sprays net q = true → imagePath net q.id = none →
    Fanned n last net q.flow (forward q.kind) q.size_bytes.val
  data : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ¬Idle g → fanned net g.flow = false →
    Walked n last net none g.flow true (fixedOf g).2.least
  fans : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ¬Idle g → fanned net g.flow = true →
    Fanned n last net g.flow true (fixedOf g).2.least
  answers : ∀ s ∈ net.host_states.val, ∀ row ∈ Edges.replies (receiversOf s) s.roce_selective,
    ((∃ h ∈ net.host_states.val, ∃ g ∈ h.generators.val, g.flow = row.1 ∧ ¬Idle g) ∨
      ∃ q ∈ net.initial_packets.val, q.flow = row.1 ∧ kindOf q.kind = .data) →
    if fanned net row.1 then Fanned n last net row.1 false row.2.val
    else Walked n last net none row.1 false row.2.val

theorem Walked.more {T : Type} {n : Notebook T} {last : T} {net : RustTime.image.SimulationImage} {via : Option spray.DecodedPath}
    {flow : event.FlowId} {data : Bool} {a b : Nat} (walked : Walked n last net via flow data a) (le : a ≤ b) :
    Walked n last net via flow data b := fun f found => by
  obtain ⟨path, terminal, least, bounded, put, s, t, same', small, rest⟩ := walked f found
  exact ⟨path, terminal, least, bounded, put, s, t, same', small.trans le, rest⟩

/-! ## The hops of a sprayed path -/

theorem link_read {links : Slice RustTime.image.LinkDescriptor} {id : event.LinkId} {k : RustTime.image.LinkDescriptor}
    (look : links.val[id.val]? = some k) (own : k.id = id) : validate.route.link_at links id = ok (some k) := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp look
  have index : (UScalar.cast .Usize id).val = id.val := by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have := links.len.hBounds
    have : links.len.val = links.val.length := Slice.len_val links
    simp only [UScalarTy.Usize_numBits_eq] at *
    omega
  have round : UScalar.cast .U64 (UScalar.cast .Usize id) = id := UScalar.eq_of_val_eq (by rw [slot_back, index])
  have here : UScalar.cast .Usize id < links.len := by simpa [UScalar.lt_equiv, index] using inside
  unfold validate.route.link_at
  simp only [lift, bind_ok, round, here, ↓reduceIte]
  rw [PfcControl.Validated.at_index (by rw [index]; exact look), bind_ok]
  simp [event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, own]

theorem hop_at {path : List event.LinkId} : ∀ {i : Nat} {id : event.LinkId}, path[i]? = some id → (id, path[i + 1]?) ∈ pathHops path := by
  induction path with
  | nil => intro i id at'; simp at at'
  | cons a rest ih =>
    intro i id at'
    cases rest with
    | nil => cases i with
      | zero => cases at'; exact List.mem_cons_self
      | succ i => simp at at'
    | cons b rest => cases i with
      | zero => cases at'; exact List.mem_cons_self
      | succ i => exact List.mem_cons_of_mem _ (ih (i := i) at')

/-- **Each path of a noted flow is noted.** -/
theorem Fanned.noted {T : Type} {n : Notebook T} {last : T} {net : RustTime.image.SimulationImage} {via : Choices} {bytes : Nat}
    {d : RustTime.image.PacketDescriptor} (fan : Fanned n last net d.flow (forward d.kind) bytes) (le : bytes ≤ d.size_bytes.val)
    (rates : ∀ l ∈ net.links.deref.val, 0 < l.rate_bps.val)
    (woven : ∀ plan, net.spray = some plan → Woven net plan)
    (path : ∀ f, flowOf net d.flow = some f → ∃ way, Offered net f (forward d.kind) way ∧ (trip (via d.id) f (forward d.kind)).1 = decodedLinks way) :
    Noted net via (n.limit last) (n.needed last) d := by
  intro f found
  obtain ⟨way, ⟨plan, s, rank, is, at', routed, run⟩, links⟩ := path f found
  obtain ⟨_, flow⟩ := flow_known found
  rw [flow] at at'
  obtain ⟨out, out', room, collect, each⟩ := fan f found plan s is at'
  obtain ⟨here, there⟩ := (woven plan is).charted.slots s (List.mem_of_getElem? at') routed
  obtain ⟨a, b⟩ := slot_bounds (forward d.kind) here there
  obtain ⟨out2, collect2, _, all⟩ := SprayProof.collect_pair_forward_hops_covers_all_ranks
    plan.fabric _ (woven plan is).joined.wired _ _ a b out room
  cases Completion.same (collect.symm.trans collect2)
  have small : (decodedLinks way).length ≤ Usize.max := by
    unfold SprayProof.decodedLinks
    have := way.links.property
    simp only [List.length_take]; scalar_tac
  refine ⟨Slice.from (decodedLinks way) small, if forward d.kind then f.target else f.source, ?_, fun step inside => ?_⟩
  · rw [Slice.from_val, ← links]; rfl
  · rw [Slice.from_val] at inside
    obtain ⟨l, u, m, first, look, next, need, limit, delay⟩ := each _ (all rank way run _ (hop_at (List.getElem?_eq_getElem inside)))
    dsimp only at first next
    refine ⟨l, u, m, ?_, look, ?_, need, limit, delay.trans (delay_mono l (rates l (List.mem_of_getElem? look)) le)⟩
    · rw [Slice.from_val, ← first]; exact List.getElem?_eq_getElem inside
    · have size : (Slice.from (decodedLinks way) small).len.val = (decodedLinks way).length := by
        rw [Slice.len_val, Slice.length, Slice.from_val]
      obtain ⟨more, add, value⟩ := StoreProof.succ_usize step (by omega)
      unfold validate.route.direct_target
      rw [add, bind_ok]
      dsimp only
      cases after : (decodedLinks way)[step.val + 1]? with
      | none =>
        have stop : ¬more < (Slice.from (decodedLinks way) small).len := by
          have := List.getElem?_eq_none_iff.mp after
          simp only [UScalar.lt_equiv, size, value]; omega
        rw [after] at next
        rw [ite_eq_right stop, next]
      | some id =>
        have go : more < (Slice.from (decodedLinks way) small).len := by
          have := (List.getElem?_eq_some_iff.mp after).1
          simp only [UScalar.lt_equiv, size, value]; exact this
        rw [after] at next
        obtain ⟨k, look', own, rfl⟩ := next
        rw [ite_eq_left go, PfcControl.Validated.at_index (by rw [Slice.from_val, value]; exact after), bind_ok, link_read look' own, bind_ok]
        simp [core.option.Option.expect, ofOption]

/-! ## The packets of the run -/

/-- **A declared channel covers each packet that is `used`.** `same'` is about a packet of the image that has
    its choice at the start or needs none, and `offered` about a packet with a path of its own. `stored` tells
    whether the packet is one of the image. -/
theorem covered_run {A Y : Type} {d : Driver A Rust Y} {image : SimulationImage (family (Role HostArm.Kept))}
    {net : RustTime.image.SimulationImage} {tables : Tables d image} {via : Choices} {used : Nat → Prop}
    {T : Type} {n : Notebook T} {last : T} {identity : Nat → Option SwitchArm.Facts}
    (tabled : Tabled d image net tables) (ledger : Used tables.channels (n.limit last) (n.needed last))
    (walks : Walks n last net) (listed : Listed image identity)
    (woven : ∀ plan, net.spray = some plan → Woven net plan)
    (first : ∀ f, fanned net f.id = true → f ∈ net.flows.deref.val → ∀ data,
      ∃ way, Offered net f data way ∧ (trip none f data).1 = decodedLinks way)
    (stored : ∀ p, used p → ∃ t, identity p = some t ∧
      ((∃ q ∈ net.initial_packets.val, q.id.val = p ∧ factsOf q = t ∧
        ((sprays net q = true → imagePath net q.id ≠ none) → via q.id = imagePath net q.id)) ∨ Edges.Fits net t))
    (offered : ∀ p : RustTime.image.PacketDescriptor, used p.id.val → Tells image p → ∀ way, via p.id = some way →
      fanned net p.flow = true ∧ ∀ f : RustTime.image.FlowDescriptor, f.id = p.flow → Offered net f (forward p.kind) way) :
    Covered image net via used := by
  refine covered tabled ledger fun p known tells lane => ?_
  obtain ⟨t, is, given⟩ := stored _ known
  have packet := listed.packet is
  have flow : t.flow = p.flow := UScalar.eq_of_val_eq (by rw [← tells.flow, packet])
  have size : t.size.val = p.size_bytes.val := by rw [← tells.size, listed.bytes is]
  have data : decide (t.kind = .data) = forward p.kind := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← tells.data, packet]
  have travels : t.travels := by unfold Facts.travels; rw [packet] at lane; exact lane
  -- A flow with all its paths noted.
  have fan {bytes : Nat} (all : Fanned n last net p.flow (forward p.kind) bytes)
      (least : bytes ≤ p.size_bytes.val) (on : fanned net p.flow = true) :
      Noted net via (n.limit last) (n.needed last) p := by
    refine all.noted least tabled.rates woven fun f found => ?_
    obtain ⟨mem, id⟩ := flow_known found
    cases way : via p.id with
    | some way' => exact ⟨way', (offered p known tells way' way).2 f id, rfl⟩
    | none =>
      obtain ⟨way', one, route⟩ := first f (id ▸ on) mem (forward p.kind)
      exact ⟨way', one, route⟩
  have plain (off : fanned net p.flow = false) : via p.id = none := by
    cases way : via p.id with
    | none => rfl
    | some way' => exact absurd (offered p known tells way' way).1 (by simp [off])
  have walk {v} (own : via p.id = v) (walked : Walked n last net v p.flow (forward p.kind) p.size_bytes.val) :
      Noted net via (n.limit last) (n.needed last) p := by
    refine noted (last := last) tabled.rates fun f found => ?_
    rw [own]; exact walked f found
  rcases given with ⟨q, mem, id, rfl, agree⟩ | fits
  · have id : q.id = p.id := UScalar.eq_of_val_eq id
    have flow : q.flow = p.flow := flow
    have size : q.size_bytes.val = p.size_bytes.val := size
    have data : decide (kindOf q.kind = .data) = forward p.kind := data
    by_cases has : sprays net q = true → imagePath net q.id ≠ none
    · have walked := walks.given q mem travels has
      rw [flow, size, data] at walked
      exact walk (id ▸ agree has) walked
    · obtain ⟨on, none'⟩ := Classical.not_imp.mp has
      have all := walks.early q mem on (not_not.mp none')
      rw [flow, forward_kind, data] at all
      rw [sprays_fanned, Bool.and_eq_true, flow] at on
      exact fan all size.le on.2
  · have fits := fits.2.2
    dsimp only at fits
    split at fits
    · rename_i kind
      obtain ⟨s, inS, g, inG, own, busy, least, _⟩ := fits
      have onward : forward p.kind = true := by rw [← data]; simp [kind]
      cases on : fanned net p.flow with
      | true =>
        have all := walks.fans s inS g inG busy (by rw [own, flow]; exact on)
        rw [own, flow] at all
        exact fan (by rw [onward]; exact all) (size ▸ least) on
      | false =>
        have walked := (walks.data s inS g inG busy (by rw [own, flow]; exact on)).more least
        rw [own, flow, size, ← onward] at walked
        exact walk (plain on) walked
    · rename_i kind
      obtain ⟨cause, ⟨s, inS, row⟩, _⟩ := fits
      have back : forward p.kind = false := by rw [← data]; simp [kind]
      have walked := walks.answers s inS _ row (cause.imp_left fun ⟨h, inH, g, inG, own, busy, _⟩ =>
        ⟨h, inH, g, inG, own, busy⟩)
      dsimp only at walked
      rw [flow, size, ← back] at walked
      cases on : fanned net p.flow with
      | true => exact fan (by simpa only [on, ite_true] using walked) le_rfl on
      | false => exact walk (plain on) (by simpa only [on, Bool.false_eq_true, ite_false] using walked)
    · rename_i kind
      simp [SwitchArm.Facts.travels, kind, PacketKind.deliveryLane] at travels
    · exact fits.elim
    · unfold SwitchArm.Facts.travels at travels
      cases kind : t.kind <;> simp_all [PacketKind.deliveryLane]

end DispatchProof.Wiring
