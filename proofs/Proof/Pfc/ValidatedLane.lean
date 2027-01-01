import Proof.Pfc.ValidatedTable

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc

abbrev LinkRead (L : Type) := core.ops.function.Fn L LinkId (Option LinkDescriptor)
abbrev SiteRead (S : Type) := core.ops.function.Fn S NodeId PhysicalLocation
abbrev PortRead (P : Type) := core.ops.function.Fn P NodeId Upstream
abbrev Insert (D K : Type) := core.ops.function.FnMut D K Bool

/-- Physical switch identifiers and host identifiers occupy distinct domains. -/
def location : PhysicalLocation → Nat
  | .Host n => 2 * n.val
  | .Switch n => 2 * n.val + 1

private theorem sameSite (x y : PhysicalLocation)
    (run : core.cmp.PartialEq.ne.trait_default
      PhysicalLocation.Insts.CoreCmpPartialEqPhysicalLocation x y = ok false) :
    x = y := by
  cases x <;> cases y <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      PhysicalLocation.Insts.CoreCmpPartialEqPhysicalLocation.eq,
      NodeId.Insts.CoreCmpPartialEqNodeId.eq, core.cmp.impls.PartialEqU64.eq] at run ⊢
  all_goals split at run <;> simp_all [lift, UScalar.eq_equiv]

private theorem sameNode (x y : NodeId)
    (run : core.cmp.PartialEq.ne.trait_default
      NodeId.Insts.CoreCmpPartialEqNodeId x y = ok false) : x = y := by
  simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    NodeId.Insts.CoreCmpPartialEqNodeId, NodeId.Insts.CoreCmpPartialEqNodeId.eq] using run

private theorem remote (k : EventKind)
    (run : core.cmp.PartialEq.ne.trait_default
      EventKind.Insts.CoreCmpPartialEqEventKind k .RemoteArrival = ok false) :
    k = .RemoteArrival := by
  have test : EventKind.Insts.CoreCmpPartialEqEventKind.eq k .RemoteArrival =
      ok (EventProof.kind k == .remoteArrival) := by cases k <;> rfl
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, test] at run
  cases k <;> simp [EventProof.kind] at run ⊢

private theorem port (u : Upstream) (forward : LinkDescriptor)
    (run : u.check forward = ok (.Ok ())) :
    u = .Host forward.id true ∨ u = .Switch (some forward.id) true := by
  cases u with
  | Host id state =>
    cases state <;> simp [Upstream.check, LinkId.Insts.CoreCmpPartialEqLinkId.eq] at run ⊢
    exact (UScalar.eq_equiv _ _).mpr run
  | Switch link state =>
    cases link <;> cases state <;>
      simp [Upstream.check, LinkId.Insts.CoreCmpPartialEqLinkId.eq] at run ⊢
    exact (UScalar.eq_equiv _ _).mpr run

variable {L S P D C : Type} {links : LinkRead L} {sites : SiteRead S}
    {ports : PortRead P} {l : L} {s : S} {u : LinkId → P} {controllers : Insert D (LinkId × NodeId)}
    {lanes : Insert C Usize} {before after : D} {unused used : C}
    {owner : NodeId} {m : PfcIngressState} {channels : Slice RemoteChannel}
    {controlled : LinkDescriptor} {delay : U64}

/-- Dense link IDs, the physical location table and the port view read
from the same validated node table. No connectivity assumption. -/
structure Hardware {L S P : Type} (links : LinkRead L) (sites : SiteRead S)
    (ports : PortRead P) (l : L) (s : S) (u : LinkId → P) where
  descriptors : Slice LinkDescriptor
  site : Nat → Nat
  upstream : LinkId → NodeId → Upstream
  link : ∀ id d, links.call l id = ok (some d) → d.id = id ∧ descriptors.val[id.val]? = some d
  place : ∀ n x, sites.call s n = ok x → site n.val = location x
  attachment : ∀ id n p, ports.call (u id) n = ok p → upstream id n = p

def reverseChannel (c : RemoteChannel) (id : LinkId) : DaysExecutor.RemoteChannel :=
  { TimeProof.serviceChannel c with lane := .pfc id.val }

/-- Per-monitor acceptance supplies the upstream PFC port, both physical
endpoints, the exact 64-byte delay and successful insertions of both
unique keys. The reverse link may be owned by a different co-located LP. -/
theorem lane_accepted (hw : Hardware links sites ports l s u)
    (run : lane links sites ports controllers lanes (owner, m) channels l s (u m.controlled_link) before unused =
      ok (.Ok (controlled, delay), after, used)) :
    controlled.id = m.controlled_link ∧
    hw.descriptors.val[m.controlled_link.val]? = some controlled ∧
    (hw.upstream m.controlled_link controlled.source = .Host controlled.id true ∨
      hw.upstream m.controlled_link controlled.source = .Switch (some controlled.id) true) ∧
    controllers.call_mut before (controlled.id, owner) = ok (true, after) ∧
    lanes.call_mut unused (UScalar.cast .Usize m.control_channel_index) = ok (true, used) ∧
    ∃ c reverse, channels.val[m.control_channel_index.val]? = some c ∧
      hw.descriptors.val[c.link.val]? = some reverse ∧ c.min_delay_ns = delay ∧
      reverse.delay_ns 64#u64 = ok (.Ok delay) ∧
      connected hw.site owner.val (TimeProof.link controlled) (TimeProof.link reverse)
        (reverseChannel c controlled.id) := by
  rw [lane] at run
  obtain ⟨o, input, run⟩ := bound run
  cases o with
  | none => simp at run
  | some forward =>
    obtain ⟨own, elsewhere, run⟩ := bound run
    cases own
    case true => simp at run
    obtain ⟨a, atTarget, run⟩ := bound run
    obtain ⟨b, atOwner, run⟩ := bound run
    obtain ⟨diff, near, run⟩ := bound run
    cases diff
    case true => simp at run
    obtain ⟨⟨fresh, mid⟩, inserted, run⟩ := bound run
    cases fresh
    case false => simp at run
    obtain ⟨p, upstream, run⟩ := bound run
    obtain ⟨accepted, checked, run⟩ := bound run
    cases accepted
    case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at run
    split at run
    · simp at run
    obtain ⟨c, selected, run⟩ := bound run
    obtain ⟨⟨claimed, final⟩, put, run⟩ := bound run
    cases claimed
    case false => simp at run
    obtain ⟨backward, found, run⟩ := bound run
    cases backward with
    | none => simp at run
    | some reverse =>
      obtain ⟨wrong, kind, run⟩ := bound run
      cases wrong
      case true => simp at run
      obtain ⟨wrong, sender, run⟩ := bound run
      cases wrong
      case true => simp at run
      obtain ⟨wrong, receiver, run⟩ := bound run
      cases wrong
      case true => simp at run
      obtain ⟨x, fromSite, run⟩ := bound run
      obtain ⟨wrong, startsAt, run⟩ := bound run
      cases wrong
      case true => simp at run
      obtain ⟨y, toSite, run⟩ := bound run
      obtain ⟨z, atSource, run⟩ := bound run
      obtain ⟨wrong, reaches, run⟩ := bound run
      cases wrong
      case true => simp at run
      obtain ⟨result, timing, run⟩ := bound run
      cases result with
      | Err => simp at run
      | Ok d =>
        simp only [bne_iff_ne] at run
        split at run
        · simp at run
        rename_i same
        simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := run
        obtain ⟨id, descriptor⟩ := hw.link _ _ input
        obtain ⟨backId, back⟩ := hw.link _ _ found
        have address := read selected
        rw [lane_width] at address
        refine ⟨id, descriptor, ?_, inserted, put,
          c, reverse, address, back, not_ne_iff.mp same, timing, ?_⟩
        · rw [hw.attachment _ _ _ upstream]
          exact port _ _ checked
        have elapsed := TimeProof.delay_ns_refines reverse 64#u64
        simp only [TimeProof.Refines, timing, show (64#u64).val = 64 from rfl] at elapsed
        split_ifs at elapsed <;> simp at elapsed
        have control := remote _ kind
        simp only [connected, reverseChannel, TimeProof.serviceChannel, control,
          TimeProof.link, decide_eq_true_eq]
        exact ⟨by rw [hw.place _ _ atTarget, hw.place _ _ atOwner, sameSite _ _ near],
          by rw [hw.place _ _ fromSite, hw.place _ _ atOwner, sameSite _ _ startsAt],
          by rw [hw.place _ _ toSite, hw.place _ _ atSource, sameSite _ _ reaches],
          congrArg UScalar.val backId.symm, congrArg UScalar.val (sameNode _ _ sender),
          congrArg UScalar.val (sameNode _ _ receiver), trivial,
          (congrArg UScalar.val (not_ne_iff.mp same)).trans elapsed⟩

/-- The only insertion outcome that can pass lane validation is a
fresh key. Both the controller and channel sets use this same law. -/
structure SetWrite {T K : Type} (put : Insert T K) where
  member : T → K → Prop
  fresh : ∀ t k t', put.call_mut t k = ok (true, t') →
    ¬member t k ∧ ∀ x, member t' x ↔ x = k ∨ member t x

/-- **A monitor watches the link of another LP**: the lane check refuses a link that starts at the monitor's own LP. -/
theorem lane_elsewhere (hw : Hardware links sites ports l s u)
    (run : lane links sites ports controllers lanes (owner, m) channels l s (u m.controlled_link) before unused =
      ok (.Ok (controlled, delay), after, used)) {forward : LinkDescriptor}
    (at' : hw.descriptors.val[m.controlled_link.val]? = some forward) : forward.source ≠ owner := by
  rw [lane] at run
  obtain ⟨o, input, run⟩ := bound run
  cases o with
  | none => simp at run
  | some found =>
    cases (Option.some.inj ((hw.link _ _ input).2.symm.trans at'))
    obtain ⟨own, elsewhere, run⟩ := bound run
    cases own
    case true => simp at run
    simpa [NodeId.Insts.CoreCmpPartialEqNodeId.eq] using elsewhere

abbrev Ingress := NodeId × PfcIngressState

def separate (a b : Ingress) : Prop :=
  (a.1 ≠ b.1 ∨ a.2.controlled_link ≠ b.2.controlled_link) ∧
    a.2.control_channel_index ≠ b.2.control_channel_index

inductive Installed {L S P D C : Type} (links : LinkRead L) (sites : SiteRead S)
    (ports : PortRead P) (controllers : Insert D (LinkId × NodeId)) (lanes : Insert C Usize)
    (l : L) (s : S) (u : LinkId → P) (channels : Slice RemoteChannel) :
    D → C → List Ingress → D → C → Prop
  | nil (d : D) (c : C) : Installed links sites ports controllers lanes l s u channels d c [] d c
  | cons {d e f : D} {a b c : C} {owner : NodeId} {m : PfcIngressState}
      {forward : LinkDescriptor} {delay : U64} {xs : List Ingress}
      (record : lane links sites ports controllers lanes (owner, m) channels l s (u m.controlled_link) d a =
        ok (.Ok (forward, delay), e, b))
      (rest : Installed links sites ports controllers lanes l s u channels e b xs f c) :
      Installed links sites ports controllers lanes l s u channels d a ((owner, m) :: xs) f c

theorem unique_lanes (hw : Hardware links sites ports l s u)
    (owners : SetWrite controllers) (claims : SetWrite lanes) {xs : List Ingress}
    (run : Installed links sites ports controllers lanes l s u channels before unused xs after used) :
    xs.Pairwise separate ∧
    ∀ x ∈ xs, ¬owners.member before (x.2.controlled_link, x.1) ∧
      ¬claims.member unused (UScalar.cast .Usize x.2.control_channel_index) := by
  induction run with
  | nil => simp
  | @cons d e f a b c n i link time tail first rest ih =>
    obtain ⟨id, _, _, controller, lane, _⟩ := lane_accepted hw first
    rw [id] at controller
    obtain ⟨newOwner, index⟩ := owners.fresh _ _ _ controller
    obtain ⟨newLane, claimed⟩ := claims.fresh _ _ _ lane
    have seen (x : Ingress) (mem : x ∈ tail) := ih.2 x mem
    refine ⟨List.pairwise_cons.mpr ⟨?_, ih.1⟩, ?_⟩
    · intro x mem
      obtain ⟨absent, free⟩ := seen x mem
      constructor
      · by_cases same : n = x.1
        · exact .inr (fun eq => absent ((index _).mpr (.inl (Prod.ext eq.symm same.symm))))
        · exact .inl same
      · intro same
        exact free ((claimed _).mpr (.inl (congrArg (UScalar.cast .Usize) same.symm)))
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨newOwner, newLane⟩
      · obtain ⟨absent, free⟩ := seen x later
        exact ⟨fun h => absent ((index _).mpr (.inr h)), fun h => free ((claimed _).mpr (.inr h))⟩

theorem same_ingress {xs : List Ingress} (distinct : xs.Pairwise separate)
    (here : (owner, m) ∈ xs) (n : NodeId) (i : PfcIngressState) (there : (n, i) ∈ xs)
    (same : n = owner) (link : i.controlled_link = m.controlled_link) : i = m := by
  subst n
  induction xs with
  | nil => contradiction
  | cons x tail ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp here with eq | later
    · subst x
      rcases List.mem_cons.mp there with eq | hit
      · exact (Prod.mk.inj eq).2
      · exact False.elim (((first _ hit).1.resolve_left (not_not.mpr rfl)) link.symm)
    · rcases List.mem_cons.mp there with eq | hit
      · subst x
        exact False.elim (((first _ later).1.resolve_left (not_not.mpr rfl)) link)
      · exact ih rest later hit

end PfcControl.Validated
