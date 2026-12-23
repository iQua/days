import Proof.Credit.Units
import Proof.Pfc.ValidatedLane

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open PfcControl.Validated (LinkRead SiteRead SetWrite location bound read lane_width)
open CreditSpec

abbrev GrantRead (P : Type) :=
  core.ops.function.Fn P (NodeId × LinkId) (Option CreditEgressState)

/-- Dense descriptor indexing, physical identity and unfiltered table
lookups. The extracted validator decides which entries must match. -/
structure Hardware {L S P : Type} (links : LinkRead L) (sites : SiteRead S)
    (ports : GrantRead P) (l : L) (s : S) (u : P) where
  descriptors : Slice LinkDescriptor
  site : Nat → Nat
  upstream : NodeId → LinkId → Option CreditEgressState
  link : ∀ id d, links.call l id = ok (some d) → d.id = id ∧ descriptors.val[id.val]? = some d
  place : ∀ n x, sites.call s n = ok x → site n.val = location x
  attachment : ∀ n k p, ports.call u (n, k) = ok p → upstream n k = p

private theorem localSite (x y : PhysicalLocation)
    (eq : core.cmp.PartialEq.ne.trait_default
      PhysicalLocation.Insts.CoreCmpPartialEqPhysicalLocation x y = ok false) : x = y := by
  cases x <;> cases y <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      PhysicalLocation.Insts.CoreCmpPartialEqPhysicalLocation.eq,
      NodeId.Insts.CoreCmpPartialEqNodeId.eq, core.cmp.impls.PartialEqU64.eq] at eq ⊢
  all_goals split at eq <;> simp_all [lift, UScalar.eq_equiv]

private theorem localNode (x y : NodeId)
    (eq : core.cmp.PartialEq.ne.trait_default
      NodeId.Insts.CoreCmpPartialEqNodeId x y = ok false) : x = y := by
  simpa [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    NodeId.Insts.CoreCmpPartialEqNodeId, NodeId.Insts.CoreCmpPartialEqNodeId.eq] using eq

private theorem remote (k : EventKind)
    (run : core.cmp.PartialEq.ne.trait_default
      EventKind.Insts.CoreCmpPartialEqEventKind k .RemoteArrival = ok false) :
    k = .RemoteArrival := by
  cases k <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    EventKind.Insts.CoreCmpPartialEqEventKind.eq] at run ⊢ <;> contradiction

def laneView (site : Nat → Nat) (r : LinkDescriptor) (c : RemoteChannel) : Lane :=
  ⟨c.source.val, c.target.val, site r.source.val, site r.target.val,
    c.event_kind matches .RemoteArrival, c.min_delay_ns.val⟩

variable {L S P D C : Type} {links : LinkRead L} {sites : SiteRead S}
    {ports : GrantRead P} {l : L} {s : S} {u : P} {controllers : PfcControl.Validated.Insert D (LinkId × NodeId)}
    {lanes : PfcControl.Validated.Insert C Usize} {before after : D} {unused used : C}
    {owner : NodeId} {m : CreditIngressState} {channels : Slice RemoteChannel}
    {controlled : LinkDescriptor} {egress : CreditEgressState}

set_option maxHeartbeats 800000 in
/-- The real downstream tracker and the single upstream grant agree
on units. The lane leads back to that owner on a physical reverse link
with the serialization and propagation delay of the whole frame. -/
theorem lane_accepted (hw : Hardware links sites ports l s u)
    (run : credit.lane links sites ports controllers lanes (owner, m) channels l s u before unused =
      ok (.Ok (controlled, egress), after, used)) :
    controlled.id = m.controlled_link ∧
    hw.descriptors.val[m.controlled_link.val]? = some controlled ∧
    controllers.call_mut before (controlled.id, owner) = ok (true, after) ∧
    lanes.call_mut unused (UScalar.cast .Usize m.control_channel_index) = ok (true, used) ∧
    hw.upstream controlled.source controlled.id = some egress ∧
    (grant egress).valid m.coalesce_units.val ∧ egress.unit_bytes = m.unit_bytes ∧
    egress.available_credits.val ≤ egress.initial_credits.val ∧
    hw.site controlled.target.val = hw.site owner.val ∧
    ∃ c reverse, channels.val[m.control_channel_index.val]? = some c ∧
      hw.descriptors.val[c.link.val]? = some reverse ∧ c.link = reverse.id ∧
      c.event_kind = .RemoteArrival ∧
      (laneView hw.site reverse c).valid owner.val controlled.source.val (hw.site owner.val)
        (hw.site controlled.source.val) (DaysExecutor.linkDelayNs (TimeProof.link reverse) frameBytes) := by
  rw [credit.lane] at run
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
    simp only [uncurry, ↓reduceIte] at run
    by_cases zero : m.unit_bytes = 0#u64
    · simp [zero] at run
    by_cases threshold : m.coalesce_units = 0#u64
    · simp [zero, threshold] at run
    simp only [zero, threshold, ↓reduceIte] at run
    obtain ⟨port, upstream, run⟩ := bound run
    cases port with
    | none => simp at run
    | some c =>
      simp only [valid_egress, bind_ok, decide_eq_true_eq, bne_iff_ne, lift] at run
      by_cases grantOk : 0 < c.initial_credits.val ∧ 0 < c.unit_bytes.val ∧
          c.available_credits.val ≤ c.initial_credits.val
      case neg => simp [grantOk] at run
      by_cases units : c.unit_bytes ≠ m.unit_bytes
      · simp [grantOk, units] at run
      by_cases upper : m.coalesce_units > c.initial_credits
      · simp [grantOk, units, upper] at run
      by_cases inside : UScalar.cast .Usize m.control_channel_index ≥ Slice.len channels
      · simp only [grantOk, units, upper, inside, true_and, ↓reduceIte] at run
        simp at run
      simp only [grantOk, units, upper, inside, true_and, ↓reduceIte] at run
      obtain ⟨⟨claimed, final⟩, put, run⟩ := bound run
      cases claimed
      case false => simp at run
      obtain ⟨ch, selected, run⟩ := bound run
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
          simp only at run
          split at run
          · simp at run
          rename_i same
          simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := run
          obtain ⟨id, descriptor⟩ := hw.link _ _ input
          obtain ⟨backId, back⟩ := hw.link _ _ found
          have address := read selected
          rw [lane_width] at address
          have control := remote _ kind
          refine ⟨id, descriptor, inserted, put, hw.attachment _ _ _ upstream,
            ⟨grantOk.1, grantOk.2.1, ?_, ?_⟩, not_ne_iff.mp units, grantOk.2.2,
            by rw [hw.place _ _ atTarget, hw.place _ _ atOwner, localSite _ _ near],
            ch, reverse, address, back, backId.symm, control, ?_⟩
          · simp only [UScalar.eq_equiv, show (0#u64).val = 0 from rfl] at threshold
            omega
          · simp only [gt_iff_lt, UScalar.lt_equiv] at upper
            exact Nat.le_of_not_gt upper
          rw [CREDIT_RETURN_FRAME_BYTES] at timing
          have elapsed := TimeProof.delay_ns_refines reverse 64#u64
          simp only [TimeProof.Refines, timing, show (64#u64).val = 64 from rfl]
            at elapsed
          split_ifs at elapsed <;> simp at elapsed
          simp only [Lane.valid, laneView, control, frameBytes]
          exact ⟨congrArg UScalar.val (localNode _ _ sender),
            congrArg UScalar.val (localNode _ _ receiver), trivial,
            by rw [hw.place _ _ fromSite, hw.place _ _ atOwner, localSite _ _ startsAt],
            by rw [hw.place _ _ toSite, hw.place _ _ atSource, localSite _ _ reaches],
            (congrArg UScalar.val (not_ne_iff.mp same)).trans elapsed⟩

/-- **A monitor watches the link of another LP**: the lane check refuses a link that starts at the monitor's own LP. -/
theorem lane_elsewhere (hw : Hardware links sites ports l s u)
    (run : credit.lane links sites ports controllers lanes (owner, m) channels l s u before unused =
      ok (.Ok (controlled, egress), after, used)) {forward : LinkDescriptor}
    (at' : hw.descriptors.val[m.controlled_link.val]? = some forward) : forward.source ≠ owner := by
  rw [credit.lane] at run
  obtain ⟨o, input, run⟩ := bound run
  cases o with
  | none => simp at run
  | some found =>
    cases (Option.some.inj ((hw.link _ _ input).2.symm.trans at'))
    obtain ⟨own, elsewhere, run⟩ := bound run
    cases own
    case true => simp at run
    simpa [NodeId.Insts.CoreCmpPartialEqNodeId.eq] using elsewhere

end CreditProof
