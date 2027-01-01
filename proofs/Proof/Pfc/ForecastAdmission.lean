import Proof.Pfc.ForecastFrames
import Proof.Pfc.ValidatedLane
import Proof.Pfc.ValidatedMonitor

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.pfc
open RustTime.validate.pfc.forecast

/-- At each actual controller, derive the delay and the frame envelope
from the lane and source passes. In particular the crossing and trailing
frames in the headroom argument can be *any* remaining route crossings,
including two different sources or directions. -/
theorem admitted_frames {L S P D C : Type} {links : LinkRead L} {sites : SiteRead S}
    {ports : PortRead P} {l : L} {s : S} {u : LinkId → P} {controllers : Insert D (LinkId × NodeId)}
    {lanes : Insert C Usize} {before after : D} {unused used : C}
    {owner : NodeId} {m : PfcIngressState} {channels : Slice RemoteChannel}
    {controlled : LinkDescriptor} {delay : U64}
    (hw : Hardware links sites ports l s u)
    (installed : lane links sites ports controllers lanes (owner, m) channels l s (u m.controlled_link) before unused =
      ok (.Ok (controlled, delay), after, used))
    {B R G I T E : Type} {ops : Limits B} (db : Maxima ops)
    {a b : B} {row reachable : Admission.Counters}
    {packets : Packets I} {transport : Transport T} {ctx : T} {v : Inventory}
    {nextR : Residents R} {itR : R} {resident : List ResidentEntry}
    {nextS : Sources G E} {itS : G} {staged : List GeneratorEntry}
    (supply : Supply packets transport ctx v)
    (present : db.row a m.controlled_link = some row)
    (residents : Enumerates nextR itR resident)
    (sources : Enumerates nextS itS (staged.map core.result.Result.Ok))
    (forecasted : frames ops transport nextR nextS a ctx itR itS = ok (.Ok (), b))
    (read : db.row b m.controlled_link = some reachable)
    {K F : Type} {put : Declare K} (decl : Declarations put)
    {get : Resident F} {f : F} {initial final : K}
    (w : Waiters) {left right : Slice PayloadId}
    (lookup : ∀ x ∈ left.val ++ right.val, w.resolves get f x)
    (checked : monitor get put (owner, m) controlled delay reachable (left, right) f initial =
      ok (.Ok (), final)) (p : Usize) (hp : p.val < 8) :
    let q := Threshold.monitor m p hp
    let reaches := Possible v resident staged m.controlled_link p.val
    let reaction := Admission.reaction controlled delay
    Threshold.Valid q ∧
    (q.xoff ≠ 0 → ∀ size, reaches size → size ≤ q.frame) ∧
    (∀ prev first wire last : Nat, prev < q.xoff → q.xoff ≤ prev + first →
      reaches first → wire ≤ reaction.lineBytes → reaches last →
      Threshold.overflow { q with occupancy := prev + first + wire, asserted := true } last =
        false) ∧
    ∃ c reverse, channels.val[m.control_channel_index.val]? = some c ∧
      hw.descriptors.val[c.link.val]? = some reverse ∧ c.min_delay_ns = delay ∧
      connected hw.site owner.val (TimeProof.link controlled) (TimeProof.link reverse)
        (reverseChannel c controlled.id) := by
  intro q reaches reaction
  obtain ⟨id, _, _, _, _, c, reverse, laneAt, descriptor, duration, time, reverseLane⟩ :=
    lane_accepted hw installed
  obtain ⟨rows, finalRow, available⟩ :=
    frames_cover db supply hp present residents sources forecasted
  rw [read, Option.some.injEq] at finalRow
  subst rows
  obtain ⟨valid, _, bounded, room⟩ :=
    (checked_monitor decl w left right reverse delay reachable id time lookup checked).2 p hp
  have covers (enabled : q.xoff ≠ 0) : ∀ size, reaches size → size ≤ q.frame :=
    fun size onPath => (available size onPath).trans (bounded enabled)
  refine ⟨valid, covers, ?_, c, reverse, laneAt, descriptor, duration, reverseLane⟩
  intro prev first wire last low high crosses limit trails
  have enabled : q.xoff ≠ 0 := by omega
  exact room prev first wire last low high (covers enabled _ crosses) limit
    (covers enabled _ trails)

end PfcControl.Validated.Forecast
