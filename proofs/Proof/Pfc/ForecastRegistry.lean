import Proof.Pfc.ForecastPass
import Proof.Pfc.ValidatedMonitor
import Proof.Pfc.ValidatedRecord

namespace PfcControl.Validated.Forecast

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate.pfc

abbrev Directory := Address → Option PfcIngressState

/-- Successful calls in validate_pfc. Between lane validation and the
monitor check there is one ordinary map insertion if the image has an
arrival index. Its key uses the *returned* link and its upstream source.
The optional empty-index fast path does not require an oracle for the
absence of future commands. -/
inductive Registry {L S P D C F K : Type} (links : LinkRead L) (sites : SiteRead S)
    (ports : PortRead P) (controllers : Insert D (LinkId × NodeId)) (lanes : Insert C Usize)
    (get : Resident F) (put : Declare K) (l : L) (s : S) (u : LinkId → P)
    (channels : Slice RemoteChannel) (populated : Bool) :
    D → C → K → Directory → List Ingress → D → C → K → Directory → Prop
  | done (d : D) (c : C) (k : K) (table : Directory) :
      Registry links sites ports controllers lanes get put l s u channels populated
        d c k table [] d c k table
  | step {d e f : D} {a b c : C} {x y z : K} {initial written final : Directory}
      {n : NodeId} {m : PfcIngressState} {link : LinkDescriptor} {delay : U64}
      {reachable : Admission.Counters} {left right : Slice PayloadId} {ctx : F}
      {w : Waiters} {xs : List Ingress}
      (accepted : lane links sites ports controllers lanes (n, m) channels l s (u m.controlled_link) d a =
        ok (.Ok (link, delay), e, b))
      (insert : ∀ k, written k =
        if populated ∧ k = (n, link.source, link.id) then some m else initial k)
      (lookup : ∀ id ∈ left.val ++ right.val, w.resolves get ctx id)
      (checked : monitor get put (n, m) link delay reachable (left, right) ctx x = ok (.Ok (), y))
      (rest : Registry links sites ports controllers lanes get put l s u channels populated
        e b y written xs f c z final) :
      Registry links sites ports controllers lanes get put l s u channels populated
        d a x initial ((n, m) :: xs) f c z final

/-- The directory stores a validated monitor with its actual link,
upstream sender and reverse channel. -/
def Locates (xs : List Ingress) (links : Slice LinkDescriptor) (channels : Slice RemoteChannel)
    (k : Address) (m : PfcIngressState) : Prop :=
  (k.1, m) ∈ xs ∧ k.2.2 = m.controlled_link ∧
  ∃ link c reverse, links.val[m.controlled_link.val]? = some link ∧ link.source = k.2.1 ∧
    channels.val[m.control_channel_index.val]? = some c ∧
    links.val[c.link.val]? = some reverse ∧ reverse.delay_ns 64#u64 = ok (.Ok c.min_delay_ns)

variable {L S P D C F K : Type} {links : LinkRead L} {sites : SiteRead S}
  {ports : PortRead P} {controllers : Insert D (LinkId × NodeId)} {lanes : Insert C Usize}
  {get : Resident F} {put : Declare K} {l : L} {s : S} {u : LinkId → P}
  {channels : Slice RemoteChannel} {populated : Bool}
  {d f : D} {a c : C} {x z : K} {initial final : Directory} {xs : List Ingress}

theorem Registry.installed
    (run : Registry links sites ports controllers lanes get put l s u channels populated
      d a x initial xs f c z final) :
    Installed links sites ports controllers lanes l s u channels d a xs f c := by
  induction run with
  | done => exact .nil _ _
  | step accepted _ _ _ _ ih => exact .cons accepted ih

private theorem inventory (hw : Hardware links sites ports l s u) (decl : Declarations put)
    (run : Registry links sites ports controllers lanes get put l s u channels populated
      d a x initial xs f c z final) :
    Indexed put get x xs z ∧ Healthy xs ∧
    ∀ k m, final k = some m → initial k = some m ∨ Locates xs hw.descriptors channels k m := by
  induction run with
  | done => exact ⟨.nil _, by simp [Healthy], fun _ _ h => .inl h⟩
  | @step d e f a b c x y z initial written final n m link delay reachable left right ctx w xs
      accepted insert lookup checked rest ih =>
    obtain ⟨id, forward, _, _, _, channel, reverse, atLane, back, time, elapsed, _⟩ :=
      lane_accepted hw accepted
    obtain ⟨indexed, valid, directory⟩ := ih
    refine ⟨.cons id checked indexed, ?_, ?_⟩
    · intro entry member
      rcases List.mem_cons.mp member with rfl | later
      · exact monitors_valid decl w id elapsed lookup checked
      · exact valid entry later
    · intro k i value
      rcases directory k i value with row | ⟨later, location⟩
      · rw [insert] at row
        split at row
        · rename_i present
          rw [present.2, ← Option.some.inj row]
          exact .inr ⟨.head _, id, link, channel, reverse, forward, rfl, atLane, back,
            by rw [time]; exact elapsed⟩
        · exact .inl row
      · exact .inr ⟨.tail _ later, location⟩

structure Ready (xs : List Ingress) (links : Slice LinkDescriptor) (channels : Slice RemoteChannel)
    (table : Directory) : Prop where
  distinct : xs.Pairwise separate
  valid : Healthy xs
  row : ∀ k m, table k = some m → Locates xs links channels k m

/-- No hypothesis that the directory is populated, has unique lanes,
or maps imported commands to valid monitors. -/
theorem Registry.ready (hw : Hardware links sites ports l s u) (decl : Declarations put)
    (owners : SetWrite controllers) (claims : SetWrite lanes)
    (run : Registry links sites ports controllers lanes get put l s u channels populated
      d a x (fun _ => none) xs f c z final) :
    Ready xs hw.descriptors channels final ∧ Indexed put get x xs z := by
  obtain ⟨indexed, valid, keys⟩ := inventory hw decl run
  exact ⟨⟨(unique_lanes hw owners claims run.installed).1, valid,
    fun k m hit => (keys k m hit).resolve_left (by simp)⟩, indexed⟩

end PfcControl.Validated.Forecast
