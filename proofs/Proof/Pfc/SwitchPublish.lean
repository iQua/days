import Proof.Pfc.SwitchRecord
import Proof.Pfc.SwitchSuffix

/-! The reverse frame, if any, owns the first child number. Insertion
failure and clock overflow stop publication at different store states. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open EventProof (Children wire)
open SwitchRole Threshold

abbrev ChannelMap := Threshold.Request → Threshold.Lane

def delivery (lanes : ChannelMap) (e : Event) (count seq : U64)
    (r : Threshold.Request) : Delivery :=
  deliver r (lanes r) e.target.val count.val e.key.time_ns.val seq.val

variable {T : Type} {table : T → Inventory} {put : Insert T} {ctx ctx' : T}
  {channels : Slice RemoteChannel} {lanes : ChannelMap}
  {ms ms' : Meters} {l : Option LinkId} {p : Usize} {h : p.val < 8}
  {actual : Signals} {u : Update} {op : pfc.egress.Suffix} {s : Suffix}
  {e : Event} {count seq mid next : U64} {before part after : Children}
  {request' : Option Threshold.Request} {control status : Status}

/-- No edge means no insertion and no cursor movement. With an edge,
the checked descriptor and the control child are for that same request. -/
def ControlView (table : T → Inventory) (ctx ctx' : T) (lanes : ChannelMap) (e : Event)
    (count seq mid : U64) (before part : Children) (control : Status)
    (edge : Option Threshold.Request) : Prop :=
  match edge with
  | none => ctx' = ctx ∧ mid = seq ∧ part = before ∧ control = .Ok ()
  | some r => DeliveryView table ctx ctx' e seq mid before part control (delivery lanes e count seq r)

theorem ControlView.sent
    (view : ControlView table ctx ctx' lanes e count seq mid before part (.Ok ()) request') :
    mid.val = seq.val + request'.toList.length ∧
    part.val.length = before.val.length + request'.toList.length ∧
    ∀ r ∈ request', ∃ child header, part.val = before.val ++ [child] ∧
      Transmission (table ctx') child header (delivery lanes e count seq r) := by
  cases request' with
  | none =>
    obtain ⟨rfl, rfl, rfl, _⟩ := view
    exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | some r =>
    change DeliveryView _ _ _ _ _ _ _ _ _ (deliver r (lanes r) _ _ _ _) at view
    obtain ⟨child, header, append, tx⟩ := view.arrival
    obtain ⟨cursor, fits, fresh, time⟩ := view.success_iff.mp rfl
    rw [DeliveryView, ite_eq_left ⟨cursor, fits⟩, ite_eq_right (by simpa using fresh),
      ite_eq_left time] at view
    refine ⟨view.2.2.1, by simp [append], ?_⟩
    intro r' hr
    obtain rfl := Option.some.inj hr
    exact ⟨_, _, append, tx⟩

/-- Expose the publication boundary even if a later ordinary target
lookup fails. The error case does not require the suffix to succeed. -/
theorem Pressure.publish (step : Pressure ms ms' l p h actual u)
    (op : pfc.egress.Suffix) (store : Store put ctx table)
    (route : ∀ r ∈ u.record.bind Record.request, Routed channels e r (lanes r))
    (count seq : U64) (before : Children) (space : before.val.length < Usize.max) :
    let call := pfc.egress.publish put e actual.1 op channels count seq ctx before
    ∃ control mid ctx' part,
      ControlView table ctx ctx' lanes e count seq mid before part control
        (u.record.bind Record.request) ∧
      match control with
      | .Err err => call = ok (.Err err, mid, ctx', part)
      | .Ok _ => ∀ status next after, op.emit e mid part = ok (status, next, after) →
          call = ok (status, next, ctx', after) := by
  have frame := step.output.frame
  cases plan : actual.1 with
  | none =>
    rw [plan] at frame
    have silent : u.record.bind Record.request = none := frame.symm
    refine ⟨.Ok (), seq, ctx, before, by rw [silent]; exact ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    intro status next after emit
    simp only [pfc.egress.publish, emit, bind_ok, uncurry]
  | some plan' =>
    rw [plan] at frame
    have edge : u.record.bind Record.request = some (request plan') := frame.symm
    obtain ⟨control, mid, ctx', part, run, view⟩ :=
      deliver_refines (route _ edge) store count seq before space
    refine ⟨control, mid, ctx', part, by rw [edge]; exact view, ?_⟩
    cases control with
    | Err err =>
      simp only [pfc.egress.publish, run, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    | Ok _ =>
      intro status next after emit
      simp only [pfc.egress.publish, run, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        emit]

/-- The complete publication result. The control outcome retains the
store and cursor at the boundary with the ordinary suffix. -/
def Publication (table : T → Inventory) (ctx ctx' : T) (lanes : ChannelMap) (e : Event)
    (count seq next : U64) (before after : Children) (status : Status)
    (edge : Option Threshold.Request) (s : Suffix) : Prop :=
  ∃ control mid part, ControlView table ctx ctx' lanes e count seq mid before part control edge ∧
    match control with
    | .Err err => status = .Err err ∧ next = mid ∧ after = part
    | .Ok _ => SuffixView e mid next part after status s

theorem publish_refines (step : Pressure ms ms' l p h actual u)
    (plan : Plans e op s) (store : Store put ctx table)
    (route : ∀ r ∈ u.record.bind Record.request, Routed channels e r (lanes r))
    (count seq : U64) (before : Children) (space : before.val.length + 3 ≤ Usize.max) :
    ∃ status next ctx' after, pfc.egress.publish put e actual.1 op channels count seq ctx before =
        ok (status, next, ctx', after) ∧
      Publication table ctx ctx' lanes e count seq next before after status
        (u.record.bind Record.request) s := by
  obtain ⟨control, mid, ctx', part, view, call⟩ :=
    step.publish op store route count seq before (by omega)
  cases control with
  | Err err => exact ⟨_, _, _, _, call, _, _, _, view, rfl, rfl, rfl⟩
  | Ok _ =>
    have length := view.sent.2.1
    have atMost : (u.record.bind Record.request).toList.length ≤ 1 := by
      cases u.record.bind Record.request <;> simp
    obtain ⟨result, next, after, emit, suffix⟩ := suffix_refines plan mid part (by omega)
    exact ⟨_, _, _, _, call result next after emit, _, _, _, view, suffix⟩

/-- On success the exact specified vector is appended, carrying the
installed descriptor of every requested edge. The child count also
gives the post-service key budget. -/
theorem Publication.success
    (published : Publication table ctx ctx' lanes e count seq next before after (.Ok ()) request' s) :
    let controls := request'.map (delivery lanes e count seq)
    let events := children (wire e false) seq.val controls s
    Appended before after events ∧ next.val = seq.val + events.length ∧
      ∀ r ∈ request', ∃ child header, after.val[before.val.length]? = some child ∧
        Transmission (table ctx') child header (delivery lanes e count seq r) := by
  obtain ⟨control, mid, part, view, suffix⟩ := published
  cases control with
  | Err _ => cases suffix.1
  | Ok _ =>
    obtain ⟨advance, _, applied⟩ := view.sent
    obtain ⟨appended, spent⟩ := SuffixView.success suffix
    cases request' with
    | none =>
      obtain ⟨rfl, rfl, rfl, _⟩ := view
      exact ⟨appended, spent, fun _ h => by cases h⟩
    | some r =>
      obtain ⟨child, header, prefixEq, tx⟩ := applied r rfl
      change mid.val = seq.val + 1 at advance
      rw [advance] at appended spent
      refine ⟨Appended.cons prefixEq tx.frame.event appended, ?_, ?_⟩
      · simp [children, Nat.add_assoc, Nat.add_comm 1, spent]
      · intro r' hr
        obtain rfl := Option.some.inj hr
        obtain ⟨tail, rest, _⟩ := appended
        exact ⟨_, _, by simp [rest, prefixEq], tx⟩

theorem Publication.pair {id tx arrival target : Nat}
    (published : Publication table ctx ctx' lanes e count seq next before after (.Ok ()) request'
      (.serve id tx arrival target)) :
    next.val = seq.val + request'.toList.length + 2 := by
  have amount := published.success.2.1
  cases request' <;> simp [children, Suffix.events] at amount ⊢ <;> omega

end PfcControl.Switch
