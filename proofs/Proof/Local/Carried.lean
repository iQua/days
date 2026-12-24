import Proof.Local.HostReady
import Proof.Local.AheadSwitch

/-! # The event that belongs to a telemetry record

A call that sends a record also schedules the arrival of its packet at the same LP. So a record is on its way only while the arrival of its
packet is pending. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Completion (bound same)

variable {W : Way} {g k : State} {parent : event.Event} {children c : alloc.vec.Vec event.Event} {s : scalar.pfc.egress.Suffix} {last cursor : U64}

/-- The events `c` hold the arrival of the packet that `s` sends. -/
def Announces (s : scalar.pfc.egress.Suffix) (c : alloc.vec.Vec event.Event) : Prop :=
  ∀ p d a t, s = .Service p d a (.Ok t) → ∃ e ∈ c.val, e.kind = .RemoteArrival ∧ e.target = t ∧ e.payload = p

/-- Each record in the outbox belongs to an arrival among the events `c`. -/
def Announced (o : Option (alloc.vec.Vec scalar.hpcc.OutboundHpccInt)) (c : alloc.vec.Vec event.Event) : Prop :=
  ∀ v, o = some v → ∀ m ∈ v.val, ∃ e ∈ c.val, e.kind = .RemoteArrival ∧ e.target = m.target ∧ e.payload = m.packet.id

theorem Announced.fresh : Announced (some fresh) c := by rintro _ ⟨⟩ m h; cases h
theorem Going.told {t packet o d a} (h : Going t packet o) (carries : Announces (.Service packet.id d a t) c) : Announced o c := fun v is m mem => by
  obtain ⟨rfl, rfl⟩ := h v is m mem
  exact carries _ _ _ _ rfl

/-- An event that the handler schedules carries the packet of its proposal to the target of the proposal. -/
theorem emitted {op : scalar.ChildEmission} {origin cursor last} {c c' : alloc.vec.Vec event.Event}
    (run : scalar.switch.ChildEmission.emit op origin cursor parent c = ok (.Ok (), last, c')) : ∃ e, c'.val = c.val ++ [e] ∧ e.payload = op.payload ∧ e.target = op.target ∧ e.kind = op.kind := by
  unfold scalar.switch.ChildEmission.emit at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
  swap
  · simp at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨_, _⟩, push, run⟩ := bound run
  cases same run
  unfold scalar.TransitionState.insert_child at push
  obtain ⟨b, _, push⟩ := bound push
  cases b
  · obtain ⟨_, push, more⟩ := bound push
    cases same more
    unfold alloc.vec.Vec.push at push
    dsimp only at push
    split at push
    · cases same push; exact ⟨_, by simp; rfl, rfl, rfl, rfl⟩
    · simp at push
  · cases same push

theorem emit_carries (run : scalar.pfc.egress.Suffix.emit s parent cursor children = ok (.Ok (), last, c)) : Announces s c := by
  rintro p d a t rfl
  unfold scalar.pfc.egress.Suffix.emit at run
  obtain ⟨⟨r, _, _⟩, _, run⟩ := bound run
  cases r with
  | Err => stopped run
  | Ok =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨e, is, payload, target, kind⟩ := emitted run
  exact ⟨e, by rw [is]; simp, kind, target, payload⟩

theorem publish_carries {plan : Option scalar.PfcFramePlan} {S : Type} {store : scalar.residency.Store S} {channels nodes ps ps'}
    (run : scalar.pfc.egress.publish store parent plan s channels nodes cursor ps children = ok (.Ok (), last, ps', c)) : Announces s c := by
  unfold scalar.pfc.egress.publish at run
  cases plan with
  | none => obtain ⟨⟨r, _, _⟩, one, run⟩ := bound run; cases same run; exact emit_carries one
  | some plan =>
    obtain ⟨⟨r, _, _, _⟩, _, run⟩ := bound run
    cases r with
    | Err => stopped run
    | Ok =>
    kept run
    obtain ⟨⟨r, _, _⟩, one, run⟩ := bound run; cases same run; exact emit_carries one

theorem return_carries {plan : Option scalar.CreditReturnPlan} {S : Type} {store : scalar.residency.Store S} {channels nodes ps ps'}
    (run : scalar.credit.publish store parent plan s channels nodes cursor ps children = ok (.Ok (), last, ps', c)) : Announces s c := by
  unfold scalar.credit.publish at run
  cases plan with
  | none => obtain ⟨⟨r, _, _⟩, one, run⟩ := bound run; cases same run; exact emit_carries one
  | some plan =>
    obtain ⟨_, _, run⟩ := bound run
    dsimp only at run
    split at run
    · cases same run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨r, _, run⟩ := bound run
    cases r with
    | Err => stopped run
    | Ok =>
    kept run
    obtain ⟨⟨r, _⟩, _, run⟩ := bound run
    cases r with
    | Err => stopped run
    | Ok =>
    kept run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨r, _, run⟩ := bound run
    cases r with
    | Err => stopped run
    | Ok =>
    kept run
    obtain ⟨⟨r, _, _⟩, _, run⟩ := bound run
    cases r with
    | Err => stopped run
    | Ok =>
    kept run
    obtain ⟨⟨r, _, _⟩, one, run⟩ := bound run; cases same run; exact emit_carries one

variable {slot : Usize} {net : image.SimulationImage}

@[agree] theorem publish_children_follow {plan : Option scalar.PfcFramePlan} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k' ∧ Announces s r)
      (scalar.switch.TransitionState.publish_switch_children g slot parent plan s children) (scalar.switch.TransitionState.publish_switch_children k slot parent plan s children) := by
  rintro ⟨r, x, o⟩ one ⟨a, rfl⟩
  obtain ⟨b, two, a', b', i, j, eq, g', k', r, is, is', B⟩ := switch_publish_switch_children_follow A whole same' _ one ⟨a, rfl⟩
  refine ⟨b, two, a', b', i, j, eq, g', k', r, is, is', B, ?_⟩
  cases is
  unfold scalar.switch.TransitionState.publish_switch_children at one
  obtain ⟨_, _, one⟩ := bound one
  obtain ⟨_, _, one⟩ := bound one
  obtain ⟨_, _, one⟩ := bound one
  obtain ⟨⟨_, _, _, _⟩, run, one⟩ := bound one
  cases same one; exact publish_carries run

@[agree] theorem emit_return_follow {plan : Option scalar.CreditReturnPlan} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k' ∧ Announces s r)
      (scalar.switch.TransitionState.emit_credit_return g slot parent plan s children) (scalar.switch.TransitionState.emit_credit_return k slot parent plan s children) := by
  rintro ⟨r, x, o⟩ one ⟨a, rfl⟩
  obtain ⟨b, two, a', b', i, j, eq, g', k', r, is, is', B⟩ := switch_emit_credit_return_follow A whole same' _ one ⟨a, rfl⟩
  refine ⟨b, two, a', b', i, j, eq, g', k', r, is, is', B, ?_⟩
  cases is
  unfold scalar.switch.TransitionState.emit_credit_return at one
  obtain ⟨_, _, one⟩ := bound one
  obtain ⟨_, _, one⟩ := bound one
  obtain ⟨_, _, one⟩ := bound one
  obtain ⟨⟨_, _, _, _⟩, run, one⟩ := bound one
  cases same one; exact return_carries run

end LocalProof
