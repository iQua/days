import Proof.Pfc.SwitchFirst

/-! The ordinary packet and route lookups may reuse a descriptor from
the wake event. The selected descriptor and its class always come from
the physical winner. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics Reception HostRole SwitchRole

abbrev Hop := FlowDescriptor → PacketKind → Option LinkId
abbrev Packet := FlowDescriptor × PacketDescriptor
abbrev Slot := Usize × Usize × Option LinkId

def traffic (hop : Hop) (x : Packet) : Traffic :=
  ⟨x.2.id.val, x.2.flow.val, x.2.size_bytes.val, Admission.packetClass x.1 x.2.kind,
    (hop x.1 x.2.kind).map UScalar.val⟩

def chosen (s : Slot) (d : PacketDescriptor) : Traffic × Nat :=
  (⟨d.id.val, d.flow.val, d.size_bytes.val, s.2.1.val, s.2.2.map UScalar.val⟩, s.1.val)

def winner (x : PfcSelection) : Traffic × Nat :=
  chosen (x.position, x.priority, x.incoming_link) x.packet

theorem priority_lt (x : Packet) (h : x.1.priority.val < 8 ∧ x.1.feedback_priority.val < 8) :
    Admission.packetClass x.1 x.2.kind < 8 := by
  obtain ⟨c, _, eq, _, which⟩ := Admission.packet_priority_refines x.1 x.2.kind
  rw [← eq]
  rcases which with rfl | rfl
  · exact h.1
  · exact h.2

private theorem first_position (m : Pfc.PauseMask) (xs : Packets) (hop : Hop) (i : Nat) :
    ((xs.map waiter).find? fun w => Pfc.eligible m w.priority).map (fun w =>
      (i + ((xs.map waiter).takeWhile fun x => !Pfc.eligible m x.priority).length, w.payload)) =
    (((xs.map (traffic hop)).zipIdx i).filter fun (x, _) =>
      Pfc.eligible m x.priority).head?.map (fun (x, n) => (n, x.payload)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have same : (traffic hop x).priority = (waiter x).priority := rfl
    have id : (traffic hop x).payload = (waiter x).payload := rfl
    cases h : Pfc.eligible m (waiter x).priority with
    | true => simp [same, id, h]
    | false => simpa [same, h, Nat.add_assoc, Nat.add_comm 1] using ih (i+1)

theorem First.head {m : Pfc.PauseMask} {xs : Packets} {hit : Option (Usize × PayloadId)}
    (found : First m (xs.map waiter) 0 hit) (hop : Hop) :
    hit.map (fun pair => (pair.1.val, pair.2.val)) =
      (contenders m (xs.map (traffic hop))).head?.map (fun (x, n) => (n, x.payload)) :=
  found.trans (first_position m xs hop 0)

abbrev SelectedRead (P : Type) :=
  core.ops.function.FnOnce P PayloadId (core.result.Result PacketDescriptor ExecutionError)

abbrev RouteRead (H : Type) := core.ops.function.FnOnce H PacketDescriptor
  (core.result.Result (FlowDescriptor × Option LinkId) ExecutionError)

/-- Head service reads one eligible packet. The no-winner path performs
neither of the two lookups, even if the wake token has expired. -/
theorem selected_refines {P H : Type} {read : SelectedRead P} {route : RouteRead H}
    {m : Pfc.PauseMask} {xs : Packets} {hit : Option (Usize × PayloadId)}
    {ctx : P} {image : H} {hop : Hop}
    (found : First m (xs.map waiter) 0 hit)
    (packets : ∀ x ∈ xs, read.call_once ctx x.2.id = ok (.Ok x.2))
    (routes : ∀ x ∈ xs, route.call_once image x.2 =
      ok (.Ok (x.1, hop x.1 x.2.kind))) :
    ∃ out, pfc.order.selected read route hit ctx image = ok (.Ok out) ∧
      out.map winner = (contenders m (xs.map (traffic hop))).head? ∧
      ∀ s ∈ out, ∃ v ∈ xs, s.packet = v.2 := by
  have first := found.head hop
  cases head : (contenders m (xs.map (traffic hop))).head? with
  | none =>
    cases hit with
    | none => exact ⟨none, rfl, rfl, fun _ absent => by cases absent⟩
    | some hit => simp [head] at first
  | some pick =>
    obtain ⟨x, n⟩ := pick
    have mem := List.mem_of_mem_head? head
    have present := List.fst_mem_of_mem_zipIdx (List.mem_filter.mp mem).1
    obtain ⟨v, member, eq⟩ := List.mem_map.mp present
    change traffic hop v = x at eq
    subst x
    cases hit with
    | none => simp [head] at first
    | some pair =>
      obtain ⟨i, id⟩ := pair
      simp only [head, Option.map_some, Option.some.injEq, Prod.mk.injEq] at first
      have payload : id = v.2.id := UScalar.eq_of_val_eq first.2
      obtain ⟨c, call, priority, _⟩ := Admission.packet_priority_refines v.1 v.2.kind
      simp only [pfc.order.selected, uncurry, payload, packets v member, routes v member,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok, call, lift]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Option.map_some, winner, chosen, traffic,
          core.convert.num.FromUsizeU8.from_val_eq, priority, first.1]
      · intro s he
        obtain rfl := Option.some.inj he
        exact ⟨v, member, rfl⟩

end PfcControl.Switch
