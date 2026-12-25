import Proof.Pfc.SwitchFirst

/-! The selected descriptor, its class and its incoming link come from
the physical winner, never from the wake event. -/

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days.Semantics Reception PortQueue SwitchRole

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

/-- The selection that head service builds from the first eligible entry. It
reads the packet of that entry, its class and its incoming link. -/
def Picks (xs : Packets) (hop : Hop) (hit : Option (Usize × PayloadId))
    (out : Option PfcSelection) : Prop :=
  match hit with
  | none => out = none
  | some (i, id) => ∃ v ∈ xs, v.2.id = id ∧ ∃ s : PfcSelection, out = some s ∧
      s.position = i ∧ s.packet = v.2 ∧ s.priority.val = Admission.packetClass v.1 v.2.kind ∧
      s.incoming_link = hop v.1 v.2.kind

/-- Every hit is an entry of the queue, so a selection of it exists. -/
theorem Picks.total {m : Pfc.PauseMask} {xs : Packets} {hit : Option (Usize × PayloadId)}
    (found : First m (xs.map waiter) 0 hit) (hop : Hop) : ∃ out, Picks xs hop hit out := by
  cases hit with
  | none => exact ⟨none, rfl⟩
  | some pair =>
    have first := found.head hop
    cases head : (contenders m (xs.map (traffic hop))).head? with
    | none => simp [head] at first
    | some pick =>
      have mem := List.mem_of_mem_head? head
      obtain ⟨v, member, eq⟩ := List.mem_map.mp
        (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp mem).1)
      simp only [head, Option.map_some, Option.some.injEq, Prod.mk.injEq] at first
      obtain ⟨c, _, priority, _⟩ := Admission.packet_priority_refines v.1 v.2.kind
      refine ⟨some ⟨pair.1, v.2, core.convert.num.FromUsizeU8.from c, hop v.1 v.2.kind⟩,
        v, member, ?_, _, rfl, rfl, rfl, ?_, rfl⟩
      · refine UScalar.eq_of_val_eq (Eq.trans ?_ first.2.symm)
        rw [← eq]; rfl
      · exact (core.convert.num.FromUsizeU8.from_val_eq c).trans priority

/-- Head service takes the first eligible packet. Without one it reads
nothing, even if the wake token has expired. -/
theorem selected_refines {ids : List PayloadId} {P F : Type} {read : PacketRead P}
    {flows : FlowRead F} {store : P} {image : F} {m : Pfc.PauseMask} {xs : Packets}
    {hit : Option (Usize × PayloadId)} {hop : Hop} {out : Option PfcSelection}
    (ds : Descriptors read flows store image ids xs)
    (found : First m (xs.map waiter) 0 hit) (picks : Picks xs hop hit out) :
    out.map winner = (contenders m (xs.map (traffic hop))).head? ∧
      ∀ s ∈ out, ∃ v ∈ xs, s.packet = v.2 := by
  have first := found.head hop
  cases hit with
  | none =>
    obtain rfl : out = none := picks
    refine ⟨?_, fun _ absent => by cases absent⟩
    cases head : (contenders m (xs.map (traffic hop))).head? with
    | none => rfl
    | some _ => simp [head] at first
  | some pair =>
    obtain ⟨i, id⟩ := pair
    obtain ⟨v, member, named, s, rfl, pos, desc, cls, link⟩ := picks
    refine ⟨?_, fun t ht => ⟨v, member, (Option.some.inj ht) ▸ desc⟩⟩
    cases head : (contenders m (xs.map (traffic hop))).head? with
    | none => simp [head] at first
    | some pick =>
      obtain ⟨x, n⟩ := pick
      have mem := List.mem_of_mem_head? head
      obtain ⟨w, inside, eq⟩ := List.mem_map.mp
        (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp mem).1)
      change traffic hop w = x at eq
      subst x
      simp only [head, Option.map_some, Option.some.injEq, Prod.mk.injEq] at first
      -- One payload names one packet, and its flow.
      have payload : w.2.id = v.2.id := (UScalar.eq_of_val_eq first.2).symm.trans named.symm
      have same : w.2 = v.2 := by
        have := ds.packet w inside
        rw [payload, ds.packet v member, ok.injEq] at this
        exact (core.result.Result.Ok.inj this).symm
      have flow : w.1 = v.1 := by
        have := ds.flow w inside
        rw [same, ds.flow v member, ok.injEq] at this
        exact (core.result.Result.Ok.inj this).symm
      simp only [Option.map_some, winner, chosen, traffic, pos, desc, cls, link, same, flow, first.1]

end PfcControl.Switch
