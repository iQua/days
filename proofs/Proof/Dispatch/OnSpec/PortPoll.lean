import Proof.Dispatch.OnSpec.PortRoute

/-! # Reading a comparison from the physical output

The premises below name a packet, a switch with at least two next
hops, and the uplink of the queue used for admission. They say nothing
about which sample wins or the memory after the event. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveProof AdaptiveArm

variable {H M A Y : Type} {r : Setting H M A Y} {a : Raw} {mark : Bool}
    {input : RoleState Rows .switch} {b : Arrival} {p : U32}

/-- The memory read after the whole handler, including admission or drop. -/
noncomputable def remembered (r : Setting H M A Y) (a : Raw) (slot : Nat) : Option U32 := do
  let v ← eventCall r.log a
  let switches ← memories v.shown
  let state ← switches.val[slot]?
  state.memory

/-- The comparison inputs are read before the event. The output switch
    number comes from the link of the queue, not from the memory. -/
def Junction (r : Setting H M A Y) (a : Raw) (input : RoleState Rows .switch) (b : Arrival) (p : U32) : Prop :=
  ∃ n plan runtime st time d f leaf q l, b = arrival (Into.emptied (beforeEvent r.x₀ r.log a)) n plan runtime st d f leaf ∧
    n.id = a.target ∧ n.kind = .Switch ∧ r.net.spray = some plan ∧
    b.x.spray = some runtime ∧ runtime.switches.val[n.state_slot.val]? = some st ∧
    r.values.content a.payload.val a.target.val = some (time, d) ∧ Start.entryOf plan d.flow = some f ∧
    plan.fabric.host_switch.val[(toSlot f (HostArm.forward d.kind)).val]? = some leaf ∧
    d.kind.is_control_frame = ok false ∧ 1 < b.hops.length ∧ input.privateState.rest.queues[r.values.slot a]? = some q ∧
    q.egress_link = some l ∧ endsOf r.net l = (.switch n.state_slot.val, .switch p.val)

private theorem saved {next : adaptive.AdaptiveState} {rank : U32} {w : Rust} {v : Visit H M Rust}
    (row : b.runtime.switches.val[b.node.state_slot.val]? = some b.st)
    (slot : b.slot.val = b.node.state_slot.val)
    (logged : eventCall r.log a = some v) (kept : memories v.shown = memories w)
    (change : Changed b w next rank) (selected : next.memory = some p) :
    remembered r a b.node.state_slot.val = some p := by
  obtain ⟨_, _, _, rfl⟩ := change
  have inside := (List.getElem?_eq_some_iff.mp row).1
  rw [remembered, logged]
  change ((memories v.shown).bind fun rows => rows.val[b.node.state_slot.val]?.bind (·.memory)) = some p
  rw [kept]
  simp [memories, alloc.vec.Vec.set_val_eq, slot, List.getElem?_set_self inside, selected]

theorem Junction.compared (here : Junction r a input b p)
    (step : RoutedAt r a mark input (r.values.slot a)) :
    (∃ i j next ports, Comparison b i j p next ports) ∧ remembered r a b.node.state_slot.val = some p := by
  obtain ⟨_, v, x, w, _, n, plan, t, d, _, _, logged, before, _, _, _, owner, switch, _, has, _, _, content, _,
    result, kept⟩ := step
  obtain ⟨m, plan', rt', st', t', d', f', leaf', q', l', matched, target, kind, has', runtime, row,
    content', entry', end', routed, many, read', link', physical⟩ := here
  rw [before] at matched
  cases has.symm.trans has'
  cases content.symm.trans content'
  rcases result with ⟨_, kind, _⟩ | ⟨_, q, l, read, link, f, rt, st, leaf, _, _, _, _, _, out, entry, _, delivery⟩
  · simp [kind, image.PacketKind.is_control_frame] at routed
  cases entry.symm.trans entry'
  cases read.symm.trans read'
  cases link.symm.trans link'
  have connection := Prod.mk.inj (delivery.path.physical.symm.trans physical)
  have slot : n.state_slot = m.state_slot := UScalar.eq_of_val_eq (RailSpec.Node.switch.inj connection.1)
  have same : n = m := descriptor_injective (by simp [descriptor, owner, target, switch, kind, slot])
  subst m b
  change x.spray = some rt' at runtime
  cases delivery.atEntry.symm.trans runtime
  cases delivery.row.symm.trans row
  cases delivery.path.attached.2.symm.trans end'
  cases delivery.rule with
  | direct forced =>
    rcases forced with ⟨_, host⟩ | ⟨_, _, one, _⟩
    · cases host.symm.trans connection.2
    · change 1 < (arrival x n plan rt st d f' leaf).hops.length at many
      simp [one] at many
  | @compared i j port next ports eq compare write =>
    have number : port = p := UScalar.eq_of_val_eq (RailSpec.Node.switch.inj (eq.symm.trans connection.2))
    subst port
    exact ⟨⟨_, _, _, _, compare⟩, saved delivery.row (by simp [arrival]) logged kept write.changed compare.saved⟩

end DispatchProof.OnSpec.Adaptive
