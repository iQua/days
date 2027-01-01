import Proof.Dispatch.AdaptiveDelivery

/-! # Reading a routing step at the selected output queue -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof Completion SwitchArm DaysExecutor
open StoreProof (StoreInv payloadOf)

variable {im : image.SimulationImage} {x w : State} {n : image.NodeDescriptor} {plan : spray.SprayImage}
    {d : image.PacketDescriptor} {out : Option event.LinkId} {l : event.LinkId} {u : Trip.Path}
    {S : StateFamily} {sim : SimulationImage S} {s : MachineState S}

theorem delivered (point : Point im plan n) (woven : Woven im plan) (net : x.image = im)
    (before : Choosing x) (store : StoreInv payloadOf x.packets) (copies : SavedCopies sim x s)
    (charged : ∀ sw, x.switch_states.val[n.state_slot.val]? = some sw → sw.queues.val.length ≠ 1 →
      ∀ k q, sw.queues.val[k]? = some q → Balanced x n.state_slot.val k q)
    (active : HostArm.sprays im d = true)
    (old : HostArm.decodes true x d = ok (some u)) (seen : n.id.val ∈ Trip.sources im u)
    (step : Inspection x w n plan d) (edge : ReadLink im w n d l) :
    Delivered im x w n plan d l := by
  obtain ⟨f, rt, st, leaf, flow, last, held, row, action⟩ := step
  obtain ⟨need, plan', f', has, at', uses⟩ := Start.sprays_iff.mp active
  cases point.checked.present.symm.trans has
  cases flow.symm.trans at'
  have mem : f ∈ plan.flows.val := List.mem_of_getElem? flow
  have attach := attached woven.charted mem uses (d := d) last
  obtain ⟨rank, rankAt, path⟩ := initial_route point woven net before need flow uses held old
  let a := arrival x n plan rt st d f leaf
  change spray.decode_path_links a.plan.fabric a.ends.src a.ends.dst rank = ok (some u) at path
  change Ends.attached a.ends a.plan.fabric at attach
  rcases action with ⟨rfl, direct⟩ | ⟨i, j, p, next, r, r', write⟩
  · obtain ⟨k, found⟩ := edge.found u old
    obtain ⟨port, forced⟩ := direct.forced point.shape
    exact ⟨f, rt, st, leaf, rank, rank, u, u, k, port, flow, uses,
      ⟨held, row, rankAt, ⟨rt, held, rankAt⟩, old, old, direct_pass (a := a) point woven.joined attach path found edge.fromHere forced,
        .direct forced forced.route rfl rfl⟩⟩
  · obtain ⟨ports, comp⟩ := write.toPoll.comparison (net ▸ woven.joined) point.shape store copies (by
      change ∀ sw, x.switch_states.val[(UScalar.cast .Usize n.state_slot).val]? = some sw → sw.queues.val.length ≠ 1 →
        ∀ k q, sw.queues.val[k]? = some q → Balanced x (UScalar.cast .Usize n.state_slot).val k q
      rw [SprayProof.u32_to_usize_val]; exact charged)
    obtain ⟨was, ps, eq, after, wrote, _⟩ := write.installed before (net ▸ point.checked.present)
    cases Option.some.inj (was.symm.trans rankAt)
    let rt' := { rt with packets := ps, switches := rt.switches.set (UScalar.cast .Usize n.state_slot) next }
    change w = {x with spray := some rt'} at eq
    have net' : w.image = im := by rw [eq]; exact net
    have live : w.spray = some rt' := by rw [eq]
    obtain ⟨v, _, _, links, _⟩ := point.revise woven.joined attach path seen write.many write.picked.1 write.refined
    have new : HostArm.decodes true w d = ok (some v) := by
      rw [Start.decodes_choice after (net' ▸ point.checked.present) live need flow uses, wrote]
      exact (leads_iff point.checked woven mem uses).mpr links
    obtain ⟨k, found⟩ := edge.found v new
    exact ⟨f, rt, st, leaf, rank, r', u, v, k, .switch p.val, flow, uses,
      ⟨held, row, was, ⟨rt', live, wrote⟩, old, new, write.passage point woven.joined attach path seen links found edge.fromHere,
        .compared rfl comp write⟩⟩

end DispatchProof.AdaptiveArm
