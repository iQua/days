import Proof.Dispatch.Mapped

/-! # Where the timers of a host start their packets

A compute stage starts data and a stage of a notice starts a stage message, both at the host
that sends the flow. The course of the run contains this host. -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {t : Tables r.d r.image}

/-- **The packets that wait for a pacing timer start at the host that sends their flow.** This is
    `Mapped.sender` with the stage messages. -/
theorem Mapped.opener (o : Mapped r t) (listed : Listed r.image r.values.identity) {x : Rust} (still : Still r.net x)
    {h : RustTime.image.HostState} {n : NodeDescriptor} {p : Nat} {f : SwitchArm.Facts} (declared : n ∈ r.image.nodes)
    (host : n.kind = .host) (at' : (states x.hosts)[n.stateSlot]? = some h) (known : r.values.identity p = some f)
    (waits : Deferred f.kind) (sends : TcpTimeout.sends h f.flow = true) : n.id ∈ r.course p := by
  rcases waits with data | notice
  · exact o.sender listed still declared host at' known data sends
  · obtain ⟨g, mem, flow⟩ := List.any_eq_true.mp sends
    obtain ⟨s, here, g₀, mem₀, own⟩ := source_of still at' mem
    obtain ⟨d, inside, id, source⟩ := o.placed n declared host s here g₀ mem₀
    have is := listed.packet known
    have alone := flow_ids_unique t.channels.notifies.ids
    rw [o.tabled.flows] at alone
    have pick := Wiring.found_at alone inside (id := (r.image.packetIdentity p).flow) (by
      rw [is, id, own, of_decide_eq_true flow])
    rw [o.course]
    unfold Wiring.courseOf
    rw [pick, is]
    simp only [notice]
    exact List.mem_dedup.mpr (source ▸ List.mem_cons_self ..)

end DispatchProof.Assembly
