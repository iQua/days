import Proof.Accept.FalconBurst

/-! # A one-slot queue drops packet one -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e32 true false trimming ← e31
driver_step e33 true false trimming ← e32
driver_step e34 true false trimming ← e33
driver_step e35 true false trimming ← e34
driver_step e36 true false trimming ← e35
driver_step e37 true false trimming ← e36
driver_step e38 true false trimming ← e37
driver_step e39 true false trimming ← e38
driver_step e40 true false trimming ← e39
driver_step e41 true false trimming ← e40
driver_step e42 true false trimming ← e41

falcon_steps bottleneck from e31 through e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42

/-- The competing packet fills the queue first. PSN 1 reaches the same
    switch at the same time, increments its drop counter and goes no farther. -/
theorem loss : e41.event.target = 11#u64 ∧ e42.event.target = 11#u64 ∧
    e41.event.key.time_ns = e42.event.key.time_ns ∧ e42.event.key.time_ns.val = 7376 ∧
    (∃ p, StoreProof.storeView e41.state.packets e42.event.payload.val = some p ∧
      p.descriptor.flow = 1#u64 ∧ ∃ h, p.descriptor.kind = .FalconData h ∧ h.psn.val = 1) ∧
    (∃ s q, e41.state.switch_states.val[8]? = some s ∧ s.queues.val[0]? = some q ∧
      q.queue.contents = [e41.event.payload] ∧ s.dropped_packets.val = 0) ∧
    (∃ s, e42.state.switch_states.val[8]? = some s ∧ s.dropped_packets.val = 1) ∧
    e42.children.val = [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · simp [e41.state, e42.event, StoreProof.storeView, StoreProof.lookup, StoreProof.payloadOf, vec_lit]
  · simp [e41.state, e41.event, vec_lit]
  · simp [e42.state, vec_lit]

end DispatchProof.Accept.Falcon
