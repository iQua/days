import Proof.Dispatch.PortBinding
import Proof.Dispatch.Adapter

/-! # The timer factorization on the projected FIFO port

The port of `Port.lean` hands over no timers. Its proved `Implements`
gives `Handles` for the idle buffer, and `implements_of_handles` recovers
`Implements`, so the factorization is satisfiable on a real binding. -/

namespace DispatchProof.Tcp

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec FelProof FelProof.Live

theorem port_take (hot : Bool) (y : Port) (prev : Timers) :
    (driver hot).ops.take_timers_into y prev = ok (y, alloc.vec.Vec.new _) := rfl

theorem port_handles (hot : Bool) :
    Handles (TimerBuffer.idle (driver hot) view (port_take hot)) network Fired api.marks :=
  handles_of_implements (port_take hot) (implements hot)

theorem port_round_trip (hot : Bool) :
    Implements network Fired api.marks view (driver hot) :=
  implements_of_handles _ (port_handles hot)

end DispatchProof.Tcp
