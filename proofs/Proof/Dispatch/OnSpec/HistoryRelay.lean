import Proof.Dispatch.OnSpec.FalconSwitch

/-! # A packet and its row of ranges cross a switch

An acknowledgment with ranges travels as a packet and a row beside it. The queue discipline can hold the two for any time, and it hands them
over together. So a fact about both that depends on no switch (`Relays`) holds on each link of the route (`relay`). -/

namespace DispatchProof.OnSpec.History

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- The packet with the row that a host reads for TCP. -/
abbrev rowBeside : WireView := { Item := image.PacketDescriptor × Option image.SackReply, read := fun _ p row => (p, row), row := (·.sack) }

/-- A fact about a packet and its row that a switch cannot change. -/
structure Relays (W : image.PacketDescriptor → Option image.SackReply → Prop) : Prop where
  plain : ∀ {d row}, W d row → W { d with ecn_marked := false } row
  cut : ∀ {d row} net link size, W d row → W { SwitchArrive.reshaped net link d size with ecn_marked := false } row
  control : ∀ {d row}, ¬Carrying (kindOf d.kind) → W d row
  sent : ∀ {y i d row}, W (unmarked (transmitted y i d)) row → W d row
  handed : ∀ {d row} {target : SideRecords}, W d row → (SackTable.carries d.kind = true → SackTable.Delivered target row) → W d target.sack

variable {H M A Y : Type} {run : Setting H M A Y} {W : image.PacketDescriptor → Option image.SackReply → Prop}
  {m u : MachineState Rows} {id slot : Nat} {a : Raw} {mark : Bool} {port : RoleState Rows .switch} {out : TransitionResult Rows .switch}
  {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}

/-- The packets that wait at a port, each with its row. -/
def Queues (W : image.PacketDescriptor → Option image.SackReply → Prop) (bits : Nat → Option image.SackReply) (w : List Seen) : Prop :=
  ∀ t d, some (t, d) ∈ w → W d (bits d.id.val)

/-- **One step of a switch** keeps the fact in its queue and on its links. -/
theorem relay (keeps : Relays W) (step : Crossing run m (switchFrame id slot a mark port out) u)
    (before : Queues W (blocks port.privateState.layout port.privateState.rest) port.privateState.waiting)
    (came : ∀ e ∈ m.pending, e.kind = .remoteArrival → ∀ d, Carries run e d → W d (run.values.carried e.payload e.target).sack)
    (listed : Listed run.image run.values.identity) (options : run.TRIM = true)
    (call : bodies run arm arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark port seq rows req out) :
    Queues W (blocks out.nextState.privateState.layout out.nextState.privateState.rest) out.nextState.privateState.waiting ∧
      ∀ e ∈ out.children, e.kind = .remoteArrival → ∀ d, Carries run e d → W d (run.values.carried e.payload e.target).sack := by
  exact transfers (W := fun _ => W) (read := SideRecords.sack)
    ⟨fun _ h => h, ⟨keeps.plain, keeps.cut⟩, keeps.control, keeps.sent, keeps.handed, fun _ _ => rfl⟩
    step before came listed options call

end DispatchProof.OnSpec.History
