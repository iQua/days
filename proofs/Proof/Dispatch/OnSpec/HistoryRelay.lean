import Proof.Dispatch.OnSpec.FalconSwitch

/-! # A packet and its row of ranges cross a switch

An acknowledgment with ranges travels as a packet and a row beside it. The queue discipline can hold the two for any time, and it hands them
over together. So a fact about both that depends on no switch (`Relays`) holds on each link of the route (`relay`). -/

namespace DispatchProof.OnSpec.History

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Falcon (options_start options_stepped installs landed_id selected_id after_service before_arrival)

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
    (before : Queues W port.privateState.rest.options port.privateState.waiting)
    (came : ∀ e ∈ m.pending, e.kind = .remoteArrival → ∀ d, Carries run e d → W d (run.values.carried e.payload e.target).sack)
    (listed : Listed run.image run.values.identity) (options : run.TRIM = true)
    (call : bodies run arm arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark port seq rows req out) :
    Queues W out.nextState.privateState.rest.options out.nextState.privateState.waiting ∧
      ∀ e ∈ out.children, e.kind = .remoteArrival → ∀ d, Carries run e d → W d (run.values.carried e.payload e.target).sack := by
  rcases at_switch rfl call with call | call | call
  · obtain ⟨priv, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, eq⟩ := pick
      subst out
      exact ⟨before, fun _ mem => by cases mem⟩
    · rename_i i _
      obtain ⟨service, due, arr, next, leaves, first, _, eq⟩ := pick
      obtain ⟨stamp, packet, there, _⟩ := leaves.packet
      have named : packet.id.val = service.payload.val := selected_id step there leaves.at'
      have busy : out.nextState.committedService = [service.payload.val] := by rw [eq]; rfl
      have seen := before stamp packet (List.mem_of_getElem? there)
      rw [named] at seen
      refine ⟨?_, fun e child remote d carried => ?_⟩
      · intro time d mem
        have off : d.id.val ≠ service.payload.val := after_service step busy mem
        rw [eq] at mem ⊢
        change W _ ((run.port.start .switch priv.rest priv.waiting i a).options _)
        rw [options_start run priv.rest priv.waiting i a, there]
        simp only [Option.join, Option.bind_some, id_eq, without, named, ite_eq_right off]
        exact before time d (List.mem_of_mem_eraseIdx mem)
      have sent : e ∈ out.children := child
      rw [eq] at sent
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp sent
      rcases List.mem_append.mp inside with ahead | pair
      · have lane := (first _ (Option.mem_toList.mp ahead)).lane
        exact keeps.control fun data => lane (carrying_lane.mp ((step.identity listed child remote carried).2.mpr data))
      simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at pair
      rcases pair with rfl | rfl
      · cases remote
      have onLink : out.nextState.privateState.serving = [some (stamp, packet)] := by
        rw [eq]; change priv.waiting[i]?.toList = _; rw [there]; rfl
      obtain ⟨y, written⟩ := step.served child remote carried busy onLink
      have hand : SackTable.carries packet.kind = true →
          SackTable.Delivered (run.values.carried service.payload.val service.target.val) (priv.rest.options service.payload.val) :=
        leaves.handed.2.1 options (stamp, packet) (by rw [there]; rfl)
      have move := keeps.handed seen hand
      rw [written] at move
      exact keeps.sent move
  · obtain ⟨priv, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := call
    refine ⟨?_, fun e mem remote => ?_⟩
    · change Queues _ (SwitchArm.stepped priv.rest priv.serving a).options priv.waiting
      rw [options_stepped priv.rest priv.serving a]
      exact before
    change e ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases remote
    · cases mem
  · obtain ⟨priv, q, busy, marks, l, call⟩ := call
    have arrived : (wire a mark).kind = .remoteArrival := by change EventProof.kind a.kind = _; rw [call.remote]; rfl
    have seen : Shows (fun d => W d (run.values.carried a.payload.val a.target.val).sack) (run.values.content a.payload.val a.target.val) :=
      fun time _ got => came _ step.live arrived _ ⟨time, got⟩
    have lands : AtQueue (fun d => W d (run.values.carried a.payload.val a.target.val).sack) := ⟨keeps.plain, keeps.cut⟩
    refine ⟨?_, fun e child remote d carried => ?_⟩
    · have read := call.read
      subst port
      rw [call.result]
      change Queues W l.rest.options (l.waiting priv.waiting)
      rw [installs call.does]
      unfold Landing.waiting
      cases place : l.place <;> dsimp only
      · exact before
      · intro t d mem
        rcases List.eq_or_mem_of_mem_insertIdx mem with eq | was
        · have named := landed_id step call.remote call.does t d eq.symm
          simp only [named, SwitchReady.brought, ite_true]
          exact seen.lands lands call.does _ _ eq.symm
        · have off : d.id.val ≠ a.payload.val := before_arrival step (.inl arrived) was
          simp only [SwitchReady.brought, ite_eq_right off]
          exact before t d was
    · have sent : e ∈ out.children := child
      rw [call.result] at sent
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp sent
      rcases call.sends x inside with woken | first
      · change EventProof.kind x.event.kind = _ at remote
        rw [woken.kind] at remote; cases remote
      · exact keeps.control fun data => first.lane (carrying_lane.mp ((step.identity listed child remote carried).2.mpr data))

end DispatchProof.OnSpec.History
