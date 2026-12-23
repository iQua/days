import Proof.Dispatch.Evaluate

/-! # Two calls on concrete states

The case for [Witness.lean](Witness.lean).

Two hosts and two switches in a row. Packet 7 is on the wire from switch 2 to switch 3: switch 2 still
transmits it, and it arrives at switch 3 in the same nanosecond. The port of switch 3 marks each packet, so
the serial entry of packet 7 gets the congestion bit while switch 2 holds its own copy. In two other calls,
switch 2 completes packet 7, and host 0 completes packet 8. Each call returns, on the serial state and on the
state of its worker, in `Full`. -/

namespace LocalCase

open Aeneas Aeneas.Std Result RustTime DispatchProof DispatchProof.Small

/-! ## The network -/

def nodes : List image.NodeDescriptor := [⟨0#u64, .Host, 0#u32⟩, ⟨1#u64, .Host, 1#u32⟩, ⟨2#u64, .Switch, 0#u32⟩, ⟨3#u64, .Switch, 1#u32⟩]
def links : List image.LinkDescriptor := [
  ⟨0#u64, 0#u64, 2#u64, 8000000000#u64, 0#u64⟩, ⟨1#u64, 2#u64, 3#u64, 8000000000#u64, 0#u64⟩, ⟨2#u64, 3#u64, 1#u64, 8000000000#u64, 0#u64⟩]
def flows : List image.FlowDescriptor := [⟨0#u64, 0#u64, 1#u64, 0#u8, 0#u8, true, vec [0#u64, 1#u64, 2#u64], vec []⟩]
def net : image.SimulationImage :=
  ⟨1000#u64, vec nodes, vec [], vec [], vec flows, vec [], vec links, vec [], vec [], 16#u64, vec [], vec [], slice [], none⟩

/-- A host with the link `link`, the packets `queue` and the packet `busy` in service. -/
def host (link : U64) (queue : List U64) (busy : Option U64) (n : U64) : image.HostState :=
  { egress_link := link, queue := ⟨queue, queue.length⟩, in_service := busy, tx_ready_pending := false,
    generators := vec [], stages := vec [], tcp_receivers := slice [], dcqcn_receivers := none, roce_receivers := none,
    roce_selective := none, swift_receivers := none, pfc := none, next_origin_seq := n, next_payload_seq := n,
    sourced_packets := n, departed_packets := 0#u64, received_packets := 0#u64 }
def seat : stage_index.HostStageSlot := ⟨⟨.Many (vec []), .Many (vec []), none, ()⟩, (), (), ()⟩

/-- A switch with one FIFO port on `link` that marks from 1 byte on. -/
def switch (link : U64) (busy : Option U64) : image.SwitchState :=
  { physical_switch := link, next_origin_seq := 5#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some link, scheduler := .Fifo, queue_capacity_packets := 100#u64, drop_mark := .EcnRamp ⟨9000#u64, 1#u64, 1#u64, 1#u64, 1#u64⟩,
      pfc := none, queue := ⟨[], 0⟩, in_service := busy, tx_ready_pending := false }] (by simp) }

/-! ## The states -/

def segment (id seq : U64) : image.PacketDescriptor := ⟨id, 0#u64, 1000#u64, false, .TcpData ⟨seq, 0#u64, false⟩⟩
def held (id seq count : U64) : scalar.ResidentPacket := ⟨segment id seq, some 0#u64, count, false⟩

def state (mode : scalar.ObservationMode) (node : Option image.NodeDescriptor) (hosts : scalar.HostStore) (switches : List image.SwitchState) (bytes : List (alloc.vec.Vec U64))
    (ps : List scalar.ResidentPacket) (hb : bytes.length ≤ 4294967295) (h : switches.length ≤ 4294967295) (hp : ps.length ≤ 4294967295) : scalar.TransitionState :=
  { hosts := hosts, switch_states := vec switches h, switch_queue_bytes := slice bytes hb, switch_pfc_orders := none, spray := none, local_node := node
    packets := .Small (vec ps hp), observation_mode := mode, has_selective_roce := false
    summary := ⟨0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128, 0#u128⟩
    observed_packets := ⟨[]⟩, departures := vec [], arrivals := vec [], tcp_transitions := vec [], aqm_transitions := vec []
    mechanism_transitions := vec [], tcp_sent_segments := ⟨[]⟩, superseded_timers := vec [], stage_probe := (), pfc_service_probe := (), image := net }

def h₀ := host 0#u64 [9#u64] (some 8#u64) 3#u64
def h₁ := host 9#u64 [] none 0#u64
def s₂ := switch 1#u64 (some 7#u64)
def s₃ := switch 2#u64 none

variable (mode : scalar.ObservationMode)

/-- The serial state, and the states of the workers of host 0 and of the switches 2 and 3. -/
def g : scalar.TransitionState := state mode none (.Table ⟨vec [h₀, h₁], vec [seat, seat]⟩) [s₂, s₃] [vec [0#u64], vec [0#u64]]
  [held 7#u64 0#u64 1#u64, held 8#u64 1000#u64 1#u64, held 9#u64 2000#u64 0#u64] (by decide) (by decide) (by decide)
def n₀ : image.NodeDescriptor := ⟨0#u64, .Host, 0#u32⟩
def n₂ : image.NodeDescriptor := ⟨2#u64, .Switch, 0#u32⟩
def n₃ : image.NodeDescriptor := ⟨3#u64, .Switch, 1#u32⟩
def l₀ : scalar.TransitionState := state mode (some n₀) (.Local ⟨h₀, seat⟩) [] [] [held 8#u64 1000#u64 1#u64, held 9#u64 2000#u64 0#u64] (by decide) (by decide) (by decide)
def l₂ : scalar.TransitionState := state mode (some n₂) .Empty [s₂] [vec [0#u64]] [held 7#u64 0#u64 1#u64] (by decide) (by decide) (by decide)
def l₃ : scalar.TransitionState := state mode (some n₃) .Empty [s₃] [vec [0#u64]] [⟨segment 7#u64 0#u64, none, 0#u64, false⟩] (by decide) (by decide) (by decide)

def arrives : event.Event := ⟨⟨5#u64, 0#u16, 2#u64, 4#u64⟩, 3#u64, .RemoteArrival, 7#u64⟩
def leaves : event.Event := ⟨⟨5#u64, 1#u16, 2#u64, 4#u64⟩, 2#u64, .TxComplete, 7#u64⟩
def completes : event.Event := ⟨⟨5#u64, 1#u16, 0#u64, 2#u64⟩, 0#u64, .TxComplete, 8#u64⟩

/-! ## The runs -/

attribute [local congr] lazy
set_option maxHeartbeats 1000000

theorem length_lit (n : ℕ) (small : Nat.ble n 4294967295 = true) : UScalar.tryMk .Usize n = ok (UScalar.ofNat n (fits32 small)) := by
  have := UScalar.bound_suffices .Usize n (fits32 small)
  have : n < 2 ^ System.Platform.numBits := this
  simp [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, this, Result.ofOption]

open Lean Elab Tactic in
/-- `evaluate` for a FIFO port without link control: it leaves the functions of the other cases closed. -/
elab "returns" : tactic => withMainContext do
  let (loops, others) ← callees (← instantiateMVars (← getMainTarget))
  let closed := ["switch_credit", "scalar.credit", "admit_credit", "credit_trial", "scalar.pfc.reception", "PfcReceptionSwitchStore", "PfcReceptionControllers", "switch_pfc", "wfq", "Wfq", "round_robin",
    "num_", "Ratio", "hpcc", "spray", "Spray", "swift", "Swift"]
  let has (n : Name) (c : String) := (n.toString.splitOn c).length > 1
  let open' (n : Name) := has n "data_path" || !closed.any (has n)
  let names ← (others.filter open').mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let own ← #[``g, ``l₀, ``l₂, ``l₃, ``state, ``net, ``nodes, ``links, ``flows, ``h₀, ``h₁, ``s₂, ``s₃, ``host, ``switch, ``seat, ``held, ``segment, ``n₀, ``n₂, ``n₃,
    ``arrives, ``leaves, ``completes].mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let env ← getEnv
  let queues := env.constants.fold (init := #[]) fun l n c => if ((`RustTime.alloc.collections.vec_deque).isPrefixOf n || (`RustTime.alloc.collections.btree.map).isPrefixOf n) && !has n "Wfq" && !n.isInternal && c.isDefinition then l.push n else l
  let queues ← (queues ++ #[``Std.Array.to_slice_mut, ``Std.Array.to_slice, ``Std.Array.empty, ``Std.Array.from_slice, ``length_lit, ``core.cmp.PartialOrd.le.trait_default, ``core.cmp.PartialOrd.lt.trait_default, ``core.cmp.PartialOrd.le.default, ``core.cmp.PartialOrd.lt.default, ``core.cmp.PartialOrd.le_body, ``core.cmp.PartialOrd.lt_body,
    ``core.cmp.impls.OrdU16.cmp, ``alloc.vec.Vec.resize, ``alloc.vec.Vec.length, ``List.resize, ``core.option.OptionShared0T.copied, ``event.PayloadId.Insts.CoreMarkerCopy]).mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let all := own ++ names ++ queues
  let turns := (loops.filter open').map mkIdent
  evalTactic (← `(tactic| run [$turns,*] [$all,*]))

scoped notation "G" => g scalar.ObservationMode.Full
scoped notation "L₀" => l₀ scalar.ObservationMode.Full
scoped notation "L₂" => l₂ scalar.ObservationMode.Full
scoped notation "L₃" => l₃ scalar.ObservationMode.Full
scoped notation "arrival" => scalar.switch.TransitionState.switch_remote_arrival false false
scoped notation "departure" => scalar.switch.TransitionState.switch_tx_complete false
scoped notation "completion" => scalar.host.TransitionState.host_tx_complete false false

theorem arrival_local : ∃ l' c, arrival L₃ n₃ arrives (vec []) = ok (.Ok (), l', c) := by
  exact ⟨_, _, by returns; exact ⟨rfl, rfl⟩⟩
theorem arrival_serial : ∃ g' c, arrival G n₃ arrives (vec []) = ok (.Ok (), g', c) := by
  exact ⟨_, _, by returns; exact ⟨rfl, rfl⟩⟩
theorem departure_local : ∃ l' c, departure L₂ n₂ leaves (vec []) = ok (.Ok (), l', c) := by
  exact ⟨_, _, by returns; exact ⟨rfl, rfl⟩⟩
theorem departure_serial : ∃ g' c, departure G n₂ leaves (vec []) = ok (.Ok (), g', c) := by
  exact ⟨_, _, by returns; exact ⟨rfl, rfl⟩⟩
theorem completion_local : ∃ l' c, completion L₀ n₀ completes (vec []) = ok (.Ok (), l', c) := by
  exact ⟨_, _, by returns; exact ⟨rfl, rfl⟩⟩
theorem completion_serial : ∃ g' c, completion G n₀ completes (vec []) = ok (.Ok (), g', c) := by
  exact ⟨_, _, by returns; exact ⟨rfl, rfl⟩⟩

end LocalCase
