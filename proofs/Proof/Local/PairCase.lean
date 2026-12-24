import Proof.Local.TcpCase
import Proof.Local.HostPacing
import Proof.Local.HostReady

/-! # A queue pair with selective repeat, and a constant source

The network of [Network.lean](Network.lean). Host 0 sends flow 0 over a queue pair with selective repeat, and host 1
sends flow 1 at a constant rate. Five calls start from the same state, all at 13,000 ns: at host 0 the pacing
timer (packet 7 is its token), the retransmission timeout, and the start of packet 9 that waits; at host 1
the first packet of the source, 8, and the arrival of packet 10. Only host 0 uses selective repeat. So at host 1 the serial
engine runs the selective variant of the arrival, and the worker the plain one. All calls return, in `Full`. -/

namespace LocalCase

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof hiding vec slice

/-! ## The states -/

def pair : image.RoceGenerator :=
  { pacer := ⟨5000#u64, 8000#u64, 1000#u64, 3000#u64, 0#u128⟩, pacing_timer_payload := 7#u64, next_psn := 1000#u64, snd_una := 0#u64
    controller := ⟨⟨1000000000#u64, 10000000#u64, 1000000000#u64, 250000000#u64, 250000000#u64, 4611686018427387904#u64, 1000#u64, 1000#u64, 5000#u64, 1#u32, false⟩,
      9223372036854775808#u64, 1000000000#u64, 1000000000#u64, 0#u64, 0#u64, 0#u64, 0#u32, false, false, false, false⟩
    rto_deadline_ns := 13000#u64, rto_ns := 8000#u64, window_bytes := 0#u64, pacer_armed := true, variable_window := false, window_parked := false
    congestion_control := .Dcqcn }
def repeats : roce_selective.RoceSelectiveSenderState :=
  { flow := 0#u64, reorder_packets := 8#u32, retry_limit := 3#u32, una_ord := 0#u64, high_ord := 1#u64, acked := slice [0#u64], pending_repairs := slice [0#u64]
    pending_repair_count := 0#u32, repair_cursor := 0#u64, timer_generation := 1#u64, active_timer_generation := 1#u64, retry_count := 0#u32
    exhausted := false, first_send_time_ns := some 5000#u64 }

def source' (flow id : U64) (kind : image.FlowGeneratorKind) (packets bytes : U64) : image.FlowGeneratorState :=
  { flow, packets_emitted := packets, bytes_emitted := bytes, next_emission := ⟨.Scheduled, 13000#u64, id⟩, rng_state := 0#u64, «feedback» := ⟨0#u64, bytes, bytes⟩, kind }

def p₀ : image.HostState := { host 0#u64 [9#u64] none 3#u64 with
  generators := vec [source' 0#u64 7#u64 (.Roce pair) 1#u64 1000#u64] (by simp), tx_ready_pending := true, roce_selective := some ⟨slice [repeats], slice []⟩ }
def p₁ : image.HostState := { host 9#u64 [] none 3#u64 with
  generators := vec [source' 1#u64 8#u64 (.Constant ⟨13000#u64, 8000#u64, 1000#u64, .Bytes 3000#u64⟩) 0#u64 0#u64] (by simp) }

def pairs : image.SimulationImage := { net with stop_time_ns := 1000000#u64, host_states := vec [p₀, p₁] }

def token' : scalar.ResidentPacket := ⟨⟨7#u64, 0#u64, 0#u64, false, .RocePacingTimer⟩, none, 0#u64, false⟩
def first : scalar.ResidentPacket := ⟨⟨8#u64, 1#u64, 1000#u64, false, .Data⟩, none, 0#u64, false⟩
def comes (time : Option U64) : scalar.ResidentPacket := ⟨⟨10#u64, 0#u64, 1000#u64, false, .Data⟩, time, 0#u64, false⟩
def waits : scalar.ResidentPacket := ⟨⟨9#u64, 0#u64, 1000#u64, false, .Data⟩, some 5000#u64, 0#u64, false⟩

def q : scalar.TransitionState := { state .Full none (.Table ⟨vec [p₀, p₁], vec [listed 0#u64, listed 1#u64]⟩) [switch 1#u64 none, switch 2#u64 none] [vec [0#u64], vec [0#u64]]
  [token', first, waits, comes (some 4000#u64)] (by decide) (by decide) (by decide) with has_selective_roce := true, image := pairs }
def q₀ : scalar.TransitionState := { state .Full (some n₀) (.Local ⟨p₀, listed 0#u64⟩) [] [] [token', waits] (by decide) (by decide) (by decide) with has_selective_roce := true, image := pairs }
def q₁ : scalar.TransitionState := { state .Full (some n₁) (.Local ⟨p₁, listed 1#u64⟩) [] [] [first, comes none] (by decide) (by decide) (by decide) with image := pairs }

def paces : event.Event := ⟨⟨13000#u64, 1#u16, 0#u64, 2#u64⟩, 0#u64, .PacingTimer, 7#u64⟩
def expires : event.Event := ⟨⟨13000#u64, 1#u16, 0#u64, 1#u64⟩, 0#u64, .RetransmissionTimeout, 7#u64⟩
def serves : event.Event := ⟨⟨13000#u64, 2#u16, 0#u64, 0#u64⟩, 0#u64, .TxReady, 0#u64⟩
def starts : event.Event := ⟨⟨13000#u64, 1#u16, 1#u64, 0#u64⟩, 1#u64, .PacketArrival, 8#u64⟩

def reaches : event.Event := ⟨⟨13000#u64, 0#u16, 3#u64, 6#u64⟩, 1#u64, .RemoteArrival, 10#u64⟩

/-! ## The runs

`told` is what a call schedules. A timeout that comes too late, or a tick that sends nothing, would schedule nothing. -/

def told (c : alloc.vec.Vec event.Event) : List (event.EventKind × ℕ × ℕ) := c.val.map fun e => (e.kind, e.key.time_ns.val, e.payload.val)

scoped notation "pacing" => scalar.host.TransitionState.dispatch_host_pacing_timer false false
scoped notation "timeout" => scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout false false
scoped notation "service" => scalar.host.TransitionState.host_tx_ready false false
scoped notation "source_start" => scalar.host.TransitionState.host_packet_arrival false

set_option maxHeartbeats 1000000 in
theorem pacing_local : ∃ l' c, pacing q₀ n₀ paces (vec []) = ok (.Ok (), l', c) ∧ told c = [(.PacingTimer, 21000, 7)] := ⟨_, _, by runs [roce.RocePacerState.read_discriminant], by simp [told, vlit]⟩
set_option maxHeartbeats 1000000 in
theorem pacing_serial : ∃ g' c, pacing q n₀ paces (vec []) = ok (.Ok (), g', c) ∧ told c = [(.PacingTimer, 21000, 7)] := ⟨_, _, by runs [roce.RocePacerState.read_discriminant], by simp [told, vlit]⟩
set_option maxHeartbeats 1000000 in
theorem timeout_local : ∃ l' c, timeout q₀ n₀ expires (vec []) = ok (.Ok (), l', c) ∧ told c = [(.RetransmissionTimeout, 21000, 7)] := ⟨_, _, by runs [roce.RocePacerState.read_discriminant], by simp [told, vlit]⟩
set_option maxHeartbeats 1000000 in
theorem timeout_serial : ∃ g' c, timeout q n₀ expires (vec []) = ok (.Ok (), g', c) ∧ told c = [(.RetransmissionTimeout, 21000, 7)] := ⟨_, _, by runs [roce.RocePacerState.read_discriminant], by simp [told, vlit]⟩
theorem service_local : ∃ l' c, service q₀ n₀ serves (vec []) none = ok (.Ok (), l', c, none) ∧ told c = [(.TxComplete, 14000, 9), (.RemoteArrival, 14000, 9)] := ⟨_, _, by runs [], by simp [told, vlit]⟩
theorem service_serial : ∃ g' c, service q n₀ serves (vec []) none = ok (.Ok (), g', c, none) ∧ told c = [(.TxComplete, 14000, 9), (.RemoteArrival, 14000, 9)] := ⟨_, _, by runs [], by simp [told, vlit]⟩
theorem source_local : ∃ l' c, source_start q₁ n₁ starts (vec []) = ok (.Ok (), l', c) ∧ told c = [(.PacketArrival, 21000, 13), (.TxReady, 13000, 8)] := ⟨_, _, by runs [], by simp [told, vlit]⟩
theorem source_serial : ∃ g' c, source_start q n₁ starts (vec []) = ok (.Ok (), g', c) ∧ told c = [(.PacketArrival, 21000, 13), (.TxReady, 13000, 8)] := ⟨_, _, by runs [], by simp [told, vlit]⟩
theorem plain_local : ∃ l' c, feedback q₁ n₁ reaches (vec []) = ok (.Ok (), l', c) ∧ told c = [] := ⟨_, _, by runs [], by simp [told, vlit]⟩
theorem plain_serial : ∃ g' c, feedback q n₁ reaches (vec []) = ok (.Ok (), g', c) ∧ told c = [] := ⟨_, _, by runs [], by simp [told, vlit]⟩

/-! ## The premises -/

theorem pairs_entries (mode node hosts sw b ps x y z f i) (p : ℕ) : packets { state mode node hosts sw b ps x y z with has_selective_roce := f, image := i } p =
    (ps.find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := entries mode node hosts sw b ps x y z p

/-- The packets 7 to 10, and no others. -/
theorem each' {P : ℕ → Prop} (seven : P 7) (eight : P 8) (nine : P 9) (ten : P 10) (no : ∀ p, p ≠ 7 → p ≠ 8 → p ≠ 9 → p ≠ 10 → P p) (p : ℕ) : P p := by
  by_cases h : p = 10
  · exact h ▸ ten
  · revert h; revert p; exact each (fun _ => seven) (fun _ => eight) (fun _ => nine) fun p x y z w => no p x y z w

theorem pairs_selects : selects pairs n₀ = true ∧ selects pairs n₁ = false := by
  constructor <;> simp [selects, LocalProof.hosts, home, n₀, n₁, pairs, p₀, p₁, host, vec_val]

theorem pair_store : StoreProof.StoreInv StoreProof.payloadOf q.packets := by stores [q, token', first, waits, comes]

theorem pair₀ : Part n₀ q q₀ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := pairs_selects.1.symm
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats q₀.hosts 0 = some (p₀, listed 0#u64) from rfl).symm.trans h
    cases sole r; exact owners.1
  level := rfl
  scales := fun _ => rfl
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, q, q₀, state, n₀, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, q₀, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, q₀, state, slice_val'] at h
  orders := nofun
  store := pair_store
  lstore := by stores [q₀, token', waits]
  rests := nofun
  held := each' (both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) (gone (by decide)) (both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩) (gone (by decide)) fun p x y z w => by
    rw [show waiting q₀ = [9] from rfl]; simp only [q, q₀, pairs_entries]; simp [token', first, waits, comes, Ne.symm x, Ne.symm y, Ne.symm z, Ne.symm w]; exact gone (by simpa using z)

theorem pair₁ : Part n₁ q q₁ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := pairs_selects.2.symm
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats q₁.hosts 0 = some (p₁, listed 1#u64) from rfl).symm.trans h
    cases sole r; exact owners.2.2.2
  level := rfl
  scales := fun _ => rfl
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, q, q₁, state, n₁, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, q₁, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, q₁, state, slice_val'] at h
  orders := nofun
  store := pair_store
  lstore := by stores [q₁, first, comes]
  rests := nofun
  held := each' (gone (by decide)) (both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) (gone (by decide)) (both ⟨⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) fun p x y z w => by
    rw [show waiting q₁ = [] from rfl]; simp only [q, q₁, pairs_entries]; simp [token', first, waits, comes, Ne.symm x, Ne.symm y, Ne.symm z, Ne.symm w]; exact gone (by simp)

theorem pair_share (p : ℕ) : sent (packets q₁ p) + sent (packets q₀ p) ≤ sent (packets q p) := by
  revert p; exact each' (by decide) (by decide) (by decide) (by decide) fun p x y z w => by
    simp only [q, q₀, q₁, pairs_entries]; simp [token', first, waits, comes, Ne.symm x, Ne.symm y, Ne.symm z, Ne.symm w, sent]

theorem idle₀ (p : ℕ) (y) (h : packets q₀ p = some y) : y.resident.transmitters = 0 := by
  revert y; revert p; exact each (fun _ h => by cases h; rfl) nofun (fun _ h => by cases h; rfl) fun p x y z e h => by
    simp only [q₀, pairs_entries] at h; simp [token', waits, Ne.symm x, Ne.symm z] at h

/-- Host 0 uses selective repeat, and the serial flag is set. -/
theorem chosen₀ : Chosen n₀ q := ⟨fun _ => rfl, fun h => by rw [show q.image = pairs from rfl, pairs_selects.1] at h; cases h⟩

/-- Host 1 does not use selective repeat, although the serial flag is set. -/
theorem chosen₁ : Chosen n₁ q := ⟨fun _ => rfl, fun _ s h => by cases (show (HostArm.states q.hosts)[1]? = some _ from rfl).symm.trans h; rfl⟩
theorem flags : q.has_selective_roce = true ∧ q₁.has_selective_roce = false := ⟨rfl, rfl⟩

theorem apart₀ : Apart n₀ n₁ := ⟨by decide, fun _ => by simp [home, n₀, n₁]⟩
theorem apart₁ : Apart n₁ n₀ := ⟨by decide, fun _ => by simp [home, n₀, n₁]⟩

/-! ## The cases

Each call returns in both engines with the same events, and leaves the states of both workers as parts of the serial state. -/

/-- The queue pair sends its next packet. -/
theorem pacing_case : ∃ g' l' c, pacing q n₀ paces (vec []) = ok (.Ok (), g', c) ∧ pacing q₀ n₀ paces (vec []) = ok (.Ok (), l', c) ∧ told c ≠ [] ∧
    Part n₀ g' l' ∧ Part n₁ g' q₁ := by
  obtain ⟨g', c, serial, told⟩ := pacing_serial
  obtain ⟨l', c', local', _⟩ := pacing_local
  obtain ⟨rfl, T⟩ := host_pacing_same pair₀ rfl rfl chosen₀ (idle₀ _) (by decide) (fun _ => rfl) serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, host_pacing_elsewhere pair₁ pair₀ rfl rfl chosen₀ apart₀ pair_share (fun _ => rfl) (idle₀ _) (by decide) (fun _ => rfl) serial local'⟩

/-- The oldest packet of the queue pair is lost, and the sender starts again at it. -/
theorem timeout_case : ∃ g' l' c, timeout q n₀ expires (vec []) = ok (.Ok (), g', c) ∧ timeout q₀ n₀ expires (vec []) = ok (.Ok (), l', c) ∧ told c ≠ [] ∧
    Part n₀ g' l' ∧ Part n₁ g' q₁ := by
  obtain ⟨g', c, serial, told⟩ := timeout_serial
  obtain ⟨l', c', local', _⟩ := timeout_local
  obtain ⟨rfl, T⟩ := host_timeout_same pair₀ rfl chosen₀ (fun _ _ _ h => by cases h) serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, host_timeout_elsewhere pair₁ pair₀ rfl chosen₀ apart₀ pair_share (fun _ _ _ h => by cases h) serial local'⟩

/-- The link of host 0 starts the packet that waits. -/
theorem service_case : ∃ g' l' c, service q n₀ serves (vec []) none = ok (.Ok (), g', c, none) ∧ service q₀ n₀ serves (vec []) none = ok (.Ok (), l', c, none) ∧ told c ≠ [] ∧
    Part n₀ g' l' ∧ Part n₁ g' q₁ := by
  obtain ⟨g', c, serial, told⟩ := service_serial
  obtain ⟨l', c', local', _⟩ := service_local
  obtain ⟨rfl, T⟩ := host_tx_ready_same pair₀ rfl (by decide) (needless rfl) serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, host_tx_ready_elsewhere pair₁ pair₀ apart₀ rfl pair_share (by decide) (needless rfl) serial local'⟩

/-- The constant source sends its first packet. The serial engine and host 0 use selective repeat, and host 1 does not. -/
theorem source_case : ∃ g' l' c, source_start q n₁ starts (vec []) = ok (.Ok (), g', c) ∧ source_start q₁ n₁ starts (vec []) = ok (.Ok (), l', c) ∧ told c ≠ [] ∧
    Part n₁ g' l' ∧ Part n₀ g' q₀ := by
  obtain ⟨g', c, serial, told⟩ := source_serial
  obtain ⟨l', c', local', _⟩ := source_local
  have fresh : ∀ y, packets q₁ starts.payload.val = some y → y.resident.transmitters = 0 := fun _ h => by cases h; rfl
  obtain ⟨rfl, T⟩ := host_packet_arrival_same (S := false) pair₁ rfl fresh nofun serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, host_packet_arrival_elsewhere (S := false) pair₀ pair₁ rfl apart₁ (fun p => Nat.add_comm _ _ ▸ pair_share p) rfl fresh nofun serial local'⟩

/-- A packet without a transport arrives at host 1. The two engines run different variants of the handler. -/
theorem plain_case : ∃ g' l' c, feedback q n₁ reaches (vec []) = ok (.Ok (), g', c) ∧ feedback q₁ n₁ reaches (vec []) = ok (.Ok (), l', c) ∧
    Part n₁ g' l' ∧ Part n₀ g' q₀ := by
  obtain ⟨g', c, serial, _⟩ := plain_serial
  obtain ⟨l', c', local', _⟩ := plain_local
  have fresh : ∀ y, packets q₁ reaches.payload.val = some y → y.resident.transmitters = 0 := fun _ h => by cases h; rfl
  obtain ⟨rfl, T⟩ := remote_arrival_same pair₁ rfl rfl chosen₁ fresh (by decide) (unpicked rfl) nofun serial local'
  exact ⟨g', l', c, serial, local', T.part, remote_arrival_elsewhere pair₀ pair₁ rfl rfl chosen₁ apart₁ (fun p => Nat.add_comm _ _ ▸ pair_share p) (fun _ h => by cases h) fresh
    (by decide) (unpicked rfl) nofun serial local'⟩

end LocalCase
