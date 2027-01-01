import Proof.Local.Network
import Proof.Local.Returns
import Proof.Local.HostRoute

/-! # An acknowledgment at a TCP sender

The network of [Network.lean](Network.lean). Host 1 sent the segments 0 and 1000 of flow 1, and packet 7
acknowledges the first. The ledger of host 1 loses this segment, and gets the segment 2000 that the window
now permits. Segment 1000 still waits in the queue. Host 0 has a segment of flow 0 in its own ledger.
Both calls return, in `Full`. -/

namespace LocalCase

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof hiding vec slice

/-! ## The states -/

def sender (flow : U64) (id : U64) : image.FlowGeneratorState :=
  { flow, packets_emitted := 2#u64, bytes_emitted := 2000#u64, next_emission := ⟨.Blocked, 0#u64, id⟩, rng_state := 0#u64, feedback := ⟨0#u64, 0#u64, 0#u64⟩
    kind := .Tcp ⟨3000#u64, 1000#u64, 64#u64, 2000#u64, 0#u64, 2000#u64, 0#u64, 0#u64, id, 1#u64, some ⟨id, 0#u64, 900#u64, 1#u64, 900#u64⟩, 0#u64, 0#u64, 900#u64,
      .Reno ⟨1000#u64, 4000#u64, 9000#u64, .SlowStart, 0#u64, 0#u64, 0#u64⟩⟩ }

/-- A host that sends `flow`, with the packet `id` in its queue. -/
def source (flow link id : U64) : image.HostState := { host link [id] none 3#u64 with generators := vec [sender flow id] (by simp), tx_ready_pending := true }
def listed (flow : U64) : stage_index.HostStageSlot := ⟨⟨.One (Array.make 1#usize [(flow, 0#usize)]), .Many (vec []), none, ()⟩, (), (), ()⟩

def sent' (id flow seq : U64) : image.PacketDescriptor := ⟨id, flow, 1000#u64, false, .TcpData ⟨seq, 0#u64, false⟩⟩
def ack : image.PacketDescriptor := ⟨7#u64, 1#u64, 64#u64, false, .TcpAck ⟨1000#u64, 1000#u64, 0#u64⟩⟩

def rows₀ : event.FlowId × alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global := (0#u64, ⟨[(1000#u64, sent' 9#u64 0#u64 1000#u64)]⟩)
def rows₁ : event.FlowId × alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global :=
  (1#u64, ⟨[(0#u64, sent' 5#u64 1#u64 0#u64), (1000#u64, sent' 8#u64 1#u64 1000#u64)]⟩)

def wait (id flow : U64) : scalar.ResidentPacket := ⟨sent' id flow 1000#u64, some 0#u64, 0#u64, 0#u32, false⟩

def a : scalar.TransitionState := { state .Full none (.Table ⟨vec [source 0#u64 0#u64 9#u64, source 1#u64 9#u64 8#u64], vec [listed 0#u64, listed 1#u64]⟩) [switch 1#u64 none, switch 2#u64 none] [vec [0#u64], vec [0#u64]]
  [⟨ack, some 0#u64, 1#u64, 0#u32, false⟩, wait 8#u64 1#u64, wait 9#u64 0#u64] (by decide) (by decide) (by decide) with tcp_sent_segments := ⟨[rows₀, rows₁]⟩ }
def b₀ : scalar.TransitionState := { state .Full (some n₀) (.Local ⟨source 0#u64 0#u64 9#u64, listed 0#u64⟩) [] [] [wait 9#u64 0#u64] (by decide) (by decide) (by decide)
  with tcp_sent_segments := ⟨[rows₀]⟩ }
def b₁ : scalar.TransitionState := { state .Full (some n₁) (.Local ⟨source 1#u64 9#u64 8#u64, listed 1#u64⟩) [] [] [⟨ack, none, 0#u64, 0#u32, false⟩, wait 8#u64 1#u64] (by decide) (by decide) (by decide)
  with tcp_sent_segments := ⟨[rows₁]⟩ }

def acks : event.Event := ⟨⟨5#u64, 0#u16, 3#u64, 4#u64⟩, 1#u64, .RemoteArrival, 7#u64⟩

scoped notation "feedback" => scalar.host.TransitionState.host_remote_arrival false false false

theorem ack_local : ∃ l' c, feedback b₁ n₁ acks (vec []) = ok (.Ok (), l', c) := by
  exact ⟨_, _, by runs [tcp.TcpPhase.read_discriminant]⟩

theorem ack_serial : ∃ g' c, feedback a n₁ acks (vec []) = ok (.Ok (), g', c) := by
  exact ⟨_, _, by runs [tcp.TcpPhase.read_discriminant]⟩

/-! ## The premises -/

theorem sole {flow f p} (h : stage_index.KeyedList.first_position (listed flow).index.generators_by_flow f = ok (some p)) : f = flow := by
  simp [stage_index.KeyedList.first_position, listed, stage_index.position_at, Array.to_slice, Array.make, lift, Slice.index_usize, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] at h
  split at h
  · exact ‹flow = f›.symm
  · simp at h

theorem logged (mode node hosts sw b ps x y z log) (p : ℕ) : packets { state mode node hosts sw b ps x y z with tcp_sent_segments := log } p =
    (ps.find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := entries mode node hosts sw b ps x y z p

theorem owners : owns net n₀ 0#u64 = true ∧ owns net n₀ 1#u64 = false ∧ owns net n₁ 0#u64 = false ∧ owns net n₁ 1#u64 = true := by
  have zero : (UScalar.cast .Usize 0#u64 : Usize).val = 0 := by simp [UScalar.cast_val_eq]
  have one : (UScalar.cast .Usize 1#u64 : Usize).val = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.cast_val_eq, h]
  simp [owns, fits, zero, one, net, flows, vec_val, LocalProof.hosts, n₀, n₁]

theorem ack_store : StoreProof.StoreInv StoreProof.payloadOf a.packets := by stores [a, wait, sent', ack]

theorem sender₀ : Part n₀ a b₀ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := by simp [TcpLedger.slice, a, b₀, rows₀, rows₁, state, owners]
  sorted := by simp [TcpLedger.Ordered, a, rows₀, rows₁]
  finds := fun _ i h f p r => by
    cases (show seats b₀.hosts 0 = some (source 0#u64 0#u64 9#u64, listed 0#u64) from rfl).symm.trans h
    cases sole r; exact owners.1
  level := rfl
  scales := fun _ => rfl
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, LocalCase.a, b₀, state, n₀, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, b₀, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, b₀, state, slice_val'] at h
  orders := nofun
  store := ack_store
  lstore := by stores [b₀, wait, sent', ack]
  bare := uncut
  rests := nofun
  held := each (gone (by decide)) (gone (by decide)) (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩) fun p x y z => by
    rw [show waiting b₀ = [9] from rfl]; simp only [a, b₀, logged]; simp [wait, sent', ack, Ne.symm x, Ne.symm y, Ne.symm z]; exact gone (by simpa using z)

theorem sender₁ : Part n₁ a b₁ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := by simp [TcpLedger.slice, a, b₁, rows₀, rows₁, state, owners]
  sorted := by simp [TcpLedger.Ordered, a, rows₀, rows₁]
  finds := fun _ i h f p r => by
    cases (show seats b₁.hosts 0 = some (source 1#u64 9#u64 8#u64, listed 1#u64) from rfl).symm.trans h
    cases sole r; exact owners.2.2.2
  level := rfl
  scales := fun _ => rfl
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, LocalCase.a, b₁, state, n₁, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, b₁, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, b₁, state, slice_val'] at h
  orders := nofun
  store := ack_store
  lstore := by stores [b₁, wait, sent', ack]
  bare := uncut
  rests := nofun
  held := each (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩) (gone (by decide)) fun p x y z => by
    rw [show waiting b₁ = [8] from rfl]; simp only [a, b₁, logged]; simp [wait, sent', ack, Ne.symm x, Ne.symm y, Ne.symm z]; exact gone (by simpa using y)

theorem ack_share (p : ℕ) : sent (packets b₀ p) + sent (packets b₁ p) ≤ sent (packets a p) := by
  revert p; exact each (by decide) (by decide) (by decide) fun p x y z => by
    simp only [a, b₀, b₁, logged]; simp [wait, sent', ack, Ne.symm x, Ne.symm y, Ne.symm z, sent]

theorem acked {y} (h : packets b₁ acks.payload.val = some y) : y.resident.transmitters = 0 := by
  simp only [b₁, logged] at h; cases h; rfl

/-- No host uses selective repeat. -/
theorem usual : Chosen n₁ a := ⟨nofun, fun _ s h => by cases (show (HostArm.states a.hosts)[1]? = some _ from rfl).symm.trans h; rfl⟩

/-- The acknowledgment at host 1: both calls return, schedule the same events, and leave the state of the
    worker of host 1 and the state of the worker of host 0 as parts of the serial state. -/
theorem ack_case : ∃ g' l' c, feedback a n₁ acks (vec []) = ok (.Ok (), g', c) ∧ feedback b₁ n₁ acks (vec []) = ok (.Ok (), l', c) ∧
    Part n₁ g' l' ∧ Part n₀ g' b₀ := by
  obtain ⟨g', c, serial⟩ := ack_serial
  obtain ⟨l', c', local'⟩ := ack_local
  obtain ⟨rfl, T⟩ := remote_arrival_same sender₁ rfl rfl usual (fun _ => acked) (by decide) (unpicked rfl) nofun serial local'
  exact ⟨g', l', c, serial, local', T.part, remote_arrival_elsewhere sender₀ sender₁ rfl rfl usual (lone uncut) ⟨by decide, fun _ => by simp [home, n₀, n₁]⟩ ack_share
    (fun y h => by simp only [b₀, logged] at h; cases h) (fun _ => acked) (by decide) (unpicked rfl) nofun serial local'⟩

end LocalCase
