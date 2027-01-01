import Proof.Round.Whole
import Proof.Local.PairCase

/-! # A state that satisfies `Whole`

The network of [Network.lean](../Local/Network.lean): host 0, switch 2, switch 3 and host 1 in a row. One worker has the hosts and the other one the
switches. It is 13,000 ns. Host 0 has the token of its queue pair, packet 7, with a pacing timer and a timeout, and packet 9 waits
there. Switch 2 transmits packet 11, and switch 3 has its arrival already. Switch 3 transmits packet 10, whose arrival at host 1 is
in a message on the way, and packet 12 waits behind it. The source at host 1 has its first packet, 8. So each clause has a case. -/

namespace RoundCase

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof FelProof FelProof.Live DispatchProof LocalProof RoundProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalCase
open LocalProof hiding vec slice

/-! ## The states -/

/-- A switch as in the network, with the packets `behind` in its queue. -/
def port (link : U64) (busy : U64) (behind : List U64) : image.SwitchState :=
  { physical_switch := link, next_origin_seq := 5#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64,
    queues := vec [{
      egress_link := some link, scheduler := .Fifo, queue_capacity_packets := 100#u64, drop_mark := .EcnRamp ⟨9000#u64, 1#u64, 1#u64, 1#u64, 1#u64⟩,
      pfc := none, queue := ⟨behind, behind.length⟩, in_service := some busy, tx_ready_pending := false }] (by simp) }

def flying (count : U64) (time : Option U64) : scalar.ResidentPacket := ⟨⟨10#u64, 0#u64, 1000#u64, false, .Data⟩, time, count, 0#u32, false⟩
def crossing (count : U64) (time : Option U64) : scalar.ResidentPacket := ⟨⟨11#u64, 0#u64, 1000#u64, false, .Data⟩, time, count, 0#u32, false⟩
def behind (time : Option U64) : scalar.ResidentPacket := ⟨⟨12#u64, 0#u64, 1000#u64, false, .Data⟩, time, 0#u64, 0#u32, false⟩

def serial : scalar.TransitionState := { state .Full none (.Table ⟨vec [queues, p₁], vec [listed 0#u64, listed 1#u64]⟩) [port 1#u64 11#u64 [], port 2#u64 10#u64 [12#u64]] [vec [0#u64], vec [1000#u64]]
  [token', LocalCase.first, waits, flying 1#u64 (some 4000#u64), crossing 1#u64 (some 5000#u64), behind (some 4000#u64)] (by decide) (by decide) (by decide) with has_selective_roce := true, image := pairs }
def host₀ : scalar.TransitionState := { state .Full (some n₀) (.Local ⟨queues, listed 0#u64⟩) [] [] [token', waits] (by decide) (by decide) (by decide) with has_selective_roce := true, image := pairs }
def host₁ : scalar.TransitionState := { state .Full (some n₁) (.Local ⟨p₁, listed 1#u64⟩) [] [] [first] (by decide) (by decide) (by decide) with image := pairs }
def switch₂ : scalar.TransitionState := { state .Full (some n₂) .Empty [port 1#u64 11#u64 []] [vec [0#u64]] [crossing 1#u64 none] (by decide) (by decide) (by decide) with image := pairs }
def switch₃ : scalar.TransitionState := { state .Full (some n₃) .Empty [port 2#u64 10#u64 [12#u64]] [vec [1000#u64]] [flying 1#u64 none, crossing 0#u64 none, behind none] (by decide) (by decide) (by decide) with image := pairs }

/-! ## The events -/

def m : Mark := fun _ => false
/-- The first packet of the source at host 1. -/
def first₁ : Raw := ⟨⟨13000#u64, 0#u16, 1#u64, 2#u64⟩, 1#u64, .PacketArrival, 8#u64⟩
/-- Packet 10 reaches host 1. This event is in a message. -/
def flies : Raw := ⟨⟨13000#u64, 0#u16, 3#u64, 4#u64⟩, 1#u64, .RemoteArrival, 10#u64⟩
/-- The timeout and the pacing timer of the queue pair at host 0. Both name its token. -/
def expires₀ : Raw := ⟨⟨13000#u64, 1#u16, 0#u64, 1#u64⟩, 0#u64, .RetransmissionTimeout, 7#u64⟩
def paces₀ : Raw := ⟨⟨13000#u64, 1#u16, 0#u64, 2#u64⟩, 0#u64, .PacingTimer, 7#u64⟩
/-- Switch 3 has transmitted packet 10. -/
def leaves₃ : Raw := ⟨⟨13000#u64, 1#u16, 3#u64, 3#u64⟩, 3#u64, .TxComplete, 10#u64⟩
/-- Host 0 starts packet 9. -/
def ready₀ : Raw := ⟨⟨13000#u64, 2#u16, 0#u64, 0#u64⟩, 0#u64, .TxReady, 0#u64⟩
/-- Packet 11 reaches switch 3, and switch 2 has transmitted it. -/
def lands₃ : Raw := ⟨⟨13500#u64, 0#u16, 2#u64, 4#u64⟩, 3#u64, .RemoteArrival, 11#u64⟩
def leaves₂ : Raw := ⟨⟨13500#u64, 1#u16, 2#u64, 3#u64⟩, 2#u64, .TxComplete, 11#u64⟩

def pending : List Event := [first₁, flies, expires₀, paces₀, leaves₃, ready₀, lands₃, leaves₂].map (project m)
def mail : Mail := ⟨flies, (flying 1#u64 none).descriptor, none, none, none⟩

/-- The token of the queue pair waits nowhere, and no arrival brings it. -/
def left (q : Nat) : Prop := q = 7
/-- The worker of host 0 pinned it. -/
def pin (n : Node) (q : Nat) : Prop := n = n₀ ∧ q = 7

open Classical in
noncomputable def seat (n : Node) : Seat :=
  if n = n₀ then ⟨host₀, [expires₀, paces₀, ready₀].map (project m)⟩ else if n = n₁ then ⟨host₁, [first₁].map (project m)⟩
  else if n = n₂ then ⟨switch₂, [leaves₂].map (project m)⟩ else ⟨switch₃, [leaves₃, lands₃].map (project m)⟩

theorem order : CanonicalPending pending := by unfold CanonicalPending; decide

theorem serial_entries (p : ℕ) : packets serial p = ([token', LocalCase.first, waits, flying 1#u64 (some 4000#u64), crossing 1#u64 (some 5000#u64), behind (some 4000#u64)].find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := pairs_entries ..

/-! ## The serial engine -/

theorem all_nodes {n : Node} : n ∈ serial.image.nodes.val ↔ n = n₀ ∨ n = n₁ ∨ n = n₂ ∨ n = n₃ := by
  change n ∈ [n₀, n₁, n₂, n₃] ↔ _
  simp

theorem seat₀ : seats serial.hosts 0 = some (queues, listed 0#u64) := by simp [seats, HostArm.states, HostArm.indices, serial, state, vec_val]
theorem seat₁ : seats serial.hosts 1 = some (p₁, listed 1#u64) := by simp [seats, HostArm.states, HostArm.indices, serial, state, vec_val]
theorem port₂ : LocalProof.vec serial.switch_states 0 = some (port 1#u64 11#u64 []) := by simp [LocalProof.vec, serial, state, vec_val]
theorem port₃ : LocalProof.vec serial.switch_states 1 = some (port 2#u64 10#u64 [12#u64]) := by simp [LocalProof.vec, serial, state, vec_val]

theorem homes : (home n₀).val = 0 ∧ (home n₁).val = 1 ∧ (home n₂).val = 0 ∧ (home n₃).val = 1 := by simp [home, n₀, n₁, n₂, n₃]

theorem lines₀ : lines serial n₀ = [9] := by simp only [lines, show n₀.kind = .Host from rfl, homes.1, seat_state seat₀]; rfl
theorem lines₁ : lines serial n₁ = [] := by simp only [lines, show n₁.kind = .Host from rfl, homes.2.1, seat_state seat₁]; rfl
theorem lines₂ : lines serial n₂ = [] := by simp only [lines, show n₂.kind = .Switch from rfl, homes.2.2.1, port₂]; rfl
theorem lines₃ : lines serial n₃ = [12] := by simp only [lines, show n₃.kind = .Switch from rfl, homes.2.2.2, port₃]; rfl
theorem serves₀ (q) : RoundProof.serves serial n₀ q = 0 := by simp only [RoundProof.serves, show n₀.kind = .Host from rfl, homes.1, seat_state seat₀]; rfl
theorem serves₁ (q) : RoundProof.serves serial n₁ q = 0 := by simp only [RoundProof.serves, show n₁.kind = .Host from rfl, homes.2.1, seat_state seat₁]; rfl
theorem serves₂ (q) : RoundProof.serves serial n₂ q = if q = 11 then 1 else 0 := by
  simp [RoundProof.serves, show n₂.kind = .Switch from rfl, homes.2.2.1, port₂, port, vec_val, @eq_comm _ 11 q]
theorem serves₃ (q) : RoundProof.serves serial n₃ q = if q = 10 then 1 else 0 := by
  simp [RoundProof.serves, show n₃.kind = .Switch from rfl, homes.2.2.2, port₃, port, vec_val, @eq_comm _ 10 q]

/-- The packets 7 to 12, and no others. -/
theorem six {P : ℕ → Prop} (a : P 7) (b : P 8) (c : P 9) (d : P 10) (e : P 11) (f : P 12)
    (no : ∀ p, p ≠ 7 → p ≠ 8 → p ≠ 9 → p ≠ 10 → p ≠ 11 → p ≠ 12 → P p) (p : ℕ) : P p := by
  by_cases h : p = 11
  · exact h ▸ e
  by_cases h' : p = 12
  · exact h' ▸ f
  · revert h h'; revert p; exact each' (fun _ _ => a) (fun _ _ => b) (fun _ _ => c) (fun _ _ => d) fun p x y z w u v => no p x y z w u v

/-- The place of each packet. -/
theorem places {q : ℕ} {t : Place} (is : At left serial pending q t) : q = 7 ∧ t = .left ∨ q = 8 ∧ t = .way (project m first₁) ∨ q = 9 ∧ t = .line 0 ∨
    q = 10 ∧ t = .way (project m flies) ∨ q = 11 ∧ t = .way (project m lands₃) ∨ q = 12 ∧ t = .line 3 := by
  cases t with
  | left => exact .inl ⟨is, rfl⟩
  | line i =>
    obtain ⟨n, mem, rfl, inside⟩ := is
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    · rw [lines₀, List.mem_singleton] at inside; exact .inr (.inr (.inl ⟨inside, rfl⟩))
    · rw [lines₁] at inside; cases inside
    · rw [lines₂] at inside; cases inside
    · rw [lines₃, List.mem_singleton] at inside; exact .inr (.inr (.inr (.inr (.inr ⟨inside, rfl⟩))))
  | way e =>
    obtain ⟨mem, brings, rfl⟩ := is
    simp only [pending, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · rcases brings with h | h | h <;> first | cases h.1 | cases h
    · rcases brings with h | h | h
      · cases h
      · cases h
      · exact absurd rfl h.2
    · rcases brings with h | h | h <;> first | cases h.1 | cases h
    · rcases brings with h | h | h <;> first | cases h.1 | cases h
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · rcases brings with h | h | h <;> first | cases h.1 | cases h

theorem there {q : ℕ} {t : Place} : q = 7 ∧ t = .left ∨ q = 8 ∧ t = .way (project m first₁) ∨ q = 9 ∧ t = .line 0 ∨
    q = 10 ∧ t = .way (project m flies) ∨ q = 11 ∧ t = .way (project m lands₃) ∨ q = 12 ∧ t = .line 3 → At left serial pending q t := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact rfl
  · exact ⟨by simp [pending], .inr (.inl rfl), rfl⟩
  · exact ⟨n₀, all_nodes.mpr (.inl rfl), rfl, by simp [lines₀]⟩
  · exact ⟨by simp [pending], .inl rfl, rfl⟩
  · exact ⟨by simp [pending], .inl rfl, rfl⟩
  · exact ⟨n₃, all_nodes.mpr (.inr (.inr (.inr rfl))), rfl, by simp [lines₃]⟩

theorem other_packets (p : ℕ) (a : p ≠ 7) (b : p ≠ 8) (c : p ≠ 9) (d : p ≠ 10) (e : p ≠ 11) (f : p ≠ 12) : packets serial p = none := by
  rw [serial_entries]; simp [token', LocalCase.first, waits, flying, crossing, behind, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e, Ne.symm f]

/-- **The serial engine, between two events.** -/
theorem settled : Settled left serial pending where
  order := order
  single := LocalCase.lone LocalCase.uncut
  known := by
    intro e mem
    simp only [pending, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨n₁, all_nodes.mpr (by simp), rfl⟩
    · exact ⟨n₁, all_nodes.mpr (by simp), rfl⟩
    · exact ⟨n₀, all_nodes.mpr (by simp), rfl⟩
    · exact ⟨n₀, all_nodes.mpr (by simp), rfl⟩
    · exact ⟨n₃, all_nodes.mpr (by simp), rfl⟩
    · exact ⟨n₀, all_nodes.mpr (by simp), rfl⟩
    · exact ⟨n₃, all_nodes.mpr (by simp), rfl⟩
    · exact ⟨n₂, all_nodes.mpr (by simp), rfl⟩
  clean := rfl
  every := six (fun _ _ _ => ⟨_, there (.inl ⟨rfl, rfl⟩)⟩) (fun _ _ _ => ⟨_, there (.inr (.inl ⟨rfl, rfl⟩))⟩) (fun _ _ _ => ⟨_, there (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩)
    (fun _ _ _ => ⟨_, there (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩) (fun _ _ _ => ⟨_, there (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))⟩)
    (fun _ _ _ => ⟨_, there (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))⟩) fun p a b c d e f x h => by rw [other_packets p a b c d e f] at h; cases h
  one := by
    intro q s t a b
    rcases places a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases places b with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> first | rfl | cases h
  stored := by
    intro q s a
    rcases places a with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl, rfl⟩
  counted := by
    have all : ∀ q, sent (packets serial q) = ([n₀, n₁, n₂, n₃].map fun n => RoundProof.serves serial n q).sum := by
      intro q
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, serves₀, serves₁, serves₂, serves₃]
      revert q
      exact six rfl rfl rfl rfl rfl rfl fun p a b c d e f => by rw [other_packets p a b c d e f]; simp [d, e, sent]
    intro q x here
    have := all q
    rw [here] at this; exact this
  rests := by
    intro n mem q inside
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    · exact serves₀ q
    · exact serves₁ q
    · rw [lines₂] at inside; cases inside
    · rw [lines₃, List.mem_singleton] at inside; subst inside; exact serves₃ 12
  quiet := by
    intro e mem kinds n member target
    simp only [pending, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases all_nodes.mp member with rfl | rfl | rfl | rfl <;>
      first
        | exact serves₀ _
        | exact serves₁ _
        | exact serves₂ 7
        | exact serves₂ 8
        | exact serves₃ 7
        | exact serves₃ 8
        | exact serves₃ 11
        | (rcases kinds with h | h | h <;> cases h; done)
        | (rcases target with h | h <;> first | exact absurd rfl h | exact absurd h (by simp [n₂, n₃, project, wire, flies, lands₃]))

/-! ## The workers -/

theorem store : StoreProof.StoreInv StoreProof.payloadOf serial.packets := by
  stores [serial, token', LocalCase.first, waits, flying, crossing, behind]

theorem entries₀ (p : ℕ) : packets host₀ p = ([token', waits].find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := pairs_entries ..
theorem entries₁ (p : ℕ) : packets host₁ p = ([LocalCase.first].find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := pairs_entries ..
theorem entries₂ (p : ℕ) : packets switch₂ p = ([crossing 1#u64 none].find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := pairs_entries ..
theorem entries₃ (p : ℕ) : packets switch₃ p = ([flying 1#u64 none, crossing 0#u64 none, behind none].find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := pairs_entries ..

theorem no₀ (p : ℕ) (a : p ≠ 7) (c : p ≠ 9) : packets host₀ p = none := by rw [entries₀]; simp [token', waits, Ne.symm a, Ne.symm c]
theorem no₁ (p : ℕ) (b : p ≠ 8) : packets host₁ p = none := by rw [entries₁]; simp [LocalCase.first, Ne.symm b]
theorem no₂ (p : ℕ) (e : p ≠ 11) : packets switch₂ p = none := by rw [entries₂]; simp [crossing, Ne.symm e]
theorem no₃ (p : ℕ) (d : p ≠ 10) (e : p ≠ 11) (f : p ≠ 12) : packets switch₃ p = none := by
  rw [entries₃]; simp [flying, crossing, behind, Ne.symm d, Ne.symm e, Ne.symm f]

/-- An exact copy that is not transmitted. -/
theorem same {w : Prop} {s : U32} {a b : LocalProof.Entry} (eq : a.descriptor = b.descriptor) (zero : b.resident.transmitters = 0) (alive : a.resident.terminal = false)
    (time : w → a.sourceTime = b.sourceTime) : Held w s (some a) (some b) :=
  both ⟨fun h => absurd zero h, by omega, fun _ => ⟨eq, alive⟩⟩ fun h => ⟨zero, time h⟩

theorem part₀ : Part n₀ serial host₀ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := pairs_selects.1.symm
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats host₀.hosts 0 = some (queues, listed 0#u64) from rfl).symm.trans h
    cases sole r; exact owners.1
  level := rfl
  scales := fun _ => rfl
  role := by constructor <;> rfl
  hosts := fun a h => by
    cases (show seats host₀.hosts 0 = some (queues, listed 0#u64) from rfl).symm.trans h
    rw [homes.1]; exact seat₀
  switches := fun a h => by simp [LocalProof.vec, host₀, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, host₀, state, slice_val'] at h
  orders := nofun
  store := store
  lstore := by stores [host₀, token', waits]
  bare := LocalCase.uncut
  held := six (same rfl rfl rfl fun w => absurd w (by decide)) (gone (by decide)) (same rfl rfl rfl fun _ => rfl) (gone (by decide)) (gone (by decide)) (gone (by decide))
    fun p a b c d e f => by rw [no₀ p a c]; exact gone (by rw [show waiting host₀ = [9] from rfl]; simpa using c)
  rests := nofun

theorem part₁ : Part n₁ serial host₁ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := pairs_selects.2.symm
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats host₁.hosts 0 = some (p₁, listed 1#u64) from rfl).symm.trans h
    cases sole r; exact owners.2.2.2
  level := rfl
  scales := fun _ => rfl
  role := by constructor <;> rfl
  hosts := fun a h => by
    cases (show seats host₁.hosts 0 = some (p₁, listed 1#u64) from rfl).symm.trans h
    rw [homes.2.1]; exact seat₁
  switches := fun a h => by simp [LocalProof.vec, host₁, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, host₁, state, slice_val'] at h
  orders := nofun
  store := store
  lstore := by stores [host₁, LocalCase.first]
  bare := LocalCase.uncut
  held := six (gone nofun) (same rfl rfl rfl nofun) (gone nofun) (gone nofun) (gone nofun) (gone nofun) fun p a b c d e f => by rw [no₁ p b]; exact gone nofun
  rests := nofun

theorem part₂ : Part n₂ serial switch₂ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ _ h => by simp [seats, HostArm.states, switch₂, state] at h
  level := rfl
  scales := nofun
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, switch₂, state] at h
  switches := fun a h => by simpa [LocalProof.vec, homes.2.2.1, serial, switch₂, state, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, homes.2.2.1, serial, switch₂, state, slice_val'] using h
  orders := fun _ _ => rfl
  store := store
  lstore := by stores [switch₂, crossing]
  bare := LocalCase.uncut
  held := six (gone nofun) (gone nofun) (gone nofun) (gone nofun) (both ⟨fun _ => .refl _, Nat.le_refl _, nofun⟩ nofun) (gone nofun) fun p a b c d e f => by rw [no₂ p e]; exact gone nofun
  rests := nofun

theorem part₃ : Part n₃ serial switch₃ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := bare
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ _ h => by simp [seats, HostArm.states, switch₃, state] at h
  level := rfl
  scales := nofun
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, switch₃, state] at h
  switches := fun a h => by simpa [LocalProof.vec, homes.2.2.2, serial, switch₃, state, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, homes.2.2.2, serial, switch₃, state, slice_val'] using h
  orders := fun _ _ => rfl
  store := store
  lstore := by stores [switch₃, flying, crossing, behind]
  bare := LocalCase.uncut
  held := six (gone nofun) (gone nofun) (gone nofun) (both ⟨fun _ => .refl _, Nat.le_refl _, nofun⟩ nofun) (same rfl rfl rfl nofun) (same rfl rfl rfl nofun)
    fun p a b c d e f => by rw [no₃ p d e f]; exact gone nofun
  rests := fun p h => by
    have : p = 12 := List.mem_singleton.mp h
    subst this; exact ⟨_, rfl, rfl⟩

theorem at₀ : seat n₀ = ⟨host₀, [expires₀, paces₀, ready₀].map (project m)⟩ := ite_eq_left rfl
theorem at₁ : seat n₁ = ⟨host₁, [first₁].map (project m)⟩ := by simp [seat, n₀, n₁]
theorem at₂ : seat n₂ = ⟨switch₂, [leaves₂].map (project m)⟩ := by simp [seat, n₀, n₁, n₂]
theorem at₃ : seat n₃ = ⟨switch₃, [leaves₃, lands₃].map (project m)⟩ := by simp [seat, n₀, n₁, n₂, n₃]

/-- **All workers together are the serial engine**: `Whole` has a state that satisfies it. The states at the start of the run are these too. -/
theorem whole : Whole m left pin (serial, fun n => (seat n).state) serial pending [mail] seat where
  part := by
    intro n mem
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    · rw [at₀]; exact part₀
    · rw [at₁]; exact part₁
    · rw [at₂]; exact part₂
    · rw [at₃]; exact part₃
  seated := by
    intro n mem host
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    · rw [at₀]; exact Option.some_ne_none (queues, listed 0#u64)
    · rw [at₁]; exact Option.some_ne_none (p₁, listed 1#u64)
    · cases host
    · cases host
  clean := by
    intro n mem
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    · rw [at₀]; rfl
    · rw [at₁]; rfl
    · rw [at₂]; rfl
    · rw [at₃]; rfl
  events := by
    intro n mem
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    · rw [at₀]; simp [here, pending, mail, Mail.shown, project, wire, first₁, flies, expires₀, paces₀, leaves₃, ready₀, lands₃, leaves₂, n₀, key]
    · rw [at₁]; simp [here, pending, mail, Mail.shown, project, wire, first₁, flies, expires₀, paces₀, leaves₃, ready₀, lands₃, leaves₂, n₁, key]
    · rw [at₂]; simp [here, pending, mail, Mail.shown, project, wire, first₁, flies, expires₀, paces₀, leaves₃, ready₀, lands₃, leaves₂, n₂, key]
    · rw [at₃]; simp [here, pending, mail, Mail.shown, project, wire, first₁, flies, expires₀, paces₀, leaves₃, ready₀, lands₃, leaves₂, n₃, key]
  counts := by
    intro n mem
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    · simp only [at₀, serves₀]; exact six rfl rfl rfl rfl rfl rfl fun p a b c d e f => by rw [no₀ p a c]; rfl
    · simp only [at₁, serves₁]; exact six rfl rfl rfl rfl rfl rfl fun p a b c d e f => by rw [no₁ p b]; rfl
    · simp only [at₂, serves₂]; exact six rfl rfl rfl rfl rfl rfl fun p a b c d e f => by rw [no₂ p e, ite_eq_right e]; rfl
    · simp only [at₃, serves₃]; exact six rfl rfl rfl rfl rfl rfl fun p a b c d e f => by rw [no₃ p d e f, ite_eq_right d]; rfl
  reason := by
    intro n mem q idle
    obtain ⟨y, here, zero⟩ := idle
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    · rw [at₀] at here
      by_cases a : q = 7
      · exact ⟨_, there (.inl ⟨a, rfl⟩), rfl, a⟩
      by_cases c : q = 9
      · exact ⟨_, there (.inr (.inr (.inl ⟨c, rfl⟩))), rfl⟩
      rw [no₀ q a c] at here; cases here
    · rw [at₁] at here
      by_cases b : q = 8
      · exact ⟨_, there (.inr (.inl ⟨b, rfl⟩)), rfl, by simp [mail, Mail.shown, project, wire, first₁, flies, key]⟩
      rw [no₁ q b] at here; cases here
    · rw [at₂] at here
      by_cases e : q = 11
      · subst e; cases here; cases zero
      rw [no₂ q e] at here; cases here
    · rw [at₃] at here
      by_cases d : q = 10
      · subst d; cases here; cases zero
      by_cases e : q = 11
      · exact ⟨_, there (.inr (.inr (.inr (.inr (.inl ⟨e, rfl⟩))))), rfl, by simp [mail, Mail.shown, project, wire, lands₃, flies, key]⟩
      by_cases f : q = 12
      · exact ⟨_, there (.inr (.inr (.inr (.inr (.inr ⟨f, rfl⟩))))), rfl⟩
      rw [no₃ q d e f] at here; cases here
  brought := by
    intro n mem e there brings
    unfold Brings at brings
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    all_goals
      first
        | rw [at₀] at there ⊢
        | rw [at₁] at there ⊢
        | rw [at₂] at there ⊢
        | rw [at₃] at there ⊢
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at there
      rcases there with rfl | rfl | rfl <;> first
        | exact Option.some_ne_none _
        | (rcases brings with h | h | ⟨h, _⟩ <;> cases h)
  pins := by
    rintro n mem q ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, _, by rw [at₀]; rfl, fun z h => by cases h; rfl⟩
  flies := ⟨List.nodup_singleton _, fun f mem => by
    cases List.mem_singleton.mp mem
    exact ⟨by simp [pending, mail, Mail.shown], rfl, _, rfl, rfl, rfl, rfl⟩⟩
  books := ⟨[], [], .nil _, .nil, nofun, fun n _ => .nil _⟩
  earlier := by
    intro n mem q old
    rcases all_nodes.mp mem with rfl | rfl | rfl | rfl
    · rw [at₀] at old; exact (old.1 rfl).elim
    · rw [at₁] at old; exact (old.1 rfl).elim
    · rw [at₂] at old; exact (old.1 rfl).elim
    · rw [at₃] at old; exact (old.1 rfl).elim
  unowned := fun _ _ => rfl

end RoundCase
