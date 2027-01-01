import Proof.Local.PairCase
import Proof.Local.SwitchPause

/-! # A run with spraying

Two leaf switches, 2 and 3, and two spine switches, 4 and 5. A packet from host 0 to host 1 has two paths. Host 0 sends the
flows 0 and 1, and host 1 sends flow 2. All three are sprayed, and the path choice is `Random`. Five calls start from the
same state, all at 13,000 ns:

- at host 0, the first packet of flow 0, 7, starts and gets its choice, while packet 9 of flow 1 waits with a choice;
- at host 0, the link starts packet 9;
- at switch 2, packet 8 arrives, and its choice sends it to switch 5;
- at host 1, packet 10 arrives, and its choice is dropped;
- at host 1, packet 11 of flow 2 gets its choice and wakes the idle link.

All calls return, in `Full`. -/

namespace LocalCase.Spray

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.Small hiding packets
open DispatchProof.SwitchArm (packets)
open LocalProof hiding vec slice

/-! ## The network -/

def fabric : spray.SprayFabric :=
  { kind := .Rail, param_a := 2#u32, param_b := 2#u32, host_switch := vec [0#u32, 1#u32], host_uplink := vec [0#u64, 1#u64], host_downlink := vec [2#u64, 3#u64]
    link_a := vec [4#u64, 5#u64, 6#u64, 7#u64], link_b := vec [8#u64, 9#u64, 10#u64, 11#u64], link_c := vec [], link_d := vec [] }
def path (key : U64) (src dst : U32) (sent : U64) : spray.SprayFlowState := ⟨key, src, dst, sent, none, none⟩
def plan : spray.SprayImage := ⟨⟨.Random, 0#u32, 0#u8, 0#u64⟩, fabric, vec [path 10#u64 0#u32 1#u32 0#u64, path 11#u64 0#u32 1#u32 0#u64, path 12#u64 1#u32 0#u32 0#u64], vec [], vec []⟩

def link (id src dst : U64) : image.LinkDescriptor := ⟨id, src, dst, 8000000000#u64, 500#u64⟩
def flow (id src dst : U64) (there back : List U64) (h : there.length ≤ 4294967295 := by decide) (h' : back.length ≤ 4294967295 := by decide) : image.FlowDescriptor :=
  ⟨id, src, dst, 0#u8, 0#u8, false, vec there h, vec back h'⟩
def web : image.SimulationImage := { net with
  stop_time_ns := 1000000#u64
  nodes := vec [n₀, n₁, n₂, n₃, ⟨4#u64, .Switch, 2#u32⟩, ⟨5#u64, .Switch, 3#u32⟩]
  flows := vec [flow 0#u64 0#u64 1#u64 [0#u64, 4#u64, 9#u64, 3#u64] [1#u64, 6#u64, 8#u64, 2#u64], flow 1#u64 0#u64 1#u64 [0#u64, 4#u64, 9#u64, 3#u64] [1#u64, 6#u64, 8#u64, 2#u64],
    flow 2#u64 1#u64 0#u64 [1#u64, 6#u64, 8#u64, 2#u64] [0#u64, 4#u64, 9#u64, 3#u64]]
  links := vec [link 0#u64 0#u64 2#u64, link 1#u64 1#u64 3#u64, link 2#u64 2#u64 0#u64, link 3#u64 3#u64 1#u64, link 4#u64 2#u64 4#u64, link 5#u64 2#u64 5#u64,
    link 6#u64 3#u64 4#u64, link 7#u64 3#u64 5#u64, link 8#u64 4#u64 2#u64, link 9#u64 4#u64 3#u64, link 10#u64 5#u64 2#u64, link 11#u64 5#u64 3#u64]
  spray := some plan }

/-! ## The states -/

def port (l : U64) : image.SwitchQueueState :=
  { egress_link := some l, scheduler := .Fifo, queue_capacity_packets := 100#u64, drop_mark := .TailDrop, pfc := none, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := false }
def hub (id a b c : U64) : image.SwitchState :=
  { physical_switch := id, next_origin_seq := 5#u64, arrived_packets := 0#u64, dropped_packets := 0#u64, departed_packets := 0#u64, queues := vec [port a, port b, port c] (by simp) }

def u₀ : image.HostState := { host 0#u64 [9#u64] none 3#u64 with
  generators := vec [source' 0#u64 7#u64 (.Constant ⟨13000#u64, 8000#u64, 1000#u64, .Bytes 3000#u64⟩) 0#u64 0#u64], tx_ready_pending := true }
def u₁ : image.HostState := { host 1#u64 [] none 3#u64 with
  generators := vec [source' 2#u64 11#u64 (.Constant ⟨13000#u64, 8000#u64, 1000#u64, .Bytes 3000#u64⟩) 0#u64 0#u64] }

/-- A data packet. -/
def data (id flow : U64) (time : Option U64) : scalar.ResidentPacket := ⟨⟨id, flow, 1000#u64, false, .Data⟩, time, 0#u64, 0#u32, false⟩

abbrev fresh : spray.SprayEpochCache := ⟨0#u64, 0#u32, false, false⟩
def chosen (flows : scalar.SprayFlowStore) (es : List scalar.SprayPacketEntry) (h : es.length ≤ 4294967295 := by decide) : Option scalar.SprayRuntime := some ⟨flows, .Small (vec es h), vec [], vec []⟩

def v : scalar.TransitionState := { state .Full none (.Table ⟨vec [u₀, u₁], vec [listed 0#u64, listed 2#u64]⟩)
    [hub 2#u64 2#u64 4#u64 5#u64, hub 3#u64 3#u64 6#u64 7#u64, hub 4#u64 8#u64 9#u64 9#u64, hub 5#u64 10#u64 11#u64 11#u64]
    [vec [0#u64, 0#u64, 0#u64], vec [0#u64, 0#u64, 0#u64], vec [0#u64, 0#u64, 0#u64], vec [0#u64, 0#u64, 0#u64]]
    [data 7#u64 0#u64 none, data 8#u64 0#u64 (some 4000#u64), data 9#u64 1#u64 (some 5000#u64), data 10#u64 1#u64 (some 4000#u64), data 11#u64 2#u64 none] (by decide) (by decide) (by decide) with
  image := web
  spray := chosen (.Dense (vec [path 10#u64 0#u32 1#u32 3#u64, path 11#u64 0#u32 1#u32 4#u64, path 12#u64 1#u32 0#u32 0#u64]) (vec [fresh, fresh, fresh])) [⟨8#u64, 1#u32⟩, ⟨9#u64, 0#u32⟩, ⟨10#u64, 1#u32⟩] }
def v₀ : scalar.TransitionState := { state .Full (some n₀) (.Local ⟨u₀, listed 0#u64⟩) [] [] [data 7#u64 0#u64 none, data 9#u64 1#u64 (some 5000#u64)] (by decide) (by decide) (by decide) with
  image := web
  spray := chosen (.Local (vec [0#u64, 1#u64]) (vec [path 10#u64 0#u32 1#u32 3#u64, path 11#u64 0#u32 1#u32 4#u64]) (vec [fresh, fresh])) [⟨9#u64, 0#u32⟩] }
def v₁ : scalar.TransitionState := { state .Full (some n₁) (.Local ⟨u₁, listed 2#u64⟩) [] [] [data 10#u64 1#u64 none, data 11#u64 2#u64 none] (by decide) (by decide) (by decide) with
  image := web
  spray := chosen (.Local (vec [2#u64]) (vec [path 12#u64 1#u32 0#u32 0#u64]) (vec [fresh])) [⟨10#u64, 1#u32⟩] }
def v₂ : scalar.TransitionState := { state .Full (some n₂) .Empty [hub 2#u64 2#u64 4#u64 5#u64] [vec [0#u64, 0#u64, 0#u64]] [data 8#u64 0#u64 none] (by decide) (by decide) (by decide) with
  image := web
  spray := chosen .Empty [⟨8#u64, 1#u32⟩] }

def begins : event.Event := ⟨⟨13000#u64, 1#u16, 0#u64, 0#u64⟩, 0#u64, .PacketArrival, 7#u64⟩
def serves : event.Event := ⟨⟨13000#u64, 2#u16, 0#u64, 0#u64⟩, 0#u64, .TxReady, 0#u64⟩
def crosses : event.Event := ⟨⟨13000#u64, 0#u16, 0#u64, 1#u64⟩, 2#u64, .RemoteArrival, 8#u64⟩
def lands : event.Event := ⟨⟨13000#u64, 0#u16, 3#u64, 6#u64⟩, 1#u64, .RemoteArrival, 10#u64⟩
def wakes : event.Event := ⟨⟨13000#u64, 1#u16, 1#u64, 0#u64⟩, 1#u64, .PacketArrival, 11#u64⟩

/-! ## The runs -/

theorem mixed (a b : ℕ) (ha : a ≤ UScalar.cMax .U64) (hb) : core.num.U64.wrapping_mul (UScalar.ofNat a ha) (UScalar.ofNat b hb) =
    UScalar.ofNat ((a * b) % 18446744073709551616) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) := by
  apply UScalar.eq_of_val_eq
  simp [core.num.U64.wrapping_mul_val_eq, show U64.size = 18446744073709551616 by scalar_tac]
theorem crossed (a b : ℕ) (ha : a ≤ UScalar.cMax .U64) (hb : b ≤ UScalar.cMax .U64) : (UScalar.ofNat a ha : U64) ^^^ (UScalar.ofNat b hb : U64) =
    (UScalar.ofNat (a ^^^ b) (Nat.le_of_lt_succ (Nat.xor_lt_two_pow (n := 64) (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb))) : U64) := by
  apply UScalar.eq_of_val_eq; simp

/-- What the choice table has for packet `p`. -/
def choice (x : scalar.TransitionState) (p : ℕ) : Option ℕ := (picked x.spray p).map (·.value.val)
/-- The packets in the queues of the switch at slot `i`. -/
def lines (x : scalar.TransitionState) (i : ℕ) : Option (List (List ℕ)) := (x.switch_states.val[i]?).map fun s => s.queues.val.map (·.queue.contents.map (·.val))

scoped notation "starting'" => scalar.host.TransitionState.host_packet_arrival true
scoped notation "service'" => scalar.host.TransitionState.host_tx_ready false true false
scoped notation "crossing'" => scalar.switch.TransitionState.switch_remote_arrival false true false
scoped notation "landing'" => scalar.host.TransitionState.host_remote_arrival false true false

macro "looks" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [picked, v, v₀, v₁, v₂, chosen, StoreProof.storeMap, StoreProof.lookup, DispatchProof.Completion.choiceOf, vec_val, $ls,*])

theorem cross_local : ∃ s c, crossing' v₂ n₂ crosses (vec []) = ok (.Ok (), s, c) ∧ told c = [(.TxReady, 13000, 8)] ∧ lines s 0 = some [[], [], [8]] := ⟨_, _, by runs [mixed, crossed], by simp [told, vlit], by simp [lines, vlit]⟩
theorem cross_serial : ∃ s c, crossing' v n₂ crosses (vec []) = ok (.Ok (), s, c) ∧ told c = [(.TxReady, 13000, 8)] ∧ lines s 0 = some [[], [], [8]] := ⟨_, _, by runs [mixed, crossed], by simp [told, vlit], by simp [lines, vlit]⟩
theorem serve_local : ∃ s c, service' v₀ n₀ serves (vec []) none = ok (.Ok (), s, c, none) ∧ told c = [(.TxComplete, 14000, 9), (.RemoteArrival, 14500, 9)] := ⟨_, _, by runs [mixed, crossed], by simp [told, vlit]⟩
theorem serve_serial : ∃ s c, service' v n₀ serves (vec []) none = ok (.Ok (), s, c, none) ∧ told c = [(.TxComplete, 14000, 9), (.RemoteArrival, 14500, 9)] ∧ ¬Tabled s :=
  ⟨_, _, by runs [mixed, crossed], by simp [told, vlit], by simp [Tabled, HostArm.states, vlit]⟩
theorem land_local : ∃ s c, landing' v₁ n₁ lands (vec []) = ok (.Ok (), s, c) ∧ told c = [] ∧ choice s 10 = none := ⟨_, _, by runs [mixed, crossed], by simp [told, vlit], by looks [choice, vlit]⟩
theorem land_serial : ∃ s c, landing' v n₁ lands (vec []) = ok (.Ok (), s, c) ∧ told c = [] ∧ choice s 10 = none := ⟨_, _, by runs [mixed, crossed], by simp [told, vlit], by looks [choice, vlit]⟩
theorem wake_local : ∃ s c, starting' v₁ n₁ wakes (vec []) = ok (.Ok (), s, c) ∧ told c = [(.PacketArrival, 21000, 19), (.TxReady, 13000, 11)] ∧ choice s 11 = some 0 := ⟨_, _, by runs [mixed, crossed], by simp [told, vlit], by looks [choice, vlit]⟩
theorem wake_serial : ∃ s c, starting' v n₁ wakes (vec []) = ok (.Ok (), s, c) ∧ told c = [(.PacketArrival, 21000, 19), (.TxReady, 13000, 11)] ∧ choice s 11 = some 0 := ⟨_, _, by runs [mixed, crossed], by simp [told, vlit], by looks [choice, vlit]⟩
theorem begin_local : ∃ s c, starting' v₀ n₀ begins (vec []) = ok (.Ok (), s, c) ∧ told c = [(.PacketArrival, 21000, 18)] ∧ choice s 7 = some 0 := ⟨_, _, by runs [mixed, crossed], by simp [told, vlit], by looks [choice, vlit]⟩
theorem begin_serial : ∃ s c, starting' v n₀ begins (vec []) = ok (.Ok (), s, c) ∧ told c = [(.PacketArrival, 21000, 18)] ∧ choice s 7 = some 0 := ⟨_, _, by runs [mixed, crossed], by simp [told, vlit], by looks [choice, vlit]⟩

/-! ## The premises -/

/-- The packets 7 to 11, and no others. -/
theorem five {P : ℕ → Prop} (seven : P 7) (eight : P 8) (nine : P 9) (ten : P 10) (eleven : P 11) (no : ∀ p, p ≠ 7 → p ≠ 8 → p ≠ 9 → p ≠ 10 → p ≠ 11 → P p) (p : ℕ) : P p := by
  by_cases h : p = 11
  · exact h ▸ eleven
  · revert h; revert p; exact each' (fun _ => seven) (fun _ => eight) (fun _ => nine) (fun _ => ten) fun p x y z w u => no p x y z w u

theorem here (mode node hosts sw b ps x y z s i) (p : ℕ) : packets { state mode node hosts sw b ps x y z with spray := s, image := i } p =
    (ps.find? fun e => decide (e.descriptor.id.val = p)).map StoreProof.entryOf := entries mode node hosts sw b ps x y z p

macro "nowhere" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (simp only [v, v₀, v₁, v₂, here]; simp [data, $ls,*]))

/-- Host 0 sends the flows 0 and 1, and host 1 sends flow 2. -/
theorem senders (f : event.FlowId) : (owns web n₀ f = true → f = 0#u64 ∨ f = 1#u64) ∧ (owns web n₁ f = true → f = 2#u64) ∧ owns web n₂ f = false := by
  have key : ∀ n, owns web n f = true → (UScalar.cast .Usize f : Usize).val = f.val := fun n own => of_decide_eq_true (owns_fits own)
  refine ⟨fun own => ?_, fun own => ?_, by simp [owns, LocalProof.hosts, n₂]⟩ <;>
  · have eq := key _ own
    unfold owns at own
    rw [eq] at own
    have : f.val = 0 ∨ f.val = 1 ∨ f.val = 2 ∨ ∃ k, f.val = k + 3 := by
      match f.val with
      | 0 | 1 | 2 => simp
      | k + 3 => simp
    rcases this with h | h | h | ⟨k, h⟩ <;> first
      | exact UScalar.eq_of_val_eq h
      | exact .inl (UScalar.eq_of_val_eq h)
      | exact .inr (UScalar.eq_of_val_eq h)
      | simp [h, web, flow, vec_val, LocalProof.hosts, n₀, n₁] at own

theorem small (i : ℕ) (low : Nat.ble i 4294967295 = true) : (UScalar.cast .Usize (UScalar.ofNat i (by have := Nat.le_of_ble_eq_true low; scalar_tac) : U64) : Usize).val = i := by
  have := Nat.le_of_ble_eq_true low
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.cast_val_eq, h] <;> omega

theorem owned : owns web n₀ 0#u64 = true ∧ owns web n₀ 1#u64 = true ∧ owns web n₁ 2#u64 = true := by
  have zero := small 0 rfl
  have one := small 1 rfl
  have two := small 2 rfl
  simp [owns, fits, zero, one, two, web, flow, vec_val, LocalProof.hosts, n₀, n₁]

/-- The state of the flows 0 and 1 in both tables of host 0, and of flow 2 in those of host 1. -/
theorem states : (flowed v₀.spray 0#u64 = flowed v.spray 0#u64 ∧ flowed v₀.spray 1#u64 = flowed v.spray 1#u64) ∧ flowed v₁.spray 2#u64 = flowed v.spray 2#u64 := by
  have at' : ∀ {s s' : scalar.SprayFlowStore} {f a}, sprayed s f = ok a → sprayed s' f = ok a → ∀ {ps ps' d d' m m'}, flowed (some ⟨s, ps, d, m⟩) f = flowed (some ⟨s', ps', d', m'⟩) f :=
    fun x y => by intros; simp only [flowed, Option.map_some, x, y]
  exact ⟨⟨at' (by runs [sprayed]) (by runs [sprayed]), at' (by runs [sprayed]) (by runs [sprayed])⟩, at' (by runs [sprayed]) (by runs [sprayed])⟩

macro "choices" : tactic => `(tactic| simp +decide [StoreProof.StoreInv, StoreProof.Distinct, DispatchProof.Completion.choiceOf, chosen, vec_val])
theorem chosen_store : ∀ r, v.spray = some r → StoreProof.StoreInv DispatchProof.Completion.choiceOf r.packets := by rintro _ ⟨⟩; choices
theorem lacks : ∀ p, packets v p = none → picked v.spray p = none :=
  five nofun nofun nofun nofun nofun fun p a b c d e _ => by looks [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e]

theorem sprays₀ : Sprays n₀ web v.spray v₀.spray (packets v) (packets v₀) v.observation_mode where
  both := rfl
  archive := by rintro p ⟨i, rfl, _, ⟨⟩, h⟩; exact h rfl |>.elim
  memory := by unfold OwnMemory; split <;> rfl
  store := chosen_store
  lstore := by rintro _ ⟨⟩; choices
  lack := lacks
  same := by intro p; left; revert p; exact five rfl rfl rfl rfl rfl (fun p a b c d e => by looks [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e])
  flows := fun f own => by rcases (senders f).1 own with rfl | rfl; exacts [states.1.1, states.1.2]
theorem sprays₁ : Sprays n₁ web v.spray v₁.spray (packets v) (packets v₁) v.observation_mode where
  both := rfl
  archive := by rintro p ⟨i, rfl, _, ⟨⟩, h⟩; exact h rfl |>.elim
  memory := by unfold OwnMemory; split <;> rfl
  store := chosen_store
  lstore := by rintro _ ⟨⟩; choices
  lack := lacks
  same := by intro p; left; revert p; exact five rfl rfl rfl rfl rfl (fun p a b c d e => by looks [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e])
  flows := fun f own => by obtain rfl := (senders f).2.1 own; exact states.2
theorem sprays₂ : Sprays n₂ web v.spray v₂.spray (packets v) (packets v₂) v.observation_mode where
  both := rfl
  archive := by rintro p ⟨i, rfl, _, ⟨⟩, h⟩; exact h rfl |>.elim
  memory := by unfold OwnMemory; split <;> rfl
  store := chosen_store
  lstore := by rintro _ ⟨⟩; choices
  lack := lacks
  same := by intro p; left; revert p; exact five rfl rfl rfl rfl rfl (fun p a b c d e => by looks [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e])
  flows := fun f own => by cases (senders f).2.2.symm.trans own

theorem store : StoreProof.StoreInv StoreProof.payloadOf v.packets := by stores [v, data]

theorem part₀ : Part n₀ v v₀ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := sprays₀
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats v₀.hosts 0 = some (u₀, listed 0#u64) from rfl).symm.trans h
    cases sole r; exact owned.1
  level := rfl
  scales := fun _ => rfl
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, v, v₀, state, n₀, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, v₀, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, v₀, state, slice_val'] at h
  orders := nofun
  store := store
  lstore := by stores [v₀, data]
  bare := uncut
  rests := nofun
  held := five (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) (gone (by decide)) (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun _ => ⟨rfl, rfl⟩)
    (gone (by decide)) (gone (by decide)) fun p a b c d e => by
      rw [show waiting v₀ = [9] from rfl]; nowhere [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e]; exact gone (by simpa using c)

theorem part₁ : Part n₁ v v₁ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := sprays₁
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ i h f p r => by
    cases (show seats v₁.hosts 0 = some (u₁, listed 2#u64) from rfl).symm.trans h
    cases sole r; exact owned.2.2
  level := rfl
  scales := fun _ => rfl
  role := by constructor <;> rfl
  hosts := fun a h => by simpa [seats, HostArm.states, HostArm.indices, home, v, v₁, state, n₁, vec_val] using h
  switches := fun a h => by simp [LocalProof.vec, v₁, state, vec_val] at h
  bytes := fun a h => by simp [LocalProof.slice, v₁, state, slice_val'] at h
  orders := nofun
  store := store
  lstore := by stores [v₁, data]
  bare := uncut
  rests := nofun
  held := five (gone (by decide)) (gone (by decide)) (gone (by decide)) (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide))
    (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (by decide)) fun p a b c d e => by
      rw [show waiting v₁ = [] from rfl]; nowhere [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e]; exact gone (by simp)

theorem calm (p : ℕ) : p ∉ waiting v₂ := by rw [show waiting v₂ = [] from rfl]; simp

theorem part₂ : Part n₂ v v₂ where
  whole := rfl
  mine := rfl
  net := rfl
  mode := rfl
  sprays := sprays₂
  selective := rfl
  segments := rfl
  sorted := .nil
  finds := fun _ _ h => by simp [seats, HostArm.states, v₂, state] at h
  level := rfl
  scales := nofun
  role := rfl
  hosts := fun a h => by simp [seats, HostArm.states, v₂, state] at h
  switches := fun a h => by simpa [LocalProof.vec, home, v, v₂, state, n₂, vec_val] using h
  bytes := fun a h => by simpa [LocalProof.slice, home, v, v₂, state, n₂, slice_val'] using h
  orders := fun _ _ => rfl
  store := store
  lstore := by stores [v₂, data]
  bare := uncut
  rests := nofun
  held := five (gone (calm _)) (both ⟨fun _ => ⟨_, rfl, id⟩, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩⟩ fun w => absurd w (calm _)) (gone (calm _)) (gone (calm _)) (gone (calm _)) fun p a b c d e => by
    have out := calm p
    revert out; generalize waiting v₂ = ps; intro out; nowhere [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e]; exact gone out

/-- Nobody transmits a packet. -/
theorem idle : ∀ p, (sent (packets v p) = 0 ∧ sent (packets v₀ p) = 0) ∧ sent (packets v₁ p) = 0 ∧ sent (packets v₂ p) = 0 :=
  five (by decide) (by decide) (by decide) (by decide) (by decide) fun p a b c d e => by nowhere [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Ne.symm e, sent]
theorem still {l p y} (none' : sent (packets l p) = 0) (h : packets l p = some y) : y.resident.transmitters = 0 := by simpa [h, sent] using none'

/-- No host uses selective repeat. -/
theorem usual : Chosen n₁ v := ⟨nofun, fun _ s h => by cases (show (HostArm.states v.hosts)[1]? = some _ from rfl).symm.trans h; rfl⟩

/-- Packet 9 waits at host 0, and it has its choice. -/
theorem ready₀ : Ready n₀ nothing (v, v₀) := by
  rintro p y - (h | ⟨-, h, -⟩)
  · cases h
  · obtain rfl : p = 9 := by simpa using (show p ∈ [9] from h)
    exact fun _ => nofun
/-- The flows 0 and 1 start at host 0. -/
theorem roots₀ : Roots v.image n₀ v₀.hosts := fun s _ seat f mem => by
  cases (show seats v₀.hosts 0 = some (u₀, listed 0#u64) from rfl).symm.trans seat
  obtain rfl : f = source' 0#u64 7#u64 (.Constant ⟨13000#u64, 8000#u64, 1000#u64, .Bytes 3000#u64⟩) 0#u64 0#u64 := by simpa [u₀, vec_val] using mem
  exact owned.1

/-- The table of the serial engine has the flows of the plan, and nothing in its caches. -/
theorem steered : DispatchProof.Completion.Steered v := fun p s is has => by
  obtain rfl : p = plan := (Option.some.inj is).symm
  obtain rfl := (Option.some.inj has).symm
  refine ⟨_, _, rfl, rfl, rfl, fun i f c m _ at' _ valid => ?_⟩
  obtain rfl : c = fresh := by simpa [vec_val] using List.mem_of_getElem? at'
  cases valid

/-- Packet 8 has its choice when it arrives at switch 2. -/
theorem ready₂ : Ready n₂ (arrival crosses.payload) (v, v₂) := fun p y h _ => by
  revert y; revert p
  exact five nofun (fun _ _ => fun _ => nofun) nofun nofun nofun fun p a b c d e _ y h => by replace h : packets v₂ p = some y := h; simp only [v₂, here] at h; simp [data, Ne.symm b] at h

/-- Both packets need a choice, so the premises say something. -/
theorem needed : HostArm.sprays web (data 9#u64 1#u64 none).descriptor = true ∧ HostArm.sprays web (data 8#u64 0#u64 none).descriptor = true := by
  have zero := small 0 rfl
  have one := small 1 rfl
  constructor <;> simp [HostArm.sprays, HostArm.needsChoice, DispatchProof.Completion.usesPaths, HostArm.forward_kind, show HostArm.kindOf .Data = .data from rfl, data, web, plan, path, zero, one, vec_val]

/-- The flows of the image are dense, and the packet is not one of go-back-N. -/
theorem hears : Hears n₁ v (data 10#u64 1#u64 none).descriptor where
  dense := fun i f h => by
    match i with
    | 0 | 1 | 2 => simp [v, web, flow, vec_val] at h; subst h; rfl
    | k + 3 => simp [v, web, flow, vec_val] at h
  bare := fun is => is.elim

/-! ## The cases

Each call returns in both engines with the same events, and leaves the states of its worker and of another one as parts of the serial state. -/

theorem apart {n m : image.NodeDescriptor} (h : n.id ≠ m.id) (h' : n.kind = m.kind → n.state_slot.val ≠ m.state_slot.val) : Apart n m := ⟨h, fun same => by simpa [home] using h' same⟩

/-- Packet 7 starts at host 0. -/
theorem begin_case : ∃ g' l' c, starting' v n₀ begins (vec []) = ok (.Ok (), g', c) ∧ starting' v₀ n₀ begins (vec []) = ok (.Ok (), l', c) ∧ told c ≠ [] ∧
    (choice v 7 = none ∧ choice g' 7 = some 0 ∧ choice l' 7 = some 0) ∧ Part n₀ g' l' ∧ Part n₂ g' v₂ := by
  obtain ⟨g', c, serial, told, after⟩ := begin_serial
  obtain ⟨l', c', local', _, after'⟩ := begin_local
  have fresh : ∀ y, packets v₀ begins.payload.val = some y → y.resident.transmitters = 0 := fun _ h => still (idle _).1.2 h
  have starts : true = true → ∀ y, packets v₀ begins.payload.val = some y → Starts n₀ v.image y.descriptor := fun _ y h => by
    cases (show packets v₀ 7 = some _ from rfl).symm.trans h; exact fun _ => owned.1
  obtain ⟨rfl, T⟩ := host_packet_arrival_same (S := true) part₀ rfl fresh starts serial local'
  exact ⟨g', l', c, serial, local', by rw [told]; simp, ⟨rfl, after, after'⟩, T.part,
    host_packet_arrival_elsewhere (S := true) part₂ part₀ rfl (apart (by decide) nofun) (fun p => by rw [(idle p).1.2, (idle p).2.2]; exact Nat.zero_le _) rfl (lone uncut) fresh starts serial local'⟩

/-- Packet 9 of host 0 goes to the link with its choice. -/
theorem serve_case : ∃ g' l' c, service' v n₀ serves (vec []) none = ok (.Ok (), g', c, none) ∧ service' v₀ n₀ serves (vec []) none = ok (.Ok (), l', c, none) ∧ told c ≠ [] ∧
    Part n₀ g' l' ∧ Part n₁ g' v₁ := by
  obtain ⟨g', c, serial, told, plain⟩ := serve_serial
  obtain ⟨l', c', local', _⟩ := serve_local
  obtain ⟨rfl, z, moved, T⟩ := host_tx_ready_same part₀ rfl (by decide) uncut roots₀ ready₀ (fun _ => steered) (fun _ => ⟨rfl, rfl⟩) serial local'
  cases (moved.handed T.whole).bare plain
  obtain ⟨z, moved, P⟩ := host_tx_ready_elsewhere part₁ part₀ (apart (by decide) fun _ => by decide) rfl (fun p => by rw [(idle p).1.2, (idle p).2.1]; exact Nat.zero_le _) (by decide) uncut roots₀ ready₀ (fun _ => steered) (fun _ => ⟨rfl, rfl⟩) serial local'
  cases (moved.handed P.whole).bare plain
  exact ⟨g', l', c, serial, local', by rw [told]; simp, T.part, P⟩

/-- Packet 8 arrives at switch 2, and its choice sends it to the third port. -/
theorem cross_case : ∃ g' l' c, crossing' v n₂ crosses (vec []) = ok (.Ok (), g', c) ∧ crossing' v₂ n₂ crosses (vec []) = ok (.Ok (), l', c) ∧ lines g' 0 = some [[], [], [8]] ∧
    Part n₂ g' l' ∧ Part n₀ g' v₀ := by
  obtain ⟨g', c, serial, _, queues⟩ := cross_serial
  obtain ⟨l', c', local', _⟩ := cross_local
  have fresh : ∀ y, packets v₂ crosses.payload.val = some y → y.resident.transmitters = 0 := fun _ h => still (idle _).2.2 h
  have plain : Plain v v₂ crosses.payload := fun y h pause => by cases (show packets v₂ 8 = some _ from rfl).symm.trans h; cases pause
  have sole : Sole v₂ := fun s h u mem => by
    cases (show LocalProof.vec v₂.switch_states 0 = some (hub 2#u64 2#u64 4#u64 5#u64) from rfl).symm.trans h
    simp only [hub, vec_val, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact trivial
  have small : ∀ y, packets v₂ crosses.payload.val = some y → Small v.image y.descriptor := fun y h _ is _ => by
    cases (show packets v₂ 8 = some _ from rfl).symm.trans h; cases is
  obtain ⟨rfl, T⟩ := switch_remote_arrival_same part₂ rfl rfl sole small fresh nofun ready₂ plain serial local'
  exact ⟨g', l', c, serial, local', queues, T.part,
    switch_remote_arrival_elsewhere part₀ part₂ rfl (apart (by decide) nofun) rfl sole small fresh nofun ready₂ plain (lone uncut) (fun p => by rw [(idle p).1.2, (idle p).2.2]; exact Nat.zero_le _) (fun _ h => by cases h) serial local'⟩

/-- Packet 10 arrives at host 1. -/
theorem land_case : ∃ g' l' c, landing' v n₁ lands (vec []) = ok (.Ok (), g', c) ∧ landing' v₁ n₁ lands (vec []) = ok (.Ok (), l', c) ∧
    (choice v 10 = some 1 ∧ choice g' 10 = none ∧ choice l' 10 = none) ∧ Part n₁ g' l' ∧ Part n₀ g' v₀ := by
  obtain ⟨g', c, serial, _, after⟩ := land_serial
  obtain ⟨l', c', local', _, after'⟩ := land_local
  have fresh : ∀ y, packets v₁ lands.payload.val = some y → y.resident.transmitters = 0 := fun _ h => still (idle _).2.1 h
  have plain : Plain v v₁ lands.payload := fun y h pause => by cases (show packets v₁ 10 = some _ from rfl).symm.trans h; cases pause
  have hears' : true = true → ∀ y, packets v₁ lands.payload.val = some y → Hears n₁ v y.descriptor := fun _ y h => by
    cases (show packets v₁ 10 = some _ from rfl).symm.trans h; exact hears
  obtain ⟨rfl, T⟩ := remote_arrival_same part₁ rfl rfl usual fresh (by decide) plain hears' serial local'
  exact ⟨g', l', c, serial, local', ⟨rfl, after, after'⟩, T.part,
    remote_arrival_elsewhere part₀ part₁ rfl rfl usual (lone uncut) (apart (by decide) fun _ => by decide) (fun p => by rw [(idle p).1.2, (idle p).2.1]; exact Nat.zero_le _) (fun _ h => by cases h) fresh (by decide) plain hears' serial local'⟩

/-- Packet 11 starts at host 1. It gets a path choice, schedules the next packet and wakes the idle link. -/
theorem wake_case : ∃ g' l' c, starting' v n₁ wakes (vec []) = ok (.Ok (), g', c) ∧ starting' v₁ n₁ wakes (vec []) = ok (.Ok (), l', c) ∧
    told c = [(.PacketArrival, 21000, 19), (.TxReady, 13000, 11)] ∧
    (choice v 11 = none ∧ choice g' 11 = some 0 ∧ choice l' 11 = some 0) ∧ Part n₁ g' l' ∧ Part n₀ g' v₀ := by
  obtain ⟨g', c, serial, told, after⟩ := wake_serial
  obtain ⟨l', c', local', _, after'⟩ := wake_local
  have fresh : ∀ y, packets v₁ wakes.payload.val = some y → y.resident.transmitters = 0 := fun _ h => still (idle _).2.1 h
  have starts : true = true → ∀ y, packets v₁ wakes.payload.val = some y → Starts n₁ v.image y.descriptor := fun _ y h => by
    cases (show packets v₁ 11 = some _ from rfl).symm.trans h; exact fun _ => owned.2.2
  obtain ⟨rfl, T⟩ := host_packet_arrival_same (S := true) part₁ rfl fresh starts serial local'
  exact ⟨g', l', c, serial, local', told, ⟨rfl, after, after'⟩, T.part,
    host_packet_arrival_elsewhere (S := true) part₀ part₁ rfl (apart (by decide) fun _ => by decide)
      (fun p => by rw [(idle p).1.2, (idle p).2.1]; exact Nat.zero_le _) rfl (lone uncut) fresh starts serial local'⟩

end LocalCase.Spray
