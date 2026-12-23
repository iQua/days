import Proof.Hpcc.Spec
import Proof.Hpcc.Arith
import Proof.Hpcc.Int
import Proof.Hpcc.Control
import Proof.Hpcc.Admit

/-!
Real-run witness for INT-based HPCC (`configs/roce/hpcc_int.toml`).

Captures six distinct ACK transitions and in-flight switch `live_int` cuts from
the actual Scalar execution of `configs/roce/hpcc_int.toml` — covering initial
seeding, full-RTT stage advance, fast-path multiplicative cut, full-RTT
multiplicative cut with `inc_stage` reset, heavy bottleneck-1 congestion, and
bottleneck-2 late-regime additive increase — and connects every step directly
to the proved extracted Rust functions (`valid_config`, `initial_control_state`,
`reconstruct_samples`, `valid_control_state`, `on_ack`, `live_int_is_sorted`)
and the Lean specification (`HpccSpec`).
-/

namespace HpccProof.Witness

open Aeneas Aeneas.Std Result RustTime
open HpccProof

structure ConfigRow where
  base_rtt_ns : Nat
  target_ppm : Nat
  ai_bytes : Nat
  max_stage : Nat
  min_rate_bps : Nat
  max_rate_bps : Nat
  int_bytes_per_hop : Nat
deriving DecidableEq, Repr

structure StateRow where
  window_bytes : Nat
  reference_window_bytes : Nat
  current_rate_bps : Nat
  last_update_seq : Nat
  smoothed_u_q32 : Nat
  inc_stage : Nat
  next_psn : Nat
  snd_una : Nat
  history : List (List Nat)
deriving DecidableEq, Repr

structure StepRow where
  time_ns : Nat
  ack_seq : Nat
  snd_nxt : Nat
  hops : List (List Nat)
  before : StateRow
  after : StateRow
  switch_live_int : List (List Nat)
deriving DecidableEq, Repr

structure Capture where
  config : ConfigRow
  switch_links : List (List Nat)
  steps : List StepRow
deriving DecidableEq, Repr

/-! ### Safe conversions to `HpccSpec` and extracted Rust types -/

def safeU64 (n : Nat) : U64 :=
  if h : n < 2 ^ 64 then U64.ofNatCore n h else 0#u64

def safeU32 (n : Nat) : U32 :=
  if h : n < 2 ^ 32 then U32.ofNatCore n h else 0#u32

def safeUsize (n : Nat) : Usize :=
  if h : n < 2 ^ System.Platform.numBits then Usize.ofNatCore n h else 0#usize

def safeSlice {α : Type} (xs : List α) : Slice α :=
  if h : xs.length ≤ Usize.max then Slice.from xs h else Slice.new α

def safeVec {α : Type} (xs : List α) : alloc.vec.Vec α :=
  { slice := safeSlice xs }

theorem safeU64_val {n : Nat} (h : n < 2 ^ 64) : (safeU64 n).val = n := by
  unfold safeU64
  split
  · simp [U64.ofNatCore, UScalar.ofNatCore_val_eq]
  · contradiction

theorem safeU32_val {n : Nat} (h : n < 2 ^ 32) : (safeU32 n).val = n := by
  unfold safeU32
  split
  · simp [U32.ofNatCore, UScalar.ofNatCore_val_eq]
  · contradiction

theorem safeSlice_val {α : Type} {xs : List α} (h : xs.length ≤ Usize.max) :
    (safeSlice xs).val = xs := by
  unfold safeSlice
  split
  · exact Slice.from_val xs h
  · contradiction

theorem safeVec_val {α : Type} {xs : List α} (h : xs.length ≤ Usize.max) :
    (safeVec xs).val = xs := by
  simp [safeVec, alloc.vec.Vec.val, safeSlice_val h]

def specConfig (c : ConfigRow) : HpccSpec.Config where
  baseRttNs := c.base_rtt_ns
  targetPpm := c.target_ppm
  aiBytes := c.ai_bytes
  maxStage := c.max_stage
  minRateBps := c.min_rate_bps
  maxRateBps := c.max_rate_bps
  intBytesPerHop := c.int_bytes_per_hop

def specHop : List Nat → HpccSpec.IntHop
  | [q, t, tx] => ⟨q, t, tx⟩
  | _ => ⟨0, 0, 0⟩

def specHistEntry : List Nat → HpccSpec.HistoryEntry
  | [lid, q, t, tx] => ⟨lid, ⟨q, t, tx⟩⟩
  | _ => ⟨0, ⟨0, 0, 0⟩⟩

def specState (s : StateRow) : HpccSpec.State where
  windowBytes := s.window_bytes
  referenceWindowBytes := s.reference_window_bytes
  currentRateBps := s.current_rate_bps
  lastUpdateSeq := s.last_update_seq
  smoothedUQ32 := s.smoothed_u_q32
  incStage := s.inc_stage
  history := s.history.map specHistEntry

def specLink : List Nat → Nat × Nat
  | [lid, rate] => (lid, rate)
  | _ => (0, 0)

def rustConfig (c : ConfigRow) : hpcc.HpccConfig where
  base_rtt_ns := safeU64 c.base_rtt_ns
  target_ppm := safeU32 c.target_ppm
  ai_bytes := safeU64 c.ai_bytes
  max_stage := safeU32 c.max_stage
  min_rate_bps := safeU64 c.min_rate_bps
  max_rate_bps := safeU64 c.max_rate_bps
  int_bytes_per_hop := safeU64 c.int_bytes_per_hop

def rustHop : List Nat → hpcc.HpccIntHop
  | [q, t, tx] => ⟨safeU64 q, safeU64 t, safeU64 tx⟩
  | _ => ⟨0#u64, 0#u64, 0#u64⟩

def rustHistEntry : List Nat → hpcc.HpccHistoryEntry
  | [lid, q, t, tx] => ⟨safeU64 lid, ⟨safeU64 q, safeU64 t, safeU64 tx⟩⟩
  | _ => ⟨0#u64, ⟨0#u64, 0#u64, 0#u64⟩⟩

def rustState (s : StateRow) : hpcc.HpccControlState where
  window_bytes := safeU64 s.window_bytes
  reference_window_bytes := safeU64 s.reference_window_bytes
  current_rate_bps := safeU64 s.current_rate_bps
  last_update_seq := safeU64 s.last_update_seq
  smoothed_u_q32 := safeU64 s.smoothed_u_q32
  inc_stage := safeU32 s.inc_stage

def rustLink : List Nat → event.LinkId × U64
  | [lid, rate] => (safeU64 lid, safeU64 rate)
  | _ => (0#u64, 0#u64)

def rustLiveIntEntry (pid : Nat) : hpcc.HpccPacketInt where
  payload := safeU64 pid
  hops := alloc.vec.Vec.new hpcc.HpccIntHop

def rustLinksSlice (ls : List (List Nat)) : Slice (event.LinkId × U64) :=
  safeSlice (ls.map rustLink)

def rustHopsSlice (hs : List (List Nat)) : Slice hpcc.HpccIntHop :=
  safeSlice (hs.map rustHop)

def rustHistorySlice (hs : List (List Nat)) : Slice hpcc.HpccHistoryEntry :=
  safeSlice (hs.map rustHistEntry)

def rustHistoryVec (hs : List (List Nat)) : alloc.vec.Vec hpcc.HpccHistoryEntry :=
  safeVec (hs.map rustHistEntry)

def rustLiveIntSlice (pids : List Nat) : Slice hpcc.HpccPacketInt :=
  safeSlice (pids.map rustLiveIntEntry)

/-! ### Captured Scalar execution of `configs/roce/hpcc_int.toml` -/

def captured : Capture := {
  config := {
    base_rtt_ns := 10000
    target_ppm := 950000
    ai_bytes := 500
    max_stage := 5
    min_rate_bps := 100000000
    max_rate_bps := 10000000000
    int_bytes_per_hop := 8
  }
  switch_links := [[6, 10000000000], [15, 10000000000], [16, 10000000000], [7, 10000000000]]
  steps := [
    { time_ns := 14515
      ack_seq := 1000
      snd_nxt := 13000
      hops := [[0, 1826, 0], [0, 3652, 0], [0, 5478, 0], [0, 7304, 0]]
      before := {
        window_bytes := 12500
        reference_window_bytes := 12500
        current_rate_bps := 10000000000
        last_update_seq := 0
        smoothed_u_q32 := 0
        inc_stage := 0
        next_psn := 13000
        snd_una := 0
        history := []
      }
      after := {
        window_bytes := 12500
        reference_window_bytes := 12500
        current_rate_bps := 10000000000
        last_update_seq := 13000
        smoothed_u_q32 := 0
        inc_stage := 0
        next_psn := 14000
        snd_una := 1000
        history := [[6, 0, 1826, 0], [15, 0, 3652, 0], [16, 0, 5478, 0], [7, 0, 7304, 0]]
      }
      switch_live_int := [[45], [], [220, 242], [133], [67], [], [264, 286], [89, 111]]
    },
    { time_ns := 30053
      ack_seq := 14000
      snd_nxt := 26000
      hops := [[0, 16341, 13416], [2032, 19190, 19416], [0, 21016, 13416], [0, 22842, 13416]]
      before := {
        window_bytes := 12500
        reference_window_bytes := 12500
        current_rate_bps := 10000000000
        last_update_seq := 13000
        smoothed_u_q32 := 2767239461
        inc_stage := 0
        next_psn := 26000
        snd_una := 13000
        history := [[6, 0, 11738, 12384], [15, 0, 13564, 12384], [16, 0, 15390, 12384], [7, 0, 17216, 12384]]
      }
      after := {
        window_bytes := 12500
        reference_window_bytes := 12500
        current_rate_bps := 10000000000
        last_update_seq := 26000
        smoothed_u_q32 := 3626567342
        inc_stage := 1
        next_psn := 27000
        snd_una := 14000
        history := [[6, 0, 16341, 13416], [15, 2032, 19190, 19416], [16, 0, 21016, 13416], [7, 0, 22842, 13416]]
      }
      switch_live_int := [[], [], [418, 440], [], [331], [484, 506, 528, 550, 572], [462], [353]]
    },
    { time_ns := 34131
      ack_seq := 17000
      snd_nxt := 29000
      hops := [[0, 18819, 16512], [6096, 23268, 24512], [0, 25094, 16512], [0, 26920, 16512]]
      before := {
        window_bytes := 12500
        reference_window_bytes := 12500
        current_rate_bps := 10000000000
        last_update_seq := 26000
        smoothed_u_q32 := 3998854100
        inc_stage := 1
        next_psn := 29000
        snd_una := 16000
        history := [[6, 0, 17993, 15480], [15, 4064, 21642, 22480], [16, 0, 23468, 15480], [7, 0, 25294, 15480]]
      }
      after := {
        window_bytes := 12433
        reference_window_bytes := 12500
        current_rate_bps := 9946400000
        last_update_seq := 26000
        smoothed_u_q32 := 4273881657
        inc_stage := 1
        next_psn := 30000
        snd_una := 17000
        history := [[6, 0, 18819, 16512], [15, 6096, 23268, 24512], [16, 0, 25094, 16512], [7, 0, 26920, 16512]]
      }
      switch_live_int := [[375], [], [484], [419], [], [528, 550, 572, 594, 616], [506], [397]]
    },
    { time_ns := 54391
      ack_seq := 27000
      snd_nxt := 34000
      hops := [[0, 31879, 26832], [14096, 43528, 49832], [0, 45354, 26832], [0, 47180, 26832]]
      before := {
        window_bytes := 7333
        reference_window_bytes := 12500
        current_rate_bps := 5866400000
        last_update_seq := 26000
        smoothed_u_q32 := 7463772098
        inc_stage := 1
        next_psn := 34000
        snd_una := 26000
        history := [[6, 0, 26253, 25800], [15, 15128, 37902, 42800], [16, 0, 39728, 25800], [7, 0, 41554, 25800]]
      }
      after := {
        window_bytes := 6567
        reference_window_bytes := 6567
        current_rate_bps := 5253600000
        last_update_seq := 34000
        smoothed_u_q32 := 8405698707
        inc_stage := 0
        next_psn := 34000
        snd_una := 27000
        history := [[6, 0, 31879, 26832], [15, 14096, 43528, 49832], [16, 0, 45354, 26832], [7, 0, 47180, 26832]]
      }
      switch_live_int := [[595], [], [], [], [], [682, 704, 726, 748], [], [617]]
    },
    { time_ns := 93799
      ack_seq := 35000
      snd_nxt := 38000
      hops := [[0, 69121, 35088], [17096, 82936, 99088], [0, 84762, 35088], [0, 86588, 35088]]
      before := {
        window_bytes := 3332
        reference_window_bytes := 6567
        current_rate_bps := 2665600000
        last_update_seq := 34000
        smoothed_u_q32 := 9461086692
        inc_stage := 0
        next_psn := 38000
        snd_una := 34000
        history := [[6, 0, 50591, 34056], [15, 15000, 66110, 78056], [16, 0, 67936, 34056], [7, 0, 69762, 34056]]
      }
      after := {
        window_bytes := 3335
        reference_window_bytes := 3335
        current_rate_bps := 2668000000
        last_update_seq := 38000
        smoothed_u_q32 := 9448825947
        inc_stage := 0
        next_psn := 39000
        snd_una := 35000
        history := [[6, 0, 69121, 35088], [15, 17096, 82936, 99088], [16, 0, 84762, 35088], [7, 0, 86588, 35088]]
      }
      switch_live_int := [[], [], [814], [], [], [836], [], [771]]
    },
    { time_ns := 225689
      ack_seq := 51000
      snd_nxt := 53000
      hops := [[0, 212089, 51600], [0, 213915, 218600], [1000, 216652, 65600], [0, 218478, 65600]]
      before := {
        window_bytes := 2703
        reference_window_bytes := 2703
        current_rate_bps := 2162400000
        last_update_seq := 52000
        smoothed_u_q32 := 3123749596
        inc_stage := 2
        next_psn := 53000
        snd_una := 50000
        history := [[6, 0, 207419, 50568], [15, 0, 209245, 217568], [16, 1000, 211826, 59568], [7, 0, 213652, 59568]]
      }
      after := {
        window_bytes := 3203
        reference_window_bytes := 2703
        current_rate_bps := 2562400000
        last_update_seq := 52000
        smoothed_u_q32 := 3854627556
        inc_stage := 2
        next_psn := 54000
        snd_una := 51000
        history := [[6, 0, 212089, 51600], [15, 0, 213915, 218600], [16, 1000, 216652, 65600], [7, 0, 218478, 65600]]
      }
      switch_live_int := [[], [], [], [], [], [], [1166], []]
    }
  ]
}

/-! ### Statement of `Realized` connecting captured trace to proved Rust code -/

structure StepRealized (cfg : ConfigRow) (links : List (List Nat)) (step : StepRow) : Prop where
  beforeValid :
    hpcc.valid_control_state (rustConfig cfg) (safeUsize links.length)
      (rustState step.before) (rustHistorySlice step.before.history) = ok true
  samplesAndAck :
    ∃ samples st' hist',
      hpcc.reconstruct_samples (rustLinksSlice links) (rustHopsSlice step.hops) =
        ok (some samples) ∧
      hpcc.on_ack (rustConfig cfg) (rustState step.before) (rustHistoryVec step.before.history)
        (safeU64 step.ack_seq) (safeU64 step.snd_nxt) (alloc.vec.Vec.deref samples) =
        ok (some st', hist') ∧
      stateOf st' hist'.val = specState step.after
  afterValid :
    HpccSpec.validState (specConfig cfg) links.length (specState step.after) = true
  switchLiveIntSorted :
    ∀ q ∈ step.switch_live_int,
      validate.hpcc.live_int_is_sorted (rustLiveIntSlice q) = ok true

structure Realized (c : Capture) : Prop where
  run : c = captured
  configValid : hpcc.valid_config (rustConfig c.config) = ok true
  initialMatches :
    ∃ st, hpcc.initial_control_state (rustConfig c.config) = ok st ∧
      stateOf st [] = HpccSpec.initialState (specConfig c.config)
  stepsRealized :
    ∀ step ∈ c.steps, StepRealized c.config c.switch_links step
  equalMaximaFirstHop :
    let links : List (List Nat) := [[6, 10000000000], [15, 10000000000]]
    let hist : List (List Nat) := [[6, 0, 1000, 0], [15, 0, 1000, 0]]
    -- Hop 0 has (dtx=1000, dt=1000) and hop 1 has (dtx=2000, dt=2000): identical u_i,
    -- distinct dt_i (1000 vs 2000). First hop wins, so EWMA uses tau = 1000 rather than 2000.
    let hops : List (List Nat) := [[0, 2000, 1000], [0, 3000, 2000]]
    let before : StateRow := {
      window_bytes := 12500, reference_window_bytes := 12500, current_rate_bps := 10000000000,
      last_update_seq := 1000, smoothed_u_q32 := 0, inc_stage := 0,
      next_psn := 2000, snd_una := 1000, history := hist
    }
    ∃ samples st' hist',
      hpcc.reconstruct_samples (rustLinksSlice links) (rustHopsSlice hops) = ok (some samples) ∧
      hpcc.on_ack (rustConfig c.config) (rustState before) (rustHistoryVec hist)
        (safeU64 2000) (safeU64 3000) (alloc.vec.Vec.deref samples) = ok (some st', hist') ∧
      st'.smoothed_u_q32.val = 343597383
  staleSampleNoOp :
    let links : List (List Nat) := [[6, 10000000000], [15, 10000000000]]
    let hist : List (List Nat) := [[6, 0, 5000, 10000], [15, 0, 6000, 10000]]
    -- Hop 0 regresses in timestamp (ts_ns 4000 < 5000): stale vector leaves state and history unchanged.
    let hops : List (List Nat) := [[0, 4000, 10000], [0, 7000, 12000]]
    let before : StateRow := {
      window_bytes := 10000, reference_window_bytes := 10000, current_rate_bps := 8000000000,
      last_update_seq := 5000, smoothed_u_q32 := 123456789, inc_stage := 1,
      next_psn := 8000, snd_una := 5000, history := hist
    }
    ∃ samples st' hist',
      hpcc.reconstruct_samples (rustLinksSlice links) (rustHopsSlice hops) = ok (some samples) ∧
      hpcc.on_ack (rustConfig c.config) (rustState before) (rustHistoryVec hist)
        (safeU64 6000) (safeU64 8000) (alloc.vec.Vec.deref samples) = ok (some st', hist') ∧
      stateOf st' hist'.val = specState before

/-! ### Helper lemma: discharging each concrete step via refinement theorems -/

private theorem check_queue_sorted (q : List Nat)
    (hlen : q.length ≤ Usize.max)
    (hfit : ∀ x ∈ q, x < 2 ^ 64)
    (hsorted : StrictlySortedBy id q) :
    validate.hpcc.live_int_is_sorted (rustLiveIntSlice q) = ok true := by
  obtain ⟨b, hb, hiff⟩ := live_int_is_sorted_iff (rustLiveIntSlice q)
  have hlen_map : (q.map rustLiveIntEntry).length ≤ Usize.max := by simpa using hlen
  have hval : (rustLiveIntSlice q).val = q.map rustLiveIntEntry := by
    exact safeSlice_val hlen_map
  have hs : StrictlySortedBy (fun x : hpcc.HpccPacketInt => x.payload.val)
      (rustLiveIntSlice q).val := by
    rw [hval]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, rustLiveIntEntry]
    rw [safeU64_val (hfit _ (List.getElem_mem hi)),
        safeU64_val (hfit _ (List.getElem_mem hj))]
    exact hsorted i j hi hj hij
  have hbt : b = true := hiff.mpr hs
  rw [hbt] at hb
  exact hb

private def strictlySortedBool : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlySortedBool (b :: rest)

private theorem strictlySortedBool_sound :
    ∀ (xs : List Nat), strictlySortedBool xs = true → StrictlySortedBy id xs
  | [], _ => fun _ _ hi _ _ => by cases hi
  | [_], _ => fun i j hi hj hij => by simp at hi hj; omega
  | a :: b :: rest, h => by
    simp only [strictlySortedBool, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictlySortedBool_sound (b :: rest) h.2
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => exact h.1
        | succ j'' =>
          have hlt := ih 0 (j'' + 1) (by simp) (by simp at hj; simp; omega) (by omega)
          exact Nat.lt_trans h.1 hlt
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih i' j' (by simp at hi; simp; omega) (by simp at hj; simp; omega) (by omega)

private theorem usize_max_ge_100 : 100 ≤ Usize.max := by
  have hb := Usize.bounds_eq
  rw [U32.max_eq, U64.max_eq] at hb
  omega

private theorem check_queue_sorted_dec (q : List Nat)
    (hlen : q.length ≤ 100)
    (hfit : q.all (fun x => decide (x < 2 ^ 64)) = true)
    (hsorted : strictlySortedBool q = true) :
    validate.hpcc.live_int_is_sorted (rustLiveIntSlice q) = ok true := by
  have husize := usize_max_ge_100
  apply check_queue_sorted q (by omega)
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hfit x hx)
  · exact strictlySortedBool_sound q hsorted

private theorem cfg_eq : cfgOf (rustConfig captured.config) = specConfig captured.config := by
  have h1 : (safeU64 10000).val = 10000 := safeU64_val (by decide)
  have h2 : (safeU32 950000).val = 950000 := safeU32_val (by decide)
  have h3 : (safeU64 500).val = 500 := safeU64_val (by decide)
  have h4 : (safeU32 5).val = 5 := safeU32_val (by decide)
  have h5 : (safeU64 100000000).val = 100000000 := safeU64_val (by decide)
  have h6 : (safeU64 10000000000).val = 10000000000 := safeU64_val (by decide)
  have h7 : (safeU64 8).val = 8 := safeU64_val (by decide)
  simp only [cfgOf, rustConfig, specConfig, captured, h1, h2, h3, h4, h5, h6, h7]

private theorem cfg_valid_spec : HpccSpec.validConfig (specConfig captured.config) = true := by
  decide

private theorem links_len_le_usize : 4 ≤ Usize.max := by
  have := usize_max_ge_100; omega

private theorem safeUsize4_val : (safeUsize 4).val = 4 := by
  have hnum : 32 ≤ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> omega
  have h4 : 4 < 2 ^ System.Platform.numBits := by
    have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hnum
    omega
  unfold safeUsize
  split
  · simp [Usize.ofNatCore, UScalar.ofNatCore_val_eq]
  · contradiction

private theorem links_map_eq :
    ((rustLinksSlice captured.switch_links).val.map fun p => (p.1.val, p.2.val)) =
      captured.switch_links.map specLink := by
  have hlen : (captured.switch_links.map rustLink).length ≤ Usize.max := by
    simp [captured]; exact links_len_le_usize
  rw [rustLinksSlice, safeSlice_val hlen]
  simp [captured, rustLink, specLink,
    safeU64_val (n := 6) (by decide),
    safeU64_val (n := 15) (by decide),
    safeU64_val (n := 16) (by decide),
    safeU64_val (n := 7) (by decide),
    safeU64_val (n := 10000000000) (by decide)]

private theorem prove_step (step : StepRow)
    (hhops_len : step.hops.length = 4)
    (_hhist_len : step.before.history.length ≤ 4)
    (hstate_eq : stateOf (rustState step.before) (rustHistorySlice step.before.history).val =
      specState step.before)
    (hhops_eq : (rustHopsSlice step.hops).val.map hopOf = step.hops.map specHop)
    (hack_val : (safeU64 step.ack_seq).val = step.ack_seq)
    (hsnd_val : (safeU64 step.snd_nxt).val = step.snd_nxt)
    (hsnd_fit : step.snd_nxt ≤ HpccSpec.maxU64)
    (hbefore_valid : HpccSpec.validState (specConfig captured.config) 4 (specState step.before) = true)
    (hspec_step :
      (HpccSpec.reconstructSamples (captured.switch_links.map specLink) (step.hops.map specHop)).bind
        (fun samples =>
          HpccSpec.onAck (specConfig captured.config) (specState step.before)
            step.ack_seq step.snd_nxt samples) =
      some (specState step.after))
    (hqueues : ∀ q ∈ step.switch_live_int, validate.hpcc.live_int_is_sorted (rustLiveIntSlice q) = ok true) :
    StepRealized captured.config captured.switch_links step := by
  have hcfg_v : HpccSpec.validConfig (cfgOf (rustConfig captured.config)) = true := by
    rw [cfg_eq]; exact cfg_valid_spec
  have hlinks_len : captured.switch_links.length = 4 := rfl
  have hbefore_rust :
      hpcc.valid_control_state (rustConfig captured.config) (safeUsize captured.switch_links.length)
        (rustState step.before) (rustHistorySlice step.before.history) = ok true := by
    rw [valid_control_state_refines _ _ _ _ hcfg_v, hlinks_len, safeUsize4_val, cfg_eq, hstate_eq,
        hbefore_valid]
  obtain ⟨osamp, hrec, hrec_map⟩ :=
    reconstruct_samples_refines (rustLinksSlice captured.switch_links) (rustHopsSlice step.hops)
  rw [links_map_eq, hhops_eq] at hrec_map
  cases hrec_spec : HpccSpec.reconstructSamples (captured.switch_links.map specLink) (step.hops.map specHop) with
  | none =>
    rw [hrec_spec] at hspec_step; cases hspec_step
  | some spec_samples =>
    rw [hrec_spec] at hrec_map hspec_step
    cases osamp with
    | none => cases hrec_map
    | some samples =>
      simp only [Option.map_some, Option.some.injEq] at hrec_map
      have hvec_val : (rustHistoryVec step.before.history).val =
          (rustHistorySlice step.before.history).val := rfl
      obtain ⟨ost, hist', honack, honack_map⟩ :=
        on_ack_refines (rustConfig captured.config) (rustState step.before)
          (rustHistoryVec step.before.history) (safeU64 step.ack_seq) (safeU64 step.snd_nxt)
          (alloc.vec.Vec.deref samples) hcfg_v
      have hderef : (alloc.vec.Vec.deref samples).val = samples.val := by
        simp [alloc.vec.Vec.deref]
      rw [cfg_eq, hvec_val, hstate_eq, hack_val, hsnd_val, hderef, hrec_map] at honack_map
      simp only [Option.bind_some] at hspec_step
      rw [hspec_step] at honack_map
      cases ost with
      | none => cases honack_map
      | some st' =>
        simp only [Option.map_some, Option.some.injEq] at honack_map
        have hlen_samp : spec_samples.length = 4 := by
          simp only [HpccSpec.reconstructSamples, captured, specLink, List.map_cons, List.map_nil,
            List.length_cons, List.length_nil, List.length_map, hhops_len, ne_eq,
            not_true_eq_false, ↓reduceIte] at hrec_spec
          by_cases hall :
              (([(6, 10000000000), (15, 10000000000), (16, 10000000000), (7, 10000000000)].zip
                (step.hops.map specHop)).all
                fun p => decide (0 < p.1.2 ∧ p.1.2 ≤ HpccSpec.maxU64)) = true
          · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)] at hrec_spec
            cases hrec_spec
            simp [hhops_len]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)] at hrec_spec
            cases hrec_spec
        have hafter_valid :
            HpccSpec.validState (specConfig captured.config) captured.switch_links.length
              (specState step.after) = true := by
          rw [hlinks_len]
          exact onAck_preserves_valid cfg_valid_spec hbefore_valid hlen_samp hsnd_fit hspec_step
        exact ⟨hbefore_rust, ⟨samples, st', hist', hrec, honack, honack_map⟩, hafter_valid, hqueues⟩

/-! ### Per-step concrete proofs (pure kernel checking) -/

private theorem state_eq_helper (s : StateRow)
    (h1 : s.window_bytes < 2 ^ 64) (h2 : s.reference_window_bytes < 2 ^ 64)
    (h3 : s.current_rate_bps < 2 ^ 64) (h4 : s.last_update_seq < 2 ^ 64)
    (h5 : s.smoothed_u_q32 < 2 ^ 64) (h6 : s.inc_stage < 2 ^ 32)
    (hh : (rustHistorySlice s.history).val.map histEntryOf = s.history.map specHistEntry) :
    stateOf (rustState s) (rustHistorySlice s.history).val = specState s := by
  simp only [stateOf, rustState, specState,
    safeU64_val h1, safeU64_val h2, safeU64_val h3, safeU64_val h4, safeU64_val h5,
    safeU32_val h6, hh]

private theorem hist_entry_eq (a b c d : Nat)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (hd : d < 2 ^ 64) :
    histEntryOf (rustHistEntry [a, b, c, d]) = specHistEntry [a, b, c, d] := by
  simp [histEntryOf, hopOf, rustHistEntry, specHistEntry,
    safeU64_val ha, safeU64_val hb, safeU64_val hc, safeU64_val hd]

private theorem hop_entry_eq (a b c : Nat)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) :
    hopOf (rustHop [a, b, c]) = specHop [a, b, c] := by
  simp [hopOf, rustHop, specHop, safeU64_val ha, safeU64_val hb, safeU64_val hc]

private theorem hist4_eq (h0 h1 h2 h3 : List Nat)
    (e0 : histEntryOf (rustHistEntry h0) = specHistEntry h0)
    (e1 : histEntryOf (rustHistEntry h1) = specHistEntry h1)
    (e2 : histEntryOf (rustHistEntry h2) = specHistEntry h2)
    (e3 : histEntryOf (rustHistEntry h3) = specHistEntry h3) :
    (rustHistorySlice [h0, h1, h2, h3]).val.map histEntryOf =
      [h0, h1, h2, h3].map specHistEntry := by
  rw [rustHistorySlice, safeSlice_val (by simp; exact links_len_le_usize)]
  simp [e0, e1, e2, e3]

private theorem hops4_eq (h0 h1 h2 h3 : List Nat)
    (e0 : hopOf (rustHop h0) = specHop h0)
    (e1 : hopOf (rustHop h1) = specHop h1)
    (e2 : hopOf (rustHop h2) = specHop h2)
    (e3 : hopOf (rustHop h3) = specHop h3) :
    (rustHopsSlice [h0, h1, h2, h3]).val.map hopOf =
      [h0, h1, h2, h3].map specHop := by
  rw [rustHopsSlice, safeSlice_val (by simp; exact links_len_le_usize)]
  simp [e0, e1, e2, e3]

private theorem step0_realized :
    StepRealized captured.config captured.switch_links (captured.steps[0]'(by decide)) := by
  refine prove_step _ rfl (by decide) ?_ ?_ (safeU64_val (by decide)) (safeU64_val (by decide))
    (by decide) (by decide) (by decide) ?_
  · apply state_eq_helper _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [rustHistorySlice, safeSlice_val (by simp [captured])]; rfl
  · exact hops4_eq _ _ _ _
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
  · intro q hq
    simp only [captured, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact check_queue_sorted_dec _ (by decide) (by decide) (by decide)

private theorem step1_realized :
    StepRealized captured.config captured.switch_links (captured.steps[1]'(by decide)) := by
  refine prove_step _ rfl (by decide) ?_ ?_ (safeU64_val (by decide)) (safeU64_val (by decide))
    (by decide) (by decide) (by decide) ?_
  · apply state_eq_helper _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hist4_eq _ _ _ _
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  · exact hops4_eq _ _ _ _
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
  · intro q hq
    simp only [captured, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact check_queue_sorted_dec _ (by decide) (by decide) (by decide)

private theorem step2_realized :
    StepRealized captured.config captured.switch_links (captured.steps[2]'(by decide)) := by
  refine prove_step _ rfl (by decide) ?_ ?_ (safeU64_val (by decide)) (safeU64_val (by decide))
    (by decide) (by decide) (by decide +kernel) ?_
  · apply state_eq_helper _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hist4_eq _ _ _ _
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  · exact hops4_eq _ _ _ _
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
  · intro q hq
    simp only [captured, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact check_queue_sorted_dec _ (by decide) (by decide) (by decide)

private theorem step3_realized :
    StepRealized captured.config captured.switch_links (captured.steps[3]'(by decide)) := by
  refine prove_step _ rfl (by decide) ?_ ?_ (safeU64_val (by decide)) (safeU64_val (by decide))
    (by decide) (by decide) (by decide +kernel) ?_
  · apply state_eq_helper _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hist4_eq _ _ _ _
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  · exact hops4_eq _ _ _ _
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
  · intro q hq
    simp only [captured, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact check_queue_sorted_dec _ (by decide) (by decide) (by decide)

private theorem step4_realized :
    StepRealized captured.config captured.switch_links (captured.steps[4]'(by decide)) := by
  refine prove_step _ rfl (by decide) ?_ ?_ (safeU64_val (by decide)) (safeU64_val (by decide))
    (by decide) (by decide) (by decide +kernel) ?_
  · apply state_eq_helper _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hist4_eq _ _ _ _
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  · exact hops4_eq _ _ _ _
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
  · intro q hq
    simp only [captured, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact check_queue_sorted_dec _ (by decide) (by decide) (by decide)

private theorem step5_realized :
    StepRealized captured.config captured.switch_links (captured.steps[5]'(by decide)) := by
  refine prove_step _ rfl (by decide) ?_ ?_ (safeU64_val (by decide)) (safeU64_val (by decide))
    (by decide) (by decide) (by decide) ?_
  · apply state_eq_helper _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hist4_eq _ _ _ _
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
      (hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide))
  · exact hops4_eq _ _ _ _
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
      (hop_entry_eq _ _ _ (by decide) (by decide) (by decide))
  · intro q hq
    simp only [captured, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact check_queue_sorted_dec _ (by decide) (by decide) (by decide)

private theorem equal_maxima_witness :
    let links : List (List Nat) := [[6, 10000000000], [15, 10000000000]]
    let hist : List (List Nat) := [[6, 0, 1000, 0], [15, 0, 1000, 0]]
    let hops : List (List Nat) := [[0, 2000, 1000], [0, 3000, 2000]]
    let before : StateRow := {
      window_bytes := 12500, reference_window_bytes := 12500, current_rate_bps := 10000000000,
      last_update_seq := 1000, smoothed_u_q32 := 0, inc_stage := 0,
      next_psn := 2000, snd_una := 1000, history := hist
    }
    ∃ samples st' hist',
      hpcc.reconstruct_samples (rustLinksSlice links) (rustHopsSlice hops) = ok (some samples) ∧
      hpcc.on_ack (rustConfig captured.config) (rustState before) (rustHistoryVec hist)
        (safeU64 2000) (safeU64 3000) (alloc.vec.Vec.deref samples) = ok (some st', hist') ∧
      st'.smoothed_u_q32.val = 343597383 := by
  intro links hist hops before
  have hcfg_v : HpccSpec.validConfig (cfgOf (rustConfig captured.config)) = true := by
    rw [cfg_eq]; exact cfg_valid_spec
  have h2 : 2 ≤ Usize.max := by have := usize_max_ge_100; omega
  have hlinks_eq :
      ((rustLinksSlice links).val.map fun p => (p.1.val, p.2.val)) = links.map specLink := by
    rw [rustLinksSlice, safeSlice_val (by simp [links]; exact h2)]
    simp [links, rustLink, specLink,
      safeU64_val (n := 6) (by decide),
      safeU64_val (n := 15) (by decide),
      safeU64_val (n := 10000000000) (by decide)]
  have hhops_eq : (rustHopsSlice hops).val.map hopOf = hops.map specHop := by
    rw [rustHopsSlice, safeSlice_val (by simp [hops]; exact h2)]
    simp only [hops, List.map_cons, List.map_nil]
    rw [hop_entry_eq _ _ _ (by decide) (by decide) (by decide),
        hop_entry_eq _ _ _ (by decide) (by decide) (by decide)]
  have hhist_eq : (rustHistoryVec hist).val.map histEntryOf = hist.map specHistEntry := by
    rw [rustHistoryVec, safeVec_val (by simp [hist]; exact h2)]
    simp only [hist, List.map_cons, List.map_nil]
    rw [hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide),
        hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  have hstate_eq : stateOf (rustState before) (rustHistoryVec hist).val = specState before := by
    simp only [stateOf, rustState, specState, before, hhist_eq,
      safeU64_val (n := 12500) (by decide),
      safeU64_val (n := 10000000000) (by decide),
      safeU64_val (n := 1000) (by decide),
      safeU64_val (n := 0) (by decide),
      safeU32_val (n := 0) (by decide)]
  obtain ⟨osamp, hrec, hrec_map⟩ :=
    reconstruct_samples_refines (rustLinksSlice links) (rustHopsSlice hops)
  rw [hlinks_eq, hhops_eq] at hrec_map
  have hspec_rec :
      HpccSpec.reconstructSamples (links.map specLink) (hops.map specHop) =
        some [⟨6, 10000000000, ⟨0, 2000, 1000⟩⟩, ⟨15, 10000000000, ⟨0, 3000, 2000⟩⟩] := by
    decide
  rw [hspec_rec] at hrec_map
  cases osamp with
  | none => cases hrec_map
  | some samples =>
    simp only [Option.map_some, Option.some.injEq] at hrec_map
    obtain ⟨ost, hist', honack, honack_map⟩ :=
      on_ack_refines (rustConfig captured.config) (rustState before) (rustHistoryVec hist)
        (safeU64 2000) (safeU64 3000) (alloc.vec.Vec.deref samples) hcfg_v
    have hderef : (alloc.vec.Vec.deref samples).val = samples.val := by simp [alloc.vec.Vec.deref]
    rw [cfg_eq, hstate_eq, hderef, hrec_map,
        safeU64_val (n := 2000) (by decide), safeU64_val (n := 3000) (by decide)] at honack_map
    have hspec_ack :
        HpccSpec.onAck (specConfig captured.config) (specState before) 2000 3000
          [⟨6, 10000000000, ⟨0, 2000, 1000⟩⟩, ⟨15, 10000000000, ⟨0, 3000, 2000⟩⟩] =
        some {
          windowBytes := 12500, referenceWindowBytes := 12500, currentRateBps := 10000000000,
          lastUpdateSeq := 3000, smoothedUQ32 := 343597383, incStage := 1,
          history := [⟨6, ⟨0, 2000, 1000⟩⟩, ⟨15, ⟨0, 3000, 2000⟩⟩]
        } := by decide +kernel
    rw [hspec_ack] at honack_map
    cases ost with
    | none => cases honack_map
    | some st' =>
      simp only [Option.map_some, Option.some.injEq] at honack_map
      refine ⟨samples, st', hist', hrec, honack, ?_⟩
      exact congrArg HpccSpec.State.smoothedUQ32 honack_map

private theorem stale_sample_witness :
    let links : List (List Nat) := [[6, 10000000000], [15, 10000000000]]
    let hist : List (List Nat) := [[6, 0, 5000, 10000], [15, 0, 6000, 10000]]
    let hops : List (List Nat) := [[0, 4000, 10000], [0, 7000, 12000]]
    let before : StateRow := {
      window_bytes := 10000, reference_window_bytes := 10000, current_rate_bps := 8000000000,
      last_update_seq := 5000, smoothed_u_q32 := 123456789, inc_stage := 1,
      next_psn := 8000, snd_una := 5000, history := hist
    }
    ∃ samples st' hist',
      hpcc.reconstruct_samples (rustLinksSlice links) (rustHopsSlice hops) = ok (some samples) ∧
      hpcc.on_ack (rustConfig captured.config) (rustState before) (rustHistoryVec hist)
        (safeU64 6000) (safeU64 8000) (alloc.vec.Vec.deref samples) = ok (some st', hist') ∧
      stateOf st' hist'.val = specState before := by
  intro links hist hops before
  have hcfg_v : HpccSpec.validConfig (cfgOf (rustConfig captured.config)) = true := by
    rw [cfg_eq]; exact cfg_valid_spec
  have h2 : 2 ≤ Usize.max := by have := usize_max_ge_100; omega
  have hlinks_eq :
      ((rustLinksSlice links).val.map fun p => (p.1.val, p.2.val)) = links.map specLink := by
    rw [rustLinksSlice, safeSlice_val (by simp [links]; exact h2)]
    simp [links, rustLink, specLink,
      safeU64_val (n := 6) (by decide),
      safeU64_val (n := 15) (by decide),
      safeU64_val (n := 10000000000) (by decide)]
  have hhops_eq : (rustHopsSlice hops).val.map hopOf = hops.map specHop := by
    rw [rustHopsSlice, safeSlice_val (by simp [hops]; exact h2)]
    simp only [hops, List.map_cons, List.map_nil]
    rw [hop_entry_eq _ _ _ (by decide) (by decide) (by decide),
        hop_entry_eq _ _ _ (by decide) (by decide) (by decide)]
  have hhist_eq : (rustHistoryVec hist).val.map histEntryOf = hist.map specHistEntry := by
    rw [rustHistoryVec, safeVec_val (by simp [hist]; exact h2)]
    simp only [hist, List.map_cons, List.map_nil]
    rw [hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide),
        hist_entry_eq _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  have hstate_eq : stateOf (rustState before) (rustHistoryVec hist).val = specState before := by
    simp only [stateOf, rustState, specState, before, hhist_eq,
      safeU64_val (n := 10000) (by decide),
      safeU64_val (n := 8000000000) (by decide),
      safeU64_val (n := 5000) (by decide),
      safeU64_val (n := 123456789) (by decide),
      safeU32_val (n := 1) (by decide)]
  obtain ⟨osamp, hrec, hrec_map⟩ :=
    reconstruct_samples_refines (rustLinksSlice links) (rustHopsSlice hops)
  rw [hlinks_eq, hhops_eq] at hrec_map
  have hspec_rec :
      HpccSpec.reconstructSamples (links.map specLink) (hops.map specHop) =
        some [⟨6, 10000000000, ⟨0, 4000, 10000⟩⟩, ⟨15, 10000000000, ⟨0, 7000, 12000⟩⟩] := by
    decide
  rw [hspec_rec] at hrec_map
  cases osamp with
  | none => cases hrec_map
  | some samples =>
    simp only [Option.map_some, Option.some.injEq] at hrec_map
    obtain ⟨ost, hist', honack, honack_map⟩ :=
      on_ack_refines (rustConfig captured.config) (rustState before) (rustHistoryVec hist)
        (safeU64 6000) (safeU64 8000) (alloc.vec.Vec.deref samples) hcfg_v
    have hderef : (alloc.vec.Vec.deref samples).val = samples.val := by simp [alloc.vec.Vec.deref]
    rw [cfg_eq, hstate_eq, hderef, hrec_map,
        safeU64_val (n := 6000) (by decide), safeU64_val (n := 8000) (by decide)] at honack_map
    have hspec_ack :
        HpccSpec.onAck (specConfig captured.config) (specState before) 6000 8000
          [⟨6, 10000000000, ⟨0, 4000, 10000⟩⟩, ⟨15, 10000000000, ⟨0, 7000, 12000⟩⟩] =
        some (specState before) := by decide
    rw [hspec_ack] at honack_map
    cases ost with
    | none => cases honack_map
    | some st' =>
      simp only [Option.map_some, Option.some.injEq] at honack_map
      exact ⟨samples, st', hist', hrec, honack, honack_map⟩

theorem applies : Realized captured := by
  have hcfg_v : HpccSpec.validConfig (cfgOf (rustConfig captured.config)) = true := by
    rw [cfg_eq]; exact cfg_valid_spec
  refine ⟨rfl, ?_, ?_, ?_, equal_maxima_witness, stale_sample_witness⟩
  · rw [valid_config_refines, hcfg_v]
  · obtain ⟨st, hst, hst_eq⟩ := initial_control_state_refines (rustConfig captured.config) hcfg_v
    rw [cfg_eq] at hst_eq
    exact ⟨st, hst, hst_eq⟩
  · intro step hmem
    simp only [captured, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact step0_realized
    · exact step1_realized
    · exact step2_realized
    · exact step3_realized
    · exact step4_realized
    · exact step5_realized

end HpccProof.Witness
