import Proof.Nvlink.Notify
import Proof.Nvlink.Profile

/-! CI lowers `tests/fixtures/nvlink_witness_{port,load}.toml`, fresh eight-GPU rail
workloads with four GPUs per server, one per NVLink delay model. Each has a seeded all-to-all
whose ranks send one or two same-server messages, a ring spanning servers whose same-server hops
share a lane with the all-to-all, two same-server send/recv collectives (one stopped), and two
single-server rings (a root with two declared channels and an offset, a gated all-reduce). The
test reads every flow's lowering inputs, every notify's generator, every host-to-host lane and
every collective's fold, and this instance proves the theorems' premises for exactly these
inputs and invokes them, including the timer of every marked flow on its plan lane. -/

namespace NvlinkWitness

open Aeneas Aeneas.Std Result RustRail NvlinkSpec NvlinkProof RailSpec RailProof

structure Case where
  profile : List Nat
  stop : Nat
  messages : List (List Nat)
  notifies : List (List Nat)
  lanes : List (List Nat)
  rings : List (List Nat)
  folds : List (List Nat)
  deriving Repr, DecidableEq, Inhabited

abbrev Capture := List Case

def captured : Capture := [
  { profile := [8, 4, 2400000000000, 25, 0]
    stop := 200000
    messages := [[1, 4, 0, 0, 0, 9000, 9000],
              [1, 4, 0, 0, 0, 9000, 9000],
              [1, 4, 0, 0, 0, 9000, 9000],
              [4, 5, 0, 0, 1, 9000, 9000],
              [4, 5, 0, 0, 1, 9000, 9000],
              [4, 5, 0, 0, 1, 9000, 9000],
              [5, 0, 0, 0, 2, 9000, 9000],
              [5, 0, 0, 0, 2, 9000, 9000],
              [5, 0, 0, 0, 2, 9000, 9000],
              [0, 1, 0, 0, 3, 9000, 9000],
              [0, 1, 0, 0, 3, 9000, 9000],
              [0, 1, 0, 0, 3, 9000, 9000],
              [0, 1, 1, 1, 0, 8192, 4000],
              [0, 4, 1, 1, 0, 20480, 4000],
              [1, 2, 1, 1, 1, 12288, 4000],
              [1, 4, 1, 1, 1, 12288, 4000],
              [1, 0, 1, 1, 1, 20480, 4000],
              [2, 4, 1, 1, 2, 4096, 4000],
              [2, 0, 1, 1, 2, 12288, 4000],
              [2, 1, 1, 1, 2, 20480, 4000],
              [4, 0, 1, 1, 3, 8192, 4000],
              [4, 1, 1, 1, 3, 20480, 4000],
              [4, 2, 1, 1, 3, 12288, 4000],
              [5, 6, 0, 2, 0, 20000, 9000],
              [6, 7, 0, 3, 0, 1000, 1000],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              []]
    notifies := [[],
              [],
              [],
              [109, 1, 0, 0, 0, 0],
              [109, 1, 0, 0, 0, 0],
              [109, 1, 0, 0, 0, 0],
              [],
              [],
              [],
              [91, 19, 0, 0, 0, 0],
              [91, 19, 0, 0, 0, 0],
              [91, 19, 0, 0, 0, 0],
              [91, 1, 0, 1, 2, 1],
              [],
              [145, 1, 0, 1, 2, 1],
              [],
              [200, 1, 0, 1, 2, 1],
              [],
              [145, 1, 0, 1, 2, 1],
              [200, 1, 0, 1, 2, 1],
              [],
              [],
              [],
              [146, 1, 0, 1, 2, 1],
              [57, 1, 1000000, 1, 1, 1000001],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              []]
    lanes := [[0, 1, 91],
           [1, 0, 200],
           [1, 2, 145],
           [2, 0, 145],
           [2, 1, 200],
           [4, 5, 109],
           [5, 6, 146],
           [6, 7, 57]]
    rings := [[1, 0, 0, 36000, 9000, 0, 1, 1, 4, 5, 0],
           [0, 0, 0, 49152, 4000, 0, 0, 0, 1, 2, 4],
           [0, 0, 0, 20000, 9000, 0, 0, 5, 6],
           [0, 0, 0, 1000, 1000, 1000000, 0, 6, 7],
           [1, 1, 0, 64000, 9000, 3000, 1, 0, 1, 2, 3],
           [1, 0, 2, 80000, 9000, 2000, 0, 4, 5, 6, 7]]
    folds := [[],
           [],
           [],
           [],
           [708],
           [2441]] },
  { profile := [8, 4, 2400000000000, 25, 1]
    stop := 200000
    messages := [[1, 4, 0, 0, 0, 9000, 9000],
              [1, 4, 0, 0, 0, 9000, 9000],
              [1, 4, 0, 0, 0, 9000, 9000],
              [4, 5, 0, 0, 1, 9000, 9000],
              [4, 5, 0, 0, 1, 9000, 9000],
              [4, 5, 0, 0, 1, 9000, 9000],
              [5, 0, 0, 0, 2, 9000, 9000],
              [5, 0, 0, 0, 2, 9000, 9000],
              [5, 0, 0, 0, 2, 9000, 9000],
              [0, 1, 0, 0, 3, 9000, 9000],
              [0, 1, 0, 0, 3, 9000, 9000],
              [0, 1, 0, 0, 3, 9000, 9000],
              [0, 1, 1, 1, 0, 8192, 4000],
              [0, 4, 1, 1, 0, 20480, 4000],
              [1, 2, 1, 1, 1, 12288, 4000],
              [1, 4, 1, 1, 1, 12288, 4000],
              [1, 0, 1, 1, 1, 20480, 4000],
              [2, 4, 1, 1, 2, 4096, 4000],
              [2, 0, 1, 1, 2, 12288, 4000],
              [2, 1, 1, 1, 2, 20480, 4000],
              [4, 0, 1, 1, 3, 8192, 4000],
              [4, 1, 1, 1, 3, 20480, 4000],
              [4, 2, 1, 1, 3, 12288, 4000],
              [5, 6, 0, 2, 0, 20000, 9000],
              [6, 7, 0, 3, 0, 1000, 1000],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              []]
    notifies := [[],
              [],
              [],
              [109, 1, 0, 0, 0, 0],
              [109, 1, 0, 0, 0, 0],
              [109, 1, 0, 0, 0, 0],
              [],
              [],
              [],
              [109, 1, 0, 0, 0, 0],
              [109, 1, 0, 0, 0, 0],
              [109, 1, 0, 0, 0, 0],
              [109, 51, 0, 1, 2, 51],
              [],
              [173, 1, 0, 1, 2, 1],
              [],
              [173, 1, 0, 1, 2, 1],
              [],
              [173, 1, 0, 1, 2, 1],
              [173, 1, 0, 1, 2, 1],
              [],
              [],
              [],
              [146, 1, 0, 1, 2, 1],
              [57, 1, 1000000, 1, 1, 1000001],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              [],
              []]
    lanes := [[0, 1, 109],
           [1, 0, 173],
           [1, 2, 173],
           [2, 0, 173],
           [2, 1, 173],
           [4, 5, 109],
           [5, 6, 146],
           [6, 7, 57]]
    rings := [[1, 0, 0, 36000, 9000, 0, 1, 1, 4, 5, 0],
           [0, 0, 0, 49152, 4000, 0, 0, 0, 1, 2, 4],
           [0, 0, 0, 20000, 9000, 0, 0, 5, 6],
           [0, 0, 0, 1000, 1000, 1000000, 0, 6, 7],
           [1, 1, 0, 64000, 9000, 3000, 1, 0, 1, 2, 3],
           [1, 0, 2, 80000, 9000, 2000, 0, 4, 5, 6, 7]]
    folds := [[],
           [],
           [],
           [],
           [708],
           [2441]] }
]

/-- The port fixture's flows, as the shipped lowering reads them. -/
def portMessages : List (Option RMsg) := [
  some ⟨1#u64, 4#u64, false, 0#u64, 0#u32, 9000#u64, 9000#u64⟩,
  some ⟨1#u64, 4#u64, false, 0#u64, 0#u32, 9000#u64, 9000#u64⟩,
  some ⟨1#u64, 4#u64, false, 0#u64, 0#u32, 9000#u64, 9000#u64⟩,
  some ⟨4#u64, 5#u64, false, 0#u64, 1#u32, 9000#u64, 9000#u64⟩,
  some ⟨4#u64, 5#u64, false, 0#u64, 1#u32, 9000#u64, 9000#u64⟩,
  some ⟨4#u64, 5#u64, false, 0#u64, 1#u32, 9000#u64, 9000#u64⟩,
  some ⟨5#u64, 0#u64, false, 0#u64, 2#u32, 9000#u64, 9000#u64⟩,
  some ⟨5#u64, 0#u64, false, 0#u64, 2#u32, 9000#u64, 9000#u64⟩,
  some ⟨5#u64, 0#u64, false, 0#u64, 2#u32, 9000#u64, 9000#u64⟩,
  some ⟨0#u64, 1#u64, false, 0#u64, 3#u32, 9000#u64, 9000#u64⟩,
  some ⟨0#u64, 1#u64, false, 0#u64, 3#u32, 9000#u64, 9000#u64⟩,
  some ⟨0#u64, 1#u64, false, 0#u64, 3#u32, 9000#u64, 9000#u64⟩,
  some ⟨0#u64, 1#u64, true, 1#u64, 0#u32, 8192#u64, 4000#u64⟩,
  some ⟨0#u64, 4#u64, true, 1#u64, 0#u32, 20480#u64, 4000#u64⟩,
  some ⟨1#u64, 2#u64, true, 1#u64, 1#u32, 12288#u64, 4000#u64⟩,
  some ⟨1#u64, 4#u64, true, 1#u64, 1#u32, 12288#u64, 4000#u64⟩,
  some ⟨1#u64, 0#u64, true, 1#u64, 1#u32, 20480#u64, 4000#u64⟩,
  some ⟨2#u64, 4#u64, true, 1#u64, 2#u32, 4096#u64, 4000#u64⟩,
  some ⟨2#u64, 0#u64, true, 1#u64, 2#u32, 12288#u64, 4000#u64⟩,
  some ⟨2#u64, 1#u64, true, 1#u64, 2#u32, 20480#u64, 4000#u64⟩,
  some ⟨4#u64, 0#u64, true, 1#u64, 3#u32, 8192#u64, 4000#u64⟩,
  some ⟨4#u64, 1#u64, true, 1#u64, 3#u32, 20480#u64, 4000#u64⟩,
  some ⟨4#u64, 2#u64, true, 1#u64, 3#u32, 12288#u64, 4000#u64⟩,
  some ⟨5#u64, 6#u64, false, 2#u64, 0#u32, 20000#u64, 9000#u64⟩,
  some ⟨6#u64, 7#u64, false, 3#u64, 0#u32, 1000#u64, 1000#u64⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none]

/-- The port fixture's collectives, as the shipped fold reads them. -/
def portRings : List scenario.compile.notify.Ring := [
  ⟨true, false, Slice.from [1#u64, 4#u64, 5#u64, 0#u64] (by scalar_tac), 0#usize, 36000#u64, 9000#u64, 0#u64, true⟩,
  ⟨false, false, Slice.from [0#u64, 1#u64, 2#u64, 4#u64] (by scalar_tac), 0#usize, 49152#u64, 4000#u64, 0#u64, false⟩,
  ⟨false, false, Slice.from [5#u64, 6#u64] (by scalar_tac), 0#usize, 20000#u64, 9000#u64, 0#u64, false⟩,
  ⟨false, false, Slice.from [6#u64, 7#u64] (by scalar_tac), 0#usize, 1000#u64, 1000#u64, 1000000#u64, false⟩,
  ⟨true, true, Slice.from [0#u64, 1#u64, 2#u64, 3#u64] (by scalar_tac), 0#usize, 64000#u64, 9000#u64, 3000#u64, true⟩,
  ⟨true, false, Slice.from [4#u64, 5#u64, 6#u64, 7#u64] (by scalar_tac), 2#usize, 80000#u64, 9000#u64, 2000#u64, false⟩]

/-- The load fixture's flows, as the shipped lowering reads them. -/
def loadMessages : List (Option RMsg) := [
  some ⟨1#u64, 4#u64, false, 0#u64, 0#u32, 9000#u64, 9000#u64⟩,
  some ⟨1#u64, 4#u64, false, 0#u64, 0#u32, 9000#u64, 9000#u64⟩,
  some ⟨1#u64, 4#u64, false, 0#u64, 0#u32, 9000#u64, 9000#u64⟩,
  some ⟨4#u64, 5#u64, false, 0#u64, 1#u32, 9000#u64, 9000#u64⟩,
  some ⟨4#u64, 5#u64, false, 0#u64, 1#u32, 9000#u64, 9000#u64⟩,
  some ⟨4#u64, 5#u64, false, 0#u64, 1#u32, 9000#u64, 9000#u64⟩,
  some ⟨5#u64, 0#u64, false, 0#u64, 2#u32, 9000#u64, 9000#u64⟩,
  some ⟨5#u64, 0#u64, false, 0#u64, 2#u32, 9000#u64, 9000#u64⟩,
  some ⟨5#u64, 0#u64, false, 0#u64, 2#u32, 9000#u64, 9000#u64⟩,
  some ⟨0#u64, 1#u64, false, 0#u64, 3#u32, 9000#u64, 9000#u64⟩,
  some ⟨0#u64, 1#u64, false, 0#u64, 3#u32, 9000#u64, 9000#u64⟩,
  some ⟨0#u64, 1#u64, false, 0#u64, 3#u32, 9000#u64, 9000#u64⟩,
  some ⟨0#u64, 1#u64, true, 1#u64, 0#u32, 8192#u64, 4000#u64⟩,
  some ⟨0#u64, 4#u64, true, 1#u64, 0#u32, 20480#u64, 4000#u64⟩,
  some ⟨1#u64, 2#u64, true, 1#u64, 1#u32, 12288#u64, 4000#u64⟩,
  some ⟨1#u64, 4#u64, true, 1#u64, 1#u32, 12288#u64, 4000#u64⟩,
  some ⟨1#u64, 0#u64, true, 1#u64, 1#u32, 20480#u64, 4000#u64⟩,
  some ⟨2#u64, 4#u64, true, 1#u64, 2#u32, 4096#u64, 4000#u64⟩,
  some ⟨2#u64, 0#u64, true, 1#u64, 2#u32, 12288#u64, 4000#u64⟩,
  some ⟨2#u64, 1#u64, true, 1#u64, 2#u32, 20480#u64, 4000#u64⟩,
  some ⟨4#u64, 0#u64, true, 1#u64, 3#u32, 8192#u64, 4000#u64⟩,
  some ⟨4#u64, 1#u64, true, 1#u64, 3#u32, 20480#u64, 4000#u64⟩,
  some ⟨4#u64, 2#u64, true, 1#u64, 3#u32, 12288#u64, 4000#u64⟩,
  some ⟨5#u64, 6#u64, false, 2#u64, 0#u32, 20000#u64, 9000#u64⟩,
  some ⟨6#u64, 7#u64, false, 3#u64, 0#u32, 1000#u64, 1000#u64⟩,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none,
  none]

/-- The load fixture's collectives, as the shipped fold reads them. -/
def loadRings : List scenario.compile.notify.Ring := [
  ⟨true, false, Slice.from [1#u64, 4#u64, 5#u64, 0#u64] (by scalar_tac), 0#usize, 36000#u64, 9000#u64, 0#u64, true⟩,
  ⟨false, false, Slice.from [0#u64, 1#u64, 2#u64, 4#u64] (by scalar_tac), 0#usize, 49152#u64, 4000#u64, 0#u64, false⟩,
  ⟨false, false, Slice.from [5#u64, 6#u64] (by scalar_tac), 0#usize, 20000#u64, 9000#u64, 0#u64, false⟩,
  ⟨false, false, Slice.from [6#u64, 7#u64] (by scalar_tac), 0#usize, 1000#u64, 1000#u64, 1000000#u64, false⟩,
  ⟨true, true, Slice.from [0#u64, 1#u64, 2#u64, 3#u64] (by scalar_tac), 0#usize, 64000#u64, 9000#u64, 3000#u64, true⟩,
  ⟨true, false, Slice.from [4#u64, 5#u64, 6#u64, 7#u64] (by scalar_tac), 2#usize, 80000#u64, 9000#u64, 2000#u64, false⟩]


instance : Inhabited scenario.compile.notify.Ring :=
  ⟨⟨false, false, Slice.new _, 0#usize, 0#u64, 0#u64, 0#u64, false⟩⟩

/-! ## The boundaries, modelled by plain Lean data -/

/-- The flows: fixed messages; a mark per flow. -/
def flowsModel (ms : List (Option RMsg)) (n : Usize) :
    scenario.compile.notify.Messages (Nat → Option Nat) where
  count _ := ok n
  message _ i := ok ms[i.val]!
  notify f i d := ok (Function.update f i.val (some d.val))

theorem flows_reads (ms : List (Option RMsg)) (n : Usize) (hn : ms.length = n.val) :
    Reads (flowsModel ms n) (fun _ => True) n ms (fun f => f) :=
  ⟨hn, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨_, rfl, trivial, rfl⟩⟩

/-- A table as a function. -/
def tbl (K V : Type) [DecidableEq K] : scenario.compile.notify.Table (K → Option V) K V where
  get t k := ok (t k)
  put t k v := ok (Function.update t k (some v))

theorem tbl_ok (K V : Type) [DecidableEq K] : Tbl (tbl K V) (fun t => t) :=
  ⟨fun _ _ => rfl, fun _ _ _ => ⟨_, rfl, rfl⟩⟩

/-- The collectives. -/
def ringsModel (gs : List scenario.compile.notify.Ring) (n : Usize) :
    scenario.compile.notify.Rings Unit where
  count _ := ok n
  ring _ i := ok gs[i.val]!

theorem rings_reads (gs : List scenario.compile.notify.Ring) (n : Usize) (hn : gs.length = n.val)
    (small : ∀ g ∈ gs, g.hosts.length < 2 ^ 63) : RingReads (ringsModel gs n) () n gs :=
  ⟨hn, rfl, fun i h => by simp [ringsModel, List.getElem?_eq_getElem (hn ▸ h)], small⟩

/-! ## The fixtures' fabric -/

/-- The fixtures' `[topology.spectrum_x]` table, with its one-token `gpu_type`. -/
def shipped (model : topos.config.NvlinkDelayModel) : topos.config.SpectrumXConfig where
  gpus := 8#u64
  gpus_per_server := 4#u64
  nics_per_asw := 2#u64
  psws := 2#u64
  gpu_type := "H100"
  nic_rate_bps := 400000000000#u64
  uplink_rate_bps := 400000000000#u64
  nvlink_rate_bps := 2400000000000#u64
  link_delay_ns := 500#u64
  nvlink_delay_ns := 25#u64
  nvlink_delay_model := model

deriving instance DecidableEq for Fabric

def fabric : Fabric := ⟨8, 4, 2, 2⟩

theorem spec_accept (m : topos.config.NvlinkDelayModel) :
    (cfg (shipped m) true).accept = .ok fabric := by
  cases m <;> decide

def railFor (load : Bool) : Rail := ⟨8, 4, 2400000000000, 25, load⟩

def isLoad : topos.config.NvlinkDelayModel → Bool
  | .Port => false
  | .Load => true

theorem admitted (m : topos.config.NvlinkDelayModel) :
    ∃ p, topos.rail.RailProfile.admission (shipped m) true = ok (.Ok p) ∧ Positive p ∧
      railOf p = railFor (isLoad m) := by
  obtain ⟨r, hr, agree⟩ := admission_refines (shipped m) true
  simp only [Agrees, spec_accept] at agree
  cases r with
  | Err e => exact absurd agree id
  | Ok p =>
    obtain ⟨h, -, -, rate, -, delay, model⟩ := agree
    refine ⟨p, hr, positive_of_admission _ _ _ hr, ?_⟩
    simp only [railOf, railFor, h.gpus, h.perServer, rate, delay, model]
    cases m <;> rfl

/-! ## The specification's view of the capture -/

def msgNats : Option RMsg → List Nat
  | none => []
  | some m => [m.source.val, m.target.val, if m.all_to_all then 1 else 0, m.collective.val,
      m.rank.val, m.bytes.val, m.mtu.val]

def ringNats (g : scenario.compile.notify.Ring) : List Nat :=
  [if g.ring then 1 else 0, if g.all_reduce then 1 else 0, g.channels.val, g.bytes.val, g.mtu.val,
    g.offset.val, if g.gated then 1 else 0] ++ g.hosts.val.map (·.val)

/-- Each flow's delay as the image shows it: its notify's lane plus its lead. -/
def delaysOf (c : Case) : List (Option Nat) :=
  c.notifies.map fun x => if x = [] then none else some (x[0]! + x[1]!)

def foldsOf (c : Case) : List (Option Nat) := c.folds.map List.head?

def startOfNats (status time : Nat) : Start :=
  if status = 0 then .blocked else if status = 1 then .stopped time else .scheduled time

def planIs (R : Rail) (fs : List (Option Message)) (ds : List (Option Nat)) : Bool :=
  match R.plan fs with
  | .ok x => x == ds
  | .error _ => false

def foldIs (R : Rail) (gs : List NvlinkSpec.Ring) (ds : List (Option Nat)) : Bool :=
  match R.fold gs with
  | .ok x => x == ds
  | .error _ => false

theorem plan_of {R : Rail} {fs : List (Option Message)} {ds : List (Option Nat)}
    (h : planIs R fs ds = true) : R.plan fs = .ok ds := by
  unfold planIs at h
  split at h
  · rename_i x hx; rw [hx, eq_of_beq h]
  · cases h

theorem fold_of {R : Rail} {gs : List NvlinkSpec.Ring} {ds : List (Option Nat)}
    (h : foldIs R gs ds = true) : R.fold gs = .ok ds := by
  unfold foldIs at h
  split at h
  · rename_i x hx; rw [hx, eq_of_beq h]
  · cases h

/-- Everything checked on the capture by evaluation: the inputs are the capture's; the
specification's plan gives every flow the image's delay (lane plus lead) and every captured lane;
the lanes have distinct pairs; each notify sits on its pair's lane, its lead is positive and its
start is the specification's timer; and the specification's fold gives the captured delays. -/
def checks (c : Case) (ms : List (Option RMsg)) (gs : List scenario.compile.notify.Ring) : Bool :=
  let R := railFor (c.profile[4]! == 1)
  let fs := specOf ms
  c.messages == ms.map msgNats && c.rings == gs.map ringNats &&
  planIs R fs (delaysOf c) &&
  c.lanes.all (fun x => lane fs (delaysOf c) (x[0]!, x[1]!) == some x[2]!) &&
  decide (c.lanes.map (fun x => (x[0]!, x[1]!))).Nodup &&
  (List.range c.notifies.length).all (fun j =>
    let x := c.notifies[j]!
    let m := c.messages[j]!
    x == [] || (lane fs (delaysOf c) (m[0]!, m[1]!) == some x[0]! && decide (0 < x[1]!) &&
      NvlinkSpec.timer (x[0]! + x[1]!) x[0]! x[2]! (x[3]! == 1) c.stop ==
        some (startOfNats x[4]! x[5]!))) &&
  foldIs R (gs.map ringOf) (foldsOf c)

/-- Every flow the plan marks has a lane on its pair of at least 1 ns and below its delay, and the
shipped timer refines the specification for that lane and any lower one (`plan_timers`). -/
def TimersHold (ms : List (Option RMsg)) (marks : Nat → Option Nat)
    (lanes : U64 × U64 → Option U64) : Prop :=
  ∀ j m d, ms[j]? = some (some m) → marks j = some d →
    ∃ l : U64, lanes (m.source, m.target) = some l ∧ 1 ≤ l.val ∧ l.val < d ∧
      ∀ (dU lU off stop : U64) (root : Bool), dU.val = d → lU.val ≤ l.val →
        ∃ o, scenario.compile.notify.timer dU lU off root stop = ok o ∧
          o.map (fun x => startOf x.2) = NvlinkSpec.timer d lU.val off.val root stop.val ∧
          ∀ x, o = some x → x.1.val = lead d lU.val ∧ 0 < x.1.val

/-- Everything the row's theorems say about one captured fixture: the shipped admission of its
fabric; the shipped NVLink plan over its flows (with empty tables, as the compiler starts) gives
every flow the image's delay and every pair its lane; the shipped fold gives every collective the
captured delay; and every notify's timer inputs satisfy `timer_refines`'s premise. -/
def Realized (c : Case) (model : topos.config.NvlinkDelayModel) (ms : List (Option RMsg))
    (gs : List scenario.compile.notify.Ring) (n m : Usize) : Prop :=
  checks c ms gs = true ∧ c.profile[4]! = (if isLoad model then 1 else 0) ∧
  ∃ p, topos.rail.RailProfile.admission (shipped model) true = ok (.Ok p) ∧
    [p.gpus.val, p.gpus_per_server.val, p.nvlink_rate_bps.val, p.nvlink_delay_ns.val] =
      c.profile.take 4 ∧
    (∃ f' p' l' n', scenario.compile.notify.plan (flowsModel ms n) (tbl _ _) (tbl _ _) (tbl _ _)
        (.Rail p) (fun _ => none) (fun _ => none) ⟨fun _ => none, fun _ => none⟩ (fun _ => none) =
        ok (.Ok (), f', p', l', n') ∧ (∀ j, f' j = (delaysOf c).getD j none) ∧
        (∀ s t, NvlinkProof.vals (n' (s, t)) = lane (specOf ms) (delaysOf c) (s.val, t.val)) ∧
        TimersHold ms f' n') ∧
    (∃ v, scenario.compile.notify.fold (ringsModel gs m) ⟨p⟩ () = ok (.Ok v) ∧
      v.val.map NvlinkProof.vals = foldsOf c)

theorem realized (c : Case) (model : topos.config.NvlinkDelayModel) (ms : List (Option RMsg))
    (gs : List scenario.compile.notify.Ring) (n m : Usize) (hn : ms.length = n.val)
    (hm : gs.length = m.val) (small : ∀ g ∈ gs, g.hosts.length < 2 ^ 63)
    (hc : checks c ms gs = true) (hload : c.profile[4]! = (if isLoad model then 1 else 0))
    (hprof : c.profile.take 4 = [8, 4, 2400000000000, 25]) :
    Realized c model ms gs n m := by
  obtain ⟨p, hp, pos, rp⟩ := admitted model
  have hR : railFor (c.profile[4]! == 1) = railOf p := by
    rw [rp, hload]; cases model <;> rfl
  have hc0 := hc
  simp only [checks, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hplan⟩, -⟩, -⟩, -⟩, hfold⟩ := hc
  rw [hR] at hplan hfold
  refine ⟨hc0, hload, p, hp, ?_, ?_, ?_⟩
  · rw [hprof]
    have := congrArg Rail.gpus rp
    have := congrArg Rail.perServer rp
    have := congrArg Rail.rate rp
    have := congrArg Rail.prop rp
    simp_all [railOf, railFor]
  · have run := plan_rail (flowsModel ms n) (tbl _ _) (tbl _ _) (tbl _ _) p pos (fun _ => True) n
      ms (fun f => f) (flows_reads ms n hn) (fun _ => none) trivial (fun _ => rfl) (fun t => t)
      (tbl_ok _ _) (fun _ => none) (fun _ => rfl) (fun t => t) (tbl_ok _ _)
      ⟨fun _ => none, fun _ => none⟩ (fun _ => ⟨rfl, rfl⟩) (fun t => t) (tbl_ok _ _)
      (fun _ => none) (fun _ => rfl)
    rw [plan_of hplan] at run
    obtain ⟨f', p', l', n', h, -, marks, lanes⟩ := run
    refine ⟨f', p', l', n', h, marks, lanes, fun j m d hm hd => ?_⟩
    exact plan_timers (flowsModel ms n) (tbl _ _) (tbl _ _) (tbl _ _) p pos (fun _ => True) n
      ms (fun f => f) (flows_reads ms n hn) (fun _ => none) trivial (fun _ => rfl) (fun t => t)
      (tbl_ok _ _) (fun _ => none) (fun _ => rfl) (fun t => t) (tbl_ok _ _)
      ⟨fun _ => none, fun _ => none⟩ (fun _ => ⟨rfl, rfl⟩) (fun t => t) (tbl_ok _ _)
      (fun _ => none) (fun _ => rfl) f' p' l' n' h j m d hm hd
  · have run := fold_refines (ringsModel gs m) p pos () m gs (rings_reads gs m hm small)
    rw [fold_of hfold] at run
    exact run

/-- Both captured fixtures. -/
def Captured (c : Capture) : Prop :=
  c.length = 2 ∧
  Realized c[0]! .Port portMessages portRings 39#usize 6#usize ∧
  Realized c[1]! .Load loadMessages loadRings 39#usize 6#usize

set_option maxRecDepth 100000 in
theorem port_checks : checks captured[0]! portMessages portRings = true := by decide

set_option maxRecDepth 100000 in
theorem load_checks : checks captured[1]! loadMessages loadRings = true := by decide

theorem applies : Captured captured :=
  ⟨rfl,
    realized _ _ _ _ _ _ (by decide) (by decide) (by decide) port_checks (by decide) (by decide),
    realized _ _ _ _ _ _ (by decide) (by decide) (by decide) load_checks (by decide) (by decide)⟩

end NvlinkWitness
