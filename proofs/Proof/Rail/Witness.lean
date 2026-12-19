import Proof.Rail.Flows
import Proof.Rail.Admit
import Proof.Rail.Valid
import Proof.Rail.Cables

/-! CI lowers `tests/fixtures/rail_witness.toml`, a fresh SimAI ECMP workload on an eight-GPU
rail fabric, and compares its admitted profile, attachments, cables and every flow's forward and
feedback links with this instance. The theorems apply to these inputs. -/

namespace RailWitness

open Aeneas Aeneas.Std Result RailSpec RailProof RustRail

deriving instance DecidableEq for Fabric

structure Capture where
  config : List Nat
  profile : List Nat
  hosts : List (List Nat)
  cables : List (List Nat)
  flows : List (List Nat)
  routes : List (List (List (List Nat)))
  deriving Repr, DecidableEq

def captured : Capture where
  config := [8, 2, 2, 2, 100000000000, 400000000000, 2400000000000, 500, 25]
  profile := [8, 2, 2, 4, 2]
  hosts := [[0, 0], [1, 1], [2, 0], [3, 1], [4, 2], [5, 3], [6, 2], [7, 3]]
  cables := [[0, 4], [0, 5], [1, 4], [1, 5], [2, 4], [2, 5], [3, 4], [3, 5]]
  flows := [[1, 0, 2], [1, 0, 2], [0, 0, 1], [0, 0, 1], [0, 0, 1], [1, 1, 2], [1, 1, 2], [1, 1, 2], [0, 2,
    3], [0, 2, 3], [0, 2, 3], [1, 3, 0], [1, 3, 0], [1, 3, 0]]
  routes := [[[[0, 0, 1, 0], [1, 0, 0, 2]], [[0, 2, 1, 0], [1, 0, 0, 0]]], [[[0, 0, 1, 0], [1, 0, 0, 2]],
    [[0, 2, 1, 0], [1, 0, 0, 0]]], [[], []], [[], []], [[], []], [[[0, 1, 1, 1], [1, 1, 1, 5], [1,
    5, 1, 0], [1, 0, 0, 2]], [[0, 2, 1, 0], [1, 0, 1, 4], [1, 4, 1, 1], [1, 1, 0, 1]]], [[[0, 1, 1,
    1], [1, 1, 1, 5], [1, 5, 1, 0], [1, 0, 0, 2]], [[0, 2, 1, 0], [1, 0, 1, 4], [1, 4, 1, 1], [1, 1,
    0, 1]]], [[[0, 1, 1, 1], [1, 1, 1, 5], [1, 5, 1, 0], [1, 0, 0, 2]], [[0, 2, 1, 0], [1, 0, 1, 4],
    [1, 4, 1, 1], [1, 1, 0, 1]]], [[], []], [[], []], [[], []], [[[0, 3, 1, 1], [1, 1, 1, 5], [1, 5,
    1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 5], [1, 5, 1, 1], [1, 1, 0, 3]]], [[[0, 3, 1, 1],
    [1, 1, 1, 4], [1, 4, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 4], [1, 4, 1, 1], [1, 1, 0,
    3]]], [[[0, 3, 1, 1], [1, 1, 1, 5], [1, 5, 1, 0], [1, 0, 0, 0]], [[0, 0, 1, 0], [1, 0, 1, 5],
    [1, 5, 1, 1], [1, 1, 0, 3]]]]

/-- The fixture's `[topology.spectrum_x]` table, with its one-token `gpu_type`. -/
def shipped : topos.config.SpectrumXConfig where
  gpus := 8#u64
  gpus_per_server := 2#u64
  nics_per_asw := 2#u64
  psws := 2#u64
  gpu_type := "H100"
  nic_rate_bps := 100000000000#u64
  uplink_rate_bps := 400000000000#u64
  nvlink_rate_bps := 2400000000000#u64
  link_delay_ns := 500#u64
  nvlink_delay_ns := 25#u64
  nvlink_delay_model := .Port

def fabric : Fabric := ⟨8, 2, 2, 2⟩

def pair (xs : List Nat) : Nat × Nat := (xs[0]!, xs[1]!)

def endpoint (kind id : Nat) : Node := if kind = 0 then .host id else .switch id

def link (xs : List Nat) : Node × Node := (endpoint xs[0]! xs[1]!, endpoint xs[2]! xs[3]!)

/-- Each flow's endpoints if it crosses the fabric. -/
def messagesOf (c : Capture) : List (Option (Nat × Nat)) :=
  c.flows.map fun f => if f[0]! = 1 then some (f[1]!, f[2]!) else none

/-- Each flow's forward and feedback links. -/
def routesOf (c : Capture) : List (List (Node × Node) × List (Node × Node)) :=
  c.routes.map fun r => (r[0]!.map link, r[1]!.map link)

/-! The router's boundaries, modelled by plain Lean data. -/

def endpoints : List (U64 × U64) :=
  [(0#u64, 2#u64), (0#u64, 2#u64), (0#u64, 1#u64), (0#u64, 1#u64), (0#u64, 1#u64), (1#u64, 2#u64), (1#u64, 2#u64), (1#u64, 2#u64), (2#u64, 3#u64), (2#u64, 3#u64), (2#u64, 3#u64), (3#u64, 0#u64), (3#u64, 0#u64), (3#u64, 0#u64)]

def routedFlags : List Bool := [true, true, false, false, false, true, true, true, false, false, false, true, true, true]

def flowsModel : scenario.compile.routes.Flows Unit where
  count _ := ok 14#usize
  routed _ i := ok (routedFlags.getD i.val false)
  source _ i := ok (endpoints.getD i.val (0#u64, 0#u64)).1
  target _ i := ok (endpoints.getD i.val (0#u64, 0#u64)).2

def table : scenario.compile.routes.Ordinals (U64 → U64 → U64) where
  get o s t := ok (o s t)
  put o s t v := ok fun a b => if a = s ∧ b = t then v else o a b

def keys : scenario.compile.routes.Links Unit scenario.ids.LinkKey where
  link _ key := ok key

/-- The descriptors' route slots, as the list of (flow, forward, feedback) handed over. -/
def slots : scenario.compile.routes.Routed (List (Nat × List scenario.ids.LinkKey ×
    List scenario.ids.LinkKey)) scenario.ids.LinkKey where
  set r i a b := ok (r ++ [(i.val, a.val, b.val)])

/-- Everything the row's theorems say about the captured workload: the shipped admission of its
configuration, the fabric's attachments and cables, and the shipped router over every flow. -/
def Realized (c : Capture) : Prop :=
  c.config = (cfg shipped true).positive ∧
  (cfg shipped true).accept = .ok fabric ∧
  (∃ p, topos.rail.RailProfile.admission shipped true = ok (.Ok p) ∧ Admitted p fabric ∧
    [p.gpus.val, p.gpus_per_server.val, p.nics_per_asw.val, p.asws.val, p.psws.val] = c.profile ∧
    (∃ v, topos.rail.RailProfile.attachments p = ok v ∧ v.val.map attachVal = c.hosts.map pair) ∧
    (∃ v, topos.rail.RailProfile.cables p = ok v ∧ v.val.map pairVal = c.cables.map pair) ∧
    ∃ calls o r, scenario.compile.routes.simai flowsModel table keys slots (.Rail p) ()
      (fun _ _ => 0#u64) () [] = ok (.Ok (), o, r) ∧ run slots [] calls = ok r ∧
      List.Forall₂ (Call fun k => k) calls (routedCalls 0 (messagesOf c) (routesOf c))) ∧
  fabric.attachments = c.hosts.map pair ∧
  fabric.cables = c.cables.map pair ∧
  (fabric.routes (fun _ => 0) (messagesOf c)).map Prod.fst = some (routesOf c) ∧
  ∀ r ∈ routesOf c, (∀ l ∈ r.1, Wired fabric l) ∧ ∀ l ∈ r.2, Wired fabric l

set_option maxRecDepth 100000 in
theorem spec_routes :
    (fabric.routes (fun _ => 0) (messagesOf captured)).map Prod.fst = some (routesOf captured) := by
  decide

theorem spec_accept : (cfg shipped true).accept = .ok fabric := by decide

theorem rt_eq : messages 14 (fun i => routedFlags.getD i false)
    (fun i => endpoints.getD i (0#u64, 0#u64)) = messagesOf captured := by decide

theorem applies : Realized captured := by
  obtain ⟨r, hr, agree⟩ := admission_refines shipped true
  simp only [Agrees, spec_accept] at agree
  cases r with
  | Err e => exact absurd agree id
  | Ok p =>
  obtain ⟨h, -⟩ := agree
  have view : View flowsModel () 14#usize (fun i => routedFlags.getD i false)
      (fun i => endpoints.getD i (0#u64, 0#u64)) :=
    ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have tab : Table table fun o s t => o s t :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => ⟨_, rfl, fun _ _ => rfl⟩⟩
  have zero : Holds (fun o s t => o s t) (fun _ _ => 0#u64) (fun _ => 0) := fun _ _ => by simp
  have run := simai_rail flowsModel table keys slots h () 14#usize (fun _ _ _ _ _ => ⟨_, rfl⟩) _ _
    view (fun o s t => o s t) tab (fun _ _ => 0#u64) (fun _ => 0) zero () (fun k => k)
    (fun _ _ => rfl) []
  have size : (14#usize : Usize).val = 14 := rfl
  rw [size, rt_eq] at run
  have routes := spec_routes
  cases e : fabric.routes (fun _ => 0) (messagesOf captured) with
  | none => simp [e] at routes
  | some res =>
  obtain ⟨rs, T'⟩ := res
  simp only [e, Option.map_some, Option.some.injEq] at routes run
  obtain ⟨calls, o, r', hv, hrun, -, emits⟩ := run
  have hosts : fabric.attachments = captured.hosts.map pair := by decide
  have cables : fabric.cables = captured.cables.map pair := by decide
  obtain ⟨va, ha, hva⟩ := attachments_refines h
  obtain ⟨vc, hc, hvc⟩ := cables_refines h
  refine ⟨by decide, spec_accept, ⟨p, hr, h, ?_, ⟨va, ha, hva.trans hosts⟩, ⟨vc, hc, hvc.trans cables⟩,
    calls, o, r', hv, hrun, routes ▸ emits⟩, hosts, cables, spec_routes, ?_⟩
  · rw [h.gpus, h.perServer, h.nics, h.asws, h.psws]
    decide
  · rw [← routes]
    exact routes_valid fabric (by decide) (by decide) (by decide) _ _ rs T' e

end RailWitness
