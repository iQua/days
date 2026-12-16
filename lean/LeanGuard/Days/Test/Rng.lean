import Std

/-! Deterministic splitmix64 stream for the test-only mutation generators. -/

namespace LeanGuard.Days.Test

structure Rng where
  state : UInt64

def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-- A value in `[0, n)` (zero when `n = 0`). -/
def Rng.below (g : Rng) (n : Nat) : Nat × Rng :=
  let (value, g) := g.next
  (if n = 0 then 0 else value.toNat % n, g)

/-- Keep the original mutation stream for each renamed fixture. The constants are the
original values of `hash (System.FilePath.mk path).fileName`, including the `Option` tag.
Other inputs, including extra files supplied on the command line, use the usual hash. -/
private def inputSalt (fileName : Option String) : UInt64 :=
  match fileName with
  | some "aqm_roce_acks_data_as_ack_reject.csv" => 6321661747441822898
  | some "collective_host_dependencies_data_queue_across_families_executor_accept.csv" => 18200686534663258149
  | some "collective_host_dependencies_dp_after_ep_executor_accept.csv" => 16849151029571800052
  | some "collective_host_dependencies_dp_permuted_executor_accept.csv" => 8399009197250275475
  | some "collective_host_dependencies_rail_dp_after_ep_a2a_executor_accept.csv" => 10193712295411605646
  | some "collective_host_dependencies_sendrecv_across_stages_executor_accept.csv" => 12053079604359679770
  | some "collective_host_dependencies_sendrecv_ungated_executor_accept.csv" => 16487761528707419658
  | some "collective_operations_a2a_seeded_isolated_rank_roce_executor_accept.csv" => 5898934576249437272
  | some "collective_operations_a2a_seeded_roce_executor_accept.csv" => 13508193710080115022
  | some "collective_operations_a2a_seeded_sparse_roce_executor_accept.csv" => 10936780618893988342
  | some "collective_operations_a2a_seeded_zero_row_roce_executor_accept.csv" => 1092509998225229258
  | some "collective_operations_a2a_uniform_roce_executor_accept.csv" => 585711308112332201
  | some "collective_operations_a2a_uniform_tcp_executor_accept.csv" => 18399026110620412432
  | some "collective_operations_a2a_zero_row_diamond_executor_accept.csv" => 214241041466352342
  | some "collective_operations_a2a_zero_row_gate_named_directly_executor_accept.csv" => 14948612916016202364
  | some "collective_operations_a2a_zero_row_redundant_chain_executor_accept.csv" => 2582531623213611536
  | some "collective_operations_a2a_zero_row_slow_gate_roce_executor_accept.csv" => 7906203831013761925
  | some "collective_operations_allreduce_channels_2_roce_executor_accept.csv" => 284172793031874865
  | some "collective_operations_data_stream_executor_accept.csv" => 10550518616213836702
  | some "collective_operations_hand_channel_two_rings_reject.csv" => 15618659044526579547
  | some "collective_operations_hand_seeded_deleted_pair_reject.csv" => 4884446698970799990
  | some "collective_operations_hand_seeded_resized_pair_reject.csv" => 17829341319940816764
  | some "collective_operations_join_ring_and_compute_executor_accept.csv" => 5065820803157191355
  | some "collective_operations_join_two_computes_executor_accept.csv" => 12872664431366071387
  | some "collective_operations_rail_a2a_after_join_executor_accept.csv" => 16020660925946977836
  | some "collective_operations_rail_a2a_roce_executor_accept.csv" => 12334616277866775797
  | some "collective_operations_rail_a2a_ungated_executor_accept.csv" => 1010824957323103317
  | some "collective_operations_rail_ring_roce_executor_accept.csv" => 17385810602824448620
  | some "collective_operations_rail_ring_tcp_executor_accept.csv" => 168954312872164213
  | some "collective_operations_rail_tp_and_a2a_executor_accept.csv" => 6319914513363471701
  | some "collective_operations_ring_channels_2_executor_accept.csv" => 6578761349241290460
  | some "collective_operations_rs_roce_compute_4_executor_accept.csv" => 2605525013002875396
  | some "collective_operations_rs_tcp_4_executor_accept.csv" => 5300754787789763961
  | some "collective_operations_rs_uniform_floor_tcp_executor_accept.csv" => 5108190984767683154
  | some "collective_operations_sendrecv_executor_accept.csv" => 5611694417540997623
  | some "collective_roce_inbound_mtu_accept.csv" => 1650973394955650764
  | some "collective_roce_inbound_mtu_bad_size_reject.csv" => 7469007407532201404
  | some "collective_roce_inbound_mtu_hole_fill_reject.csv" => 16950593946779623405
  | some "collective_roce_inbound_mtu_mtu_discontinuity_reject.csv" => 8650917165869210716
  | some "collective_roce_inbound_mtu_mtu_without_interval_reject.csv" => 3075387221310609086
  | other => hash other

/-- The deterministic stream for one seed and input basename. -/
def Rng.forInput (seed : Nat) (path : String) : Rng :=
  ⟨(seed.toUInt64 * 0x100000001B3) ^^^ inputSalt (System.FilePath.mk path).fileName⟩

def bump (value : Nat) (up : Bool) : Nat :=
  if up || value = 0 then value + 1 else value - 1

/-- The message of a rendered result without its line number (and without a queue's or source's
identity in parentheses), for the histograms. -/
def bucket (rendered : String) : String :=
  let rendered := (rendered.splitOn " (node_id=").headD rendered
  match rendered.splitOn ": line " with
  | [prefix_, rest] =>
      match rest.splitOn ": " with
      | _ :: message => s!"{prefix_}: {": ".intercalate message}"
      | [] => rendered
  | _ => rendered

def sortedEntries (map : Std.HashMap String Nat) : List (String × Nat) :=
  (map.toList.toArray.qsort fun a b => a.2 > b.2 || (a.2 = b.2 && a.1 < b.1)).toList

end LeanGuard.Days.Test
