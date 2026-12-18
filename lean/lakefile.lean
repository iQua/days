import Lake
open Lake DSL

package leanGuard where

lean_lib KernelAudit

lean_lib LeanGuard where
  globs := #[.submodules `LeanGuard]

@[default_target]
lean_lib DaysExecutor where

@[default_target]
lean_exe legacy_dcqcn_check where
  root := `LeanGuard.Legacy.DcqcnMain

lean_exe legacy_pfc_check where
  root := `LeanGuard.Legacy.PfcMain

lean_exe legacy_cubic_check where
  root := `LeanGuard.Legacy.CubicMain

lean_exe days_tcp_check where
  root := `LeanGuard.Days.TcpMain

lean_exe legacy_drr_check where
  root := `LeanGuard.Legacy.DrrMain

lean_exe legacy_wfq_check where
  root := `LeanGuard.Legacy.WfqMain

lean_exe days_sp_check where
  root := `LeanGuard.Days.SpMain

lean_exe days_mechanisms_check where
  root := `LeanGuard.Days.MechanismMain

lean_exe days_aqm_check where
  root := `LeanGuard.Days.AqmMain

lean_exe days_dcqcn_check where
  root := `LeanGuard.Days.DcqcnMain

lean_exe days_collective_check where
  root := `LeanGuard.Days.CollectiveMain

lean_exe legacy_aqm_check where
  root := `LeanGuard.Legacy.AqmMain

lean_exe legacy_aqm_dcqcn_check where
  root := `LeanGuard.Legacy.AqmDcqcnMain

lean_exe days_roce_check where
  root := `LeanGuard.Days.RoceMain

-- Test-only: the collective checker's differential harness and cost budget (not shipped).
lean_exe days_collective_diff where
  root := `LeanGuard.Days.CollectiveDiffMain

-- Test-only: the Days AQM checker's differential harness (not shipped).
lean_exe days_aqm_diff where
  root := `LeanGuard.Days.AqmDiffMain

-- Common producer schema and event inventory, independent of protocol replay.
lean_exe days_witness_schema where
  root := `LeanGuard.Shared.WitnessMain
