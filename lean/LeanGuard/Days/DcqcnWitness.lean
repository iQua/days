import LeanGuard.Days.DcqcnEventLog
import LeanGuard.Days.Transport

namespace LeanGuard.Days.DcqcnWitness

open LeanGuard.Shared LeanGuard.Shared.Witness LeanGuard.Days.Transport

/-- Join the queue pairs' initial and final controller snapshots to their checked
transition chains. Return the maximum rates that determine their windows. -/
def check (t : Trace) (controllerCsv : String) (dcqcn : List DcqcnEventLog.Row) :
    Except String (Std.HashMap Nat Nat) := do
  let controllers ← readTable t "" false controllerCsv
    "at,node_id,flow_id,initial_rate_bps,minimum_rate_bps,maximum_rate_bps,additive_rate_bps,hyper_rate_bps,g_q63,alpha_interval_ns,decrease_interval_ns,increase_interval_ns,fast_recovery_steps,clamp_target_rate,alpha_q63,current_rate_bps,target_rate_bps,next_alpha_ns,next_decrease_ns,next_increase_ns,stage,armed,alpha_pending,decrease_pending,increase_armed"
    fun get => do return (← DcqcnEventLog.parseConfig get, ← DcqcnEventLog.parseState get)
  let mut last : Std.HashMap Nat Dcqcn.State := ∅
  for row in dcqcn do
    let some src := t.sources.get? row.flowId | throw "unknown DCQCN flow"
    require row.srcLine (src.kind == "roce" && src.node == row.nodeId && src.algorithm == "dcqcn" &&
      (controllers.get? (.initial, row.flowId)).any (·.1 == row.config))
      "controller owner or configuration mismatch"
    last := last.insert row.flowId row.after
  let mut rates : Std.HashMap Nat Nat := ∅
  for (f, src) in t.sources do
    if src.kind != "roce" then continue
    let some (cfg, init) := controllers.get? (.initial, f) | throw "missing controller"
    let valid := if src.algorithm == "none" then
        cfg.minimumRateBps == src.rate && cfg.maximumRateBps == src.rate
      else Dcqcn.validConfig cfg
    unless valid && cfg.initialRateBps == src.rate && init == Dcqcn.pristine cfg &&
        controllers.get? (.final, f) == some (cfg, last.getD f init) do
      throw s!"invalid controller boundaries for flow {f}"
    rates := rates.insert f cfg.maximumRateBps
  unless controllers.size == 2 * rates.size do throw "unexpected controller row"
  return rates

end LeanGuard.Days.DcqcnWitness
