import Proof.DcqcnHost.SenderCsv
import Proof.DcqcnHost.Pulse

namespace DcqcnHostProof
open LeanGuard.Days.DcqcnEventLog

/-- From arbitrary standalone CSV to independent host executions. Each flow
    chooses one positive tick spacing. No externally supplied widths, config
    validity or state invariants are required. The checker does not prescribe
    a tick origin or require the last transition to freeze the controller. -/
theorem check_csv_by_flow_iff (csv : String) :
    (parseCsv csv >>= checkRows) = .ok () ↔
      ∃ rows, parseCsv csv = .ok rows ∧ rows ≠ [] ∧
        rows.IsChain (fun a b => rowKeyLt (a.key, a.flowId) (b.key, b.flowId)) ∧
        ∀ id, executes none (flowRows id rows) ∧
          ∃ d, 0 < d ∧ (tickTimes (flowRows id rows)).IsChain (fun a b => b = a + d) := by
  simp only [check_csv_iff, run_by_flow_iff]

end DcqcnHostProof
