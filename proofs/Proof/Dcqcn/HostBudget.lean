import Proof.Dcqcn.Dense

/-! The receiver's charge in the host payload reservation. The checked
additions are read in execution order. We regroup the resulting natural
numbers only after the additions have all succeeded. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.validate
open PfcControl.Validated.Forecast (packet_add)

/-- The second addition charges all data packets, including residents, to
the feedback already in flight. -/
theorem future_replies {resident generated data feedback reply : U64}
    (hd : validate.add_packet_count resident generated = ok (.Ok (), data))
    (hr : validate.add_packet_count feedback data = ok (.Ok (), reply)) :
    reply.val = feedback.val + (resident.val + generated.val) := by
  rw [packet_add hr, packet_add hd]

namespace Scan

open PfcControl.Validated (at_index bound widen_link)
open DcqcnHostSpec (Cut)

variable {f : FlowId} {generated : U64} {a b x y : Counts}

attribute [local simp] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.result.Result.Insts.CoreOpsTry.branch

/-- The actual data and feedback cells, and the untouched cells on both
sides of the current flow. -/
theorem replies (dense : f.val ≤ Usize.max)
    (run : inventory.replies f generated a b = ok (.Ok (), x, y)) :
    ∃ resident feedback total reply,
      a.val[f.val]? = some resident ∧ b.val[f.val]? = some feedback ∧
      x.val[f.val]? = some total ∧ y.val[f.val]? = some reply ∧
      add_packet_count resident generated = ok (.Ok (), total) ∧
      add_packet_count feedback total = ok (.Ok (), reply) ∧
      ∀ k, k ≠ f.val → units x k = units a k ∧ units y k = units b k := by
  simp only [inventory.replies, lift, bind_ok] at run
  obtain ⟨⟨resident, put⟩, first, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨⟨result, total⟩, dataRun, run⟩ := bound run
  cases result with
  | Err _ => simp at run
  | Ok u =>
    cases u
    obtain ⟨a0, x0, left⟩ := update first dataRun
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨feedback, store⟩, second, run⟩ := bound run
    simp only [uncurry, at_index x0, bind_ok] at run
    obtain ⟨⟨result, reply⟩, feedbackRun, run⟩ := bound run
    simp at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    obtain ⟨b0, y0, right⟩ := update second feedbackRun
    rw [widen_link f dense] at a0 b0 x0 y0 left right
    refine ⟨_, _, _, _, a0, b0, x0, y0, dataRun, feedbackRun, fun k other => ?_⟩
    simp [left k, right k, Ne.symm other]

/-- The receiver can reply once per data packet. The reverse link also
carries replies already in flight. -/
theorem future_work (c : Cut) (dense : f.val ≤ Usize.max)
    (initial : units a f.val = c.data.length ∧ units b f.val = c.feedback.length)
    (run : inventory.replies f generated a b = ok (.Ok (), x, y)) :
    units x f.val = c.replies generated.val ∧ units y f.val = c.reverse generated.val := by
  obtain ⟨r, old, total, reply, a0, b0, x0, y0, dataRun, feedbackRun, -⟩ := replies dense run
  have hr := future_replies dataRun feedbackRun
  simp only [units, a0, b0, x0, y0, Option.getD_some] at initial ⊢
  rw [packet_add dataRun, hr, initial.1, initial.2]
  exact ⟨rfl, rfl⟩

end Scan
end DcqcnProof
